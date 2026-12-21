import Glm53.Proof.Streaming

namespace Glm53
open Kaze

private def Short : Glyph → Prop
  | .finish _ b => b ≤ 3
  | _ => True

private theorem short_step (u : Glimmer.Utf8) (x : Octet) : ∀ g ∈ (decode u x).2, Short g := by
  cases x with
  | ctrl c =>
    cases c <;> cases u <;> simp [decode,boundary,Short,Glimmer.Utf8.size]
  | byte b =>
    simp only [decode,List.mem_map]
    rintro _ ⟨g,_,rfl⟩
    cases g <;> trivial

private theorem short_trace (u : Glimmer.Utf8) (xs : List Octet) :
    ∀ g ∈ (Rule.trace decode u xs).2, Short g := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    intro g
    simp only [Rule.trace,List.mem_append]
    exact fun h => h.elim (short_step u x g) (ih _ g)

namespace Machine

private def Small (m : Machine) : Prop := ∀ t, m.halt = some t → t.heldBytes ≤ 3

private theorem advance_small (n : Nat) (m : Mode Context Field) (es : List Event) :
    Small (advance n m es).1 := by simp [Small,advance]

private theorem fail_small (n : Nat) (m : Mode Context Field) (e : Fault) :
    Small (fail n m e).1 := by simp [Small,fail]

private theorem begin_small (ts : Tools) (n : Nat) (s : String) (f : Follow) :
    Small (beginCall ts n s f).1 := by
  cases f <;> simp only [beginCall] <;> split <;> first | apply advance_small | apply fail_small

private theorem value_small (n : Nat) (c : Context) (k : String) :
    Small (beginValue n c k).1 := by
  simp only [beginValue]
  split <;> apply advance_small

private theorem data_small (n : Nat) (c : Context) (f : Field) (s : String) :
    Small (data n c f s).1 := by
  cases f <;> simp only [data]
  all_goals repeat' split
  all_goals first | apply advance_small | apply fail_small

private theorem end_small (n : Nat) (c : Context) (f : Field) :
    Small (endValue n c f).1 := by
  cases f <;> simp only [endValue]
  all_goals repeat' split
  all_goals first | apply advance_small | apply fail_small

private theorem step_small (ts : Tools) (m : Machine) (g : Glyph) (ok : Small m) (h : Short g) :
    Small (step ts m g).1 := by
  obtain ⟨n,pos,_|e⟩ := m
  · cases g with
    | finish => simpa [step,Small,Short] using h
    | error => apply fail_small
    | char c =>
      cases pos <;> simp only [step,char]
      all_goals repeat' split
      all_goals first | apply advance_small | apply fail_small | apply begin_small | apply data_small
    | tag t =>
      cases pos <;> cases t <;> simp only [step,marker]
      all_goals first | apply advance_small | apply fail_small | apply begin_small | apply data_small |
        apply value_small | apply end_small
  · cases g <;> exact ok

private theorem small_trace (ts : Tools) (m : Machine) (xs : List Glyph)
    (ok : Small m) (h : ∀ g ∈ xs, Short g) :
    Small (Rule.trace (step ts) m xs).1 := by
  induction xs generalizing m with
  | nil => exact ok
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    exact ih _ (step_small ts m x ok h.1) h.2

end Machine

private theorem bound (ts : Tools) (xs : List Octet) :
    let d := Spec.derive ts xs
    (d.document.status d.pending.length).heldBytes ≤ 3 := by
  have ok := Machine.small_trace ts {} _ (by simp [Machine.Small]) (short_trace .ready xs)
  have h := decode_refines.trace_eq .ready xs
  change Prod.map _ _ _ = Rule.trace Spec.unicode [] xs at h
  have byteBound := Spec.pending_bound xs
  rw [h.symm] at byteBound
  simp only [Spec.derive, ← h, Prod.map, id_eq]
  simp only [← Spec.read_word,Prod.map,Machine.Small,Spec.compact] at ok
  simp only [Spec.Document.status,Mode.status]
  cases eh : (Rule.trace (Spec.read ts) {} (Rule.trace decode .ready xs).2).1.halt with
  | some t => exact ok t eh
  | none => exact byteBound

/-- No body or value lookbehind. Only a partial UTF-8 scalar can remain
undecoded. The type decision for an ambiguous value is separate. -/
theorem Parser.lookahead_bound (v : Vocab) (ts : Tools) (xs : List (Array TokenId)) (e : Option End) :
    let s := ((new v ts).collected xs e).status
    s.heldBytes ≤ 3 ∧ (s.zone = .reasoning ∨ s.zone = .content ∨ s.zone = .value → s.pending = "") := by
  rw [collected_correct]
  refine ⟨bound ts (Spec.expand v (flatten xs) ++ Spec.ending e),?_⟩
  simp only [Spec.meaning,Spec.Document.result,Spec.Document.status,Mode.status]
  cases (Spec.run v ts (flatten xs) e).document.stage <;> simp [Mode.zone,Mode.pending]

end Glm53
