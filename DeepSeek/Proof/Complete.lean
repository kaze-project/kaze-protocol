import DeepSeek.Proof.Stability
import Glimmer.Proof.Object
import Glimmer.Proof.Decode

/-! Call indices, incomplete versus closed invocations, and JSON soundness
for *every* observation, including terminals reached by a syntax error. -/
namespace DeepSeek
namespace Spec

theorem Parameter.classified (p : Parameter) (h : Glimmer.Hint) :
    Glimmer.JsonText.classify (p.member h).value = (p.member h).kind := by
  unfold member
  split
  · exact Glimmer.JsonText.quote_valid _
  · rfl
  · exact Glimmer.encode_valid ..

theorem Parameter.string_decodes (p : Parameter) (h : Glimmer.Hint) (f : p.flag = .string) :
    Glimmer.Json.parse (p.member h).value = .ok (.str p.raw) := by
  simp only [member, f, Flag.encoding]
  exact Glimmer.Json.parse_quote _

theorem Parameter.json_spelling (p : Parameter) (h : Glimmer.Hint) (f : p.flag = .json) :
    (p.member h).value = p.raw ∧ (p.member h).kind = Glimmer.JsonText.classify p.raw := by
  simp [member, f, Flag.encoding]

structure Summary.Sound (s : Summary) : Prop where
  unique : s.keys.Nodup
  classified : ∀ m ∈ s.members, Glimmer.JsonText.classify m.value = m.kind

theorem Summary.Sound.add {s : Summary} (hs : Sound s) (r : Json) (p : Parameter) :
    Sound (s.add r p) := by
  constructor
  · rw [Summary.add_keys]
    split
    · exact hs.unique
    · next h =>
      have hn : p.key ∉ s.keys := by simpa using h
      exact List.nodup_append.mpr ⟨hs.unique, by simp, by
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        exact fun e => hn ((e.trans hb) ▸ ha)⟩
  · simp only [Summary.add]
    split
    · exact hs.classified
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hs.classified _ hm
      · rw [List.mem_singleton.mp hm]; exact Parameter.classified ..

theorem Invocation.sound (inv : Invocation) (ts : Tools) : (inv.summary ts).Sound := by
  suffices ∀ (xs : List Parameter) (s : Summary), s.Sound →
      (xs.foldl (Summary.add (inv.root ts)) s).Sound from
    this inv.parameters (Summary.initial (inv.info ts)) ⟨by simp [Summary.initial, Summary.keys],
      by simp [Summary.initial]⟩
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons p ps ih => exact fun _ h => ih _ (h.add _ p)

theorem Summary.Sound.classify {s : Summary} (hs : Sound s) (ok : s.valid = true) :
    Glimmer.JsonText.classify (s.body ++ "}") = some .object := by
  apply Glimmer.JsonText.Cursor.classify_object
  intro text hx
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok m hm)
  exact ⟨m.key, m.value, k, rfl, (hs.classified m hm).trans hk⟩

theorem Invocation.decodes (inv : Invocation) (ts : Tools) (i : Nat)
    (ok : (inv.summary ts).valid = true) :
    ∃ fields, Glimmer.Json.parse (snapshot ts i inv).arguments = .ok (.obj fields) := by
  have h := (inv.sound ts).classify ok
  simp only [snapshot, Summary.closed, Summary.body, String.append_assoc] at h ⊢
  exact Glimmer.Json.parse_object _ h

namespace Document

def live (d : Document) (ts : Tools) : Option Call :=
  match d.current with
  | .gap => none
  | .call inv => some ((inv.summary ts).waiting d.index (inv.info ts))
  | .value inv p =>
    some ((inv.summary ts).inValue d.index (inv.info ts) (inv.root ts) p)

theorem get_call (d : Document) (ts : Tools) (i : Nat) :
    (d.view ts).calls[i]? =
      if i = d.index then d.live ts else d.archive[i]?.map (Invocation.snapshot ts i) := by
  cases hc : d.current <;> by_cases hi : i = d.index
  all_goals simp only [view, calls, live, hc, Array.getElem?_push]
  all_goals simp [finished, index] at hi ⊢
  all_goals first | subst i; simp | simp [hi]

theorem live_open (d : Document) (ts : Tools) {c : Call} (h : d.live ts = some c) :
    c.index = d.index ∧ c.closed = false := by
  cases hc : d.current with
  | gap => simp [live, hc] at h
  | call => simp [live, hc] at h; subst c; exact ⟨rfl,rfl⟩
  | value =>
    simp only [live, hc, Option.some.injEq] at h
    subst c
    simp only [Summary.inValue]
    split <;> exact ⟨rfl,rfl⟩

theorem size (d : Document) (ts : Tools) :
    (d.view ts).calls.size = d.index + (if d.currentIndex.isSome then 1 else 0) := by
  cases h : d.current <;> simp [view, calls, finished, currentIndex, h, index]

theorem closed_iff (d : Document) (ts : Tools) (i : Nat) (c : Call) :
    ((d.view ts).calls[i]? = some c ∧ c.closed = true) ↔
      ∃ inv, d.archive[i]? = some inv ∧ c = Invocation.snapshot ts i inv := by
  rw [get_call]
  split
  · next h =>
    subst i
    have empty : d.archive[d.index]? = none := by simp [index]
    rw [empty]
    constructor
    · rintro ⟨present,closed⟩
      rw [(d.live_open _ present).2] at closed
      contradiction
    · simp
  · constructor
    · rintro ⟨h,_⟩
      obtain ⟨inv,hi,e⟩ := Option.map_eq_some_iff.mp h
      exact ⟨inv,hi,e.symm⟩
    · rintro ⟨inv,hi,rfl⟩
      rw [hi]
      exact ⟨rfl,rfl⟩

theorem index_exact (d : Document) (ts : Tools) {i : Nat} {c : Call}
    (h : (d.view ts).calls[i]? = some c) :
    c.index = i ∧ (c.closed = true ↔ i < d.index) := by
  rw [get_call] at h
  split at h
  · next eq =>
    subst i
    obtain ⟨h₁,h₂⟩ := d.live_open ts h
    simp [h₁,h₂]
  · obtain ⟨inv,hi,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, iff_of_true rfl (List.getElem?_eq_some_iff.mp hi).choose⟩

theorem complete_iff (d : Document) (ts : Tools) (i : Nat) (c : Call) :
    ((d.view ts).calls[i]? = some c ∧ c.complete = true) ↔
      ∃ inv, d.archive[i]? = some inv ∧ c = Invocation.snapshot ts i inv ∧
        (inv.summary ts).valid = true := by
  rw [Call.complete, Bool.and_eq_true, ← and_assoc, closed_iff]
  constructor
  · rintro ⟨⟨inv,hi,rfl⟩,valid⟩
    exact ⟨inv,hi,rfl,valid⟩
  · rintro ⟨inv,hi,rfl,valid⟩
    exact ⟨⟨inv,hi,rfl⟩,valid⟩

end Document
end Spec

namespace Parser
variable (v : Vocab) (ts : Tools) (m : Mode) (chunks : List (Array TokenId)) (e : Option End)

theorem counts_exact :
    let y := (new v ts m).collected chunks e
    y.output.calls.size = y.status.closed + (if y.status.current.isSome then 1 else 0) ∧
    ∀ i c, y.output.calls[i]? = some c →
      c.index = i ∧ (c.closed = true ↔ i < y.status.closed) := by
  rw [collected_correct]
  let d := (Spec.run v ts m (flatten chunks) e).document
  exact ⟨d.size ts, fun _ _ h => d.index_exact ts h⟩

theorem complete_iff (i : Nat) (c : Call) :
    let y := (new v ts m).collected chunks e
    let doc := (Spec.run v ts m (flatten chunks) e).document
    (y.output.calls[i]? = some c ∧ c.complete = true) ↔
      ∃ inv, doc.archive[i]? = some inv ∧ c = Spec.Invocation.snapshot ts i inv ∧
        (inv.summary ts).valid = true := by
  rw [collected_correct]
  exact Spec.Document.complete_iff _ _ _ _

theorem complete_decodes (i : Nat) (c : Call)
    (found : ((new v ts m).collected chunks e).output.calls[i]? = some c)
    (ok : c.complete = true) :
    ∃ fields, Glimmer.Json.parse c.arguments = .ok (.obj fields) := by
  obtain ⟨inv,_,rfl,valid⟩ := (complete_iff v ts m chunks e i c).mp ⟨found,ok⟩
  exact inv.decodes ts i valid

end Parser
end DeepSeek
