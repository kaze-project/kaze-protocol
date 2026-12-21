import DeepSeek.Proof.Boundary
import DeepSeek.Proof.Streaming

/-! Delivery latency in protocol atoms. The tag currently being recognized
may have an unbounded name. Neither body text nor argument data contributes
to the bound beyond an incomplete scalar and a proper marker prefix. -/
namespace DeepSeek
open Kaze
open Glimmer (Utf8)

def Status.Bounded (s : Status) : Prop :=
  s.heldBytes ≤ 3 ∧ (s.zone = .content → s.heldAtoms ≤ 10) ∧
    (s.zone = .value → s.heldAtoms ≤ 13) ∧ (s.zone = .thinking → s.heldAtoms = 0)

private theorem utf_bound (u : Utf8) : u.size ≤ 3 := by cases u <;> simp [Utf8.size]

private def glyphBound : Glyph → Prop
  | .finish _ n => n ≤ 3
  | _ => True

private theorem outputs_bound (u : Utf8) (x : Octet) :
    ∀ g ∈ (decode u x).2, glyphBound g := by
  cases x with
  | byte b =>
    simp only [decode, Prod.map]
    intro g hg
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    cases a <;> trivial
  | finish r => simp [decode, glyphBound, utf_bound]
  | _ => cases u <;> simp [decode, glyphBound]

private theorem all_bound (u : Utf8) (xs : List Octet) :
    ∀ g ∈ (Rule.trace decode u xs).2, glyphBound g := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    intro g hg
    rw [Rule.trace] at hg
    exact (List.mem_append.mp hg).elim (outputs_bound u x g) (ih _ g)

namespace Reader

private def Good : Reader → Prop
  | .span k xs => xs.length < k.delimiter.length
  | .done i => i.heldBytes ≤ 3 ∧ (i.zone = .content → i.heldAtoms ≤ 10) ∧
      (i.zone = .value → i.heldAtoms ≤ 13) ∧ (i.zone = .thinking → i.heldAtoms = 0)
  | _ => True

private theorem content_limit : Span.content.delimiter.length = 11 := by decide
private theorem value_limit : Span.value.delimiter.length = 14 := by decide

private theorem consume_good (k : Span) (xs : Word) (a : Atom) :
    Good (consume k xs a).1 := by
  simp only [consume, advance_eq]
  split
  · trivial
  · next h =>
    exact Spec.delay_bound k _ (Spec.possible ..) (Bool.eq_false_iff.mpr h)

private theorem accept_good (e : Expect) (t : Grammar.Tag) (a : Atom) :
    Good (accept e t a).1 := by
  unfold accept
  cases Grammar.tag e t a <;> simp [Good, Grammar.error, value_limit]

private theorem step_good {s : Reader} (hs : Good s) (g : Glyph) (hg : glyphBound g) :
    Good (step s g).1 := by
  cases s with
  | done => exact hs
  | thinking =>
    cases g with
    | atom a =>
      cases a with
      | char => trivial
      | marker m => cases m <;> simp [step, Good, content_limit]
    | _ => simp_all [step, Good, Grammar.error, Grammar.stop, position, size, glyphBound]
  | tag e t =>
    cases g with
    | atom a => exact accept_good ..
    | _ => simp_all [step, Good, Grammar.error, Grammar.stop, position, size, glyphBound]
  | afterBlock =>
    cases g <;> simp_all [step, Good, Grammar.error, Grammar.stop, position, size, glyphBound]
  | span k xs =>
    cases k <;> simp only [Good, content_limit, value_limit] at hs
    all_goals
      cases g with
      | atom a =>
        cases a with
        | char => exact consume_good ..
        | marker m =>
          cases m <;> first | exact consume_good .. |
            (simp [step, Good, Grammar.error]; omega)
      | _ =>
        simp_all [step, Good, Grammar.error, Grammar.stop, position, Span.zone, size, glyphBound]
        all_goals first | omega | (split <;> simp_all <;> omega)

private theorem good_trace (s : Reader) (hs : Good s) (xs : List Glyph)
    (h : ∀ g ∈ xs, glyphBound g) : Good (Rule.trace step s xs).1 := by
  induction xs generalizing s with
  | nil => exact hs
  | cons g xs ih =>
    exact ih _ (step_good hs g (h g (.head _))) (fun _ hm => h _ (.tail _ hm))

private theorem status_good (p : Parser) (h : Good p.reader) : p.status.Bounded := by
  have hu := utf_bound p.utf
  cases e : p.reader <;> simp [e, Good] at h
  all_goals simp [Status.Bounded, Parser.status, e, terminal, position, size, hu]
  · rename_i k xs
    cases k <;> simp [Span.zone, content_limit, value_limit] at h ⊢ <;> omega
  · exact h

end Reader

theorem Parser.lookahead_bound (v : Vocab) (ts : Tools) (m : Mode)
    (chunks : List (Array TokenId)) (e : Option End) :
    ((new v ts m).collected chunks e).status.Bounded := by
  rw [collected_correct]
  let xs := Spec.expand v (flatten chunks) ++ Spec.terminate e
  let p := new v ts m
  have hs : Reader.Good p.reader := by
    cases m <;> simp [p, new, Reader.start, Reader.Good, Reader.content_limit]
  have h := Reader.good_trace p.reader hs _ (all_bound p.utf xs)
  have b := Reader.status_good (p.wire xs).1 h
  have agree := (pipeline_refines v ts m Output.add {} xs).1.status
  change (p.unpack (xs.foldl (pipeline p.tools Output.add) (p.pack {}))).1.status =
    (Spec.derive ts m xs).status at agree
  rw [wire_eq] at agree
  change (Spec.derive ts m xs).status.Bounded
  rw [← agree]
  exact b

end DeepSeek
