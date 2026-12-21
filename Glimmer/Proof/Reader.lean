import Glimmer.Reader
import Glimmer.Spec.Reader
import Glimmer.Proof.Delimiter
import Kaze.Proof.Stream

namespace Glimmer.Spec
open Kaze

/-- Forget all history except for the live suffix. -/
def hold (xs : Word) : Buffer.Route :=
  ⟨String.ofList (cut routingPrefix xs).2, by
    rw [String.toList_ofList]
    exact cut_positive routingPrefix rfl _⟩

def compact : Scan → Reader
  | .field (.header o) xs => .header o (String.ofList xs)
  | .field (.body ch) xs => .body ch (hold xs)
  | .field (.tag e) xs => .tag e (String.ofList xs)
  | .field .value xs => .value (cut valuePrefix xs).2
  | .done info => .done info

theorem compact_jump (p : Next × List Item) :
    Prod.map compact id (jump p) = Reader.jump p := by
  obtain ⟨n, out⟩ := p
  cases n with
  | halt => rfl
  | enter z => cases z <;> rfl

theorem hold_step (xs : Word) (c : Char) :
    Buffer.body (hold xs) c = (newly routingPrefix xs c, hold (xs ++ [c])) := by
  have h := Buffer.body_eq (hold xs) c
  have t : (hold xs).val.toList = (cut routingPrefix xs).2 := String.toList_ofList
  rw [t, Prod.mk.injEq] at h
  apply Prod.ext
  · apply String.toList_inj.mp
    simp [newly, cut_append _ routing_closed xs [c], h.1]
  · apply Subtype.ext
    apply String.toList_inj.mp
    rw [h.2]
    simp [hold, cut_append _ routing_closed xs [c]]

theorem value_step (xs : Word) (c : Char) :
    Buffer.value (cut valuePrefix xs).2 c =
      (newly valuePrefix xs c, (cut valuePrefix (xs ++ [c])).2) := by
  have h := Buffer.value_eq (cut valuePrefix xs).2 c
  rw [Prod.mk.injEq] at h
  apply Prod.ext
  · apply String.toList_inj.mp
    simp [newly, cut_append _ value_closed xs [c], h.1]
  · simp [cut_append _ value_closed xs [c], h.2]

private theorem ofList_push (xs : Word) (c : Char) :
    String.ofList (xs ++ [c]) = (String.ofList xs).push c := by
  apply String.toList_inj.mp
  simp

private theorem tag_eq (e : Expect) (xs : Word) (c : Char) :
    Prod.map compact id (character (.tag e) xs c) = Reader.tagChar e (String.ofList xs) c := by
  simp only [character, Reader.tagChar, Bool.and_eq_true, String.isEmpty_iff,
    String.ofList_eq_empty_iff, List.isEmpty_iff, List.length_append,
    List.length_singleton, String.length_ofList]
  repeat' split
  all_goals first | rfl | (simp [compact_jump, Grammar.go, Reader.jump])
  all_goals first | (simp only [compact, ofList_push]) | grind

/-- The simulation goes from full histories to their finite residuals.
In particular it does not assume well-formed syntax. -/
theorem reader_refines : Rule.Refines read Reader.step compact := by
  intro s g
  cases s with
  | done => rfl
  | field z xs =>
    cases g with
    | char c =>
      cases z with
      | header o => simp [read, character, Prod.map, compact, Reader.step]
      | body ch => simp [read, character, Prod.map, compact, Reader.step, hold_step]
      | tag e => exact tag_eq e xs c
      | value =>
        simp only [read, character, compact, Reader.step, Reader.valueChar, value_step,
          Bool.or_eq_true, beq_iff_eq]
        repeat' split
        all_goals rfl
    | ctrl | shortUtf8 | badUtf8 =>
      cases z <;> simp [read, compact_jump, compact, Scan.pending, Reader.step,
        Reader.position, Reader.pending, hold]

theorem read_word (xs : List Glyph) :
    Prod.map compact id (Rule.trace read start xs) = Rule.trace Reader.step Reader.start xs :=
  reader_refines.trace_eq start xs

end Glimmer.Spec
