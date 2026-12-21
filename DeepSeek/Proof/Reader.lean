import DeepSeek.Reader
import DeepSeek.Spec.Reader
import Kaze.Proof.Stream

namespace DeepSeek
open Kaze

@[simp] theorem spell_nil : spell [] = "" := rfl

@[simp] theorem spell_cons (x : Atom) (xs : Word) :
    spell (x :: xs) = x.text ++ spell xs := by simp [spell]

@[simp] theorem spell_append (xs ys : Word) :
    spell (xs ++ ys) = spell xs ++ spell ys := by
  induction xs <;> simp_all [String.append_assoc]

@[simp] theorem spell_letters (s : String) : spell (letters s) = s := by
  suffices ∀ xs : List Char, spell (xs.map Atom.char) = String.ofList xs from
    (this s.toList).trans String.ofList_toList
  intro xs
  induction xs <;> simp_all [Atom.text, String.ofList_cons]

namespace Spec

theorem cut_join (k : Span) (xs : Word) : (cut k xs).1 ++ (cut k xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [cut]; split <;> simp [ih]

theorem possible (k : Span) (xs : Word) : k.candidate (cut k xs).2 = true := by
  induction xs with
  | nil => cases k <;> rfl
  | cons a xs ih => rw [cut]; split <;> assumption

/-- No still-possible marker can begin inside the published prefix. -/
theorem longest (k : Span) {xs ys : Word} (hs : ys <:+ xs) (hp : k.candidate ys = true) :
    ys <:+ (cut k xs).2 := by
  induction xs with
  | nil => exact hs
  | cons x xs ih =>
    rw [cut]
    split
    · exact hs
    · apply ih
      obtain ⟨front,e⟩ := hs
      cases front with
      | nil => simp only [List.nil_append] at e; subst ys; contradiction
      | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at e
        exact ⟨bs, e.2⟩

theorem leftClosed (k : Span) (x y : Word) (h : k.candidate (x ++ y) = true) :
    k.candidate x = true := by
  have pre := List.prefix_append x y
  cases k <;> simp only [Span.candidate, Bool.or_eq_true, List.isPrefixOf_iff_prefix] at h ⊢
  · exact h.imp pre.trans pre.trans
  · exact pre.trans h

/-- Compacting a span to its undecided suffix is lossless for every continuation. -/
theorem cut_append (k : Span) (xs ys : Word) :
    cut k (xs ++ ys) =
      let a := cut k xs
      let b := cut k (a.2 ++ ys)
      (a.1 ++ b.1, b.2) := by
  induction xs with
  | nil => simp [cut]
  | cons x xs ih =>
    by_cases e : k.candidate (x :: xs) = true
    · rw [cut.eq_2 k x xs, ite_eq_left e]; simp
    · have ne : ¬ k.candidate (x :: (xs ++ ys)) = true := fun t => e (leftClosed _ _ ys t)
      rw [List.cons_append, cut, ite_eq_right ne, cut.eq_2 k x xs, ite_eq_right e, ih]
      rfl

theorem cut_candidate {k : Span} {xs : Word} (h : k.candidate xs = true) :
    cut k xs = ([], xs) := by
  cases xs with
  | nil => rfl
  | cons => rw [cut, ite_eq_left h]

end Spec

namespace Reader
open Spec

theorem seek_eq (k : Span) (s : String) (w : Word) :
    seek k s w = (s ++ spell (cut k w).1, (cut k w).2) := by
  induction w generalizing s with
  | nil => simp [seek, cut]
  | cons x xs ih =>
    rw [seek, cut]
    split
    · simp
    · rw [ih]; simp [String.append_assoc]

theorem advance_eq (k : Span) (w : Word) (a : Atom) :
    advance k w a = (spell (cut k (w ++ [a])).1, (cut k (w ++ [a])).2) := by
  unfold advance
  split
  · next h =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, bne_iff_ne, beq_iff_eq] at h
    have no : k.candidate [a] = false := by
      cases k <;> simp [Span.candidate, framedStart, callsStart, parameterEnd,
        List.isPrefixOf_cons_cons, h.1.2] at h ⊢
      exact h.2
    simp [h.1.1, cut, no]
  · simp [seek_eq]

end Reader

namespace Spec

def compact : Scan → Reader
  | .thinking => .thinking
  | .history k xs => .span k (cut k xs).2
  | .tag e t => .tag e t
  | .afterBlock => .afterBlock
  | .done i => .done i

@[simp] theorem compact_start (m : Mode) : compact (start m) = Reader.start m := by
  cases m <;> rfl

private theorem span_step (k : Span) (xs : Word) (a : Atom) :
    Prod.map compact id (extend k xs a) = Reader.consume k (cut k xs).2 a := by
  simp only [extend, Reader.consume, Reader.advance_eq, cut_append k xs [a],
    List.drop_left]
  split <;> simp only [Prod.map, compact, id_eq, cut_append k xs [a]]

theorem reader_refines : Rule.Refines read Reader.step compact := by
  intro s x
  cases s with
  | done => rfl
  | afterBlock => cases x <;> rfl
  | thinking =>
    cases x with
    | atom a =>
      cases a with
      | char => rfl
      | marker m => cases m <;> rfl
    | _ => rfl
  | tag e t =>
    cases x with
    | atom a =>
      simp only [read, compact, Reader.step, Reader.accept]
      cases Grammar.tag e t a <;> rfl
    | _ => rfl
  | history k xs =>
    cases x with
    | atom a =>
      cases k <;> cases a with
      | char => exact span_step ..
      | marker m => cases m <;> first | rfl | exact span_step ..
    | _ => rfl

theorem read_word (m : Mode) (xs : List Glyph) :
    Prod.map compact id (Rule.trace read (start m) xs) =
      Rule.trace Reader.step (Reader.start m) xs := by
  rw [reader_refines.trace_eq, compact_start]

end Spec
end DeepSeek
