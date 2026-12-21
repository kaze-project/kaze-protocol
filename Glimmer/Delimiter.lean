import Glimmer.Spec.Delimiter

namespace Glimmer
namespace Buffer

/-- Tail search with the rejected prefix in output order. -/
@[specialize] def seek (p : Word → Bool) (acc : String) : Word → String × Word
  | [] => (acc, [])
  | x :: xs =>
    if p (x :: xs) then (acc, x :: xs)
    else seek p (acc.push x) xs

theorem seek_ok (p : Word → Bool) (h : p [] = true) (acc : String) (w : Word) :
    p (seek p acc w).2 = true := by
  induction w generalizing acc with
  | nil => exact h
  | cons x xs ih =>
    rw [seek]
    split
    · assumption
    · exact ih _

theorem extend (w : Word) (h : routingPrefix w = true)
    (n : 3 ≤ w.length) (c : Char) (hc : nameChar c = true) :
    routingPrefix (w ++ [c]) = true := by
  fun_cases routingPrefix w
  all_goals simp_all [routingPrefix]

/-- Proof erased by the compiler. An arbitrary number of recipient characters
can be pushed without rescanning the candidate. -/
abbrev Route := {s : String // routingPrefix s.toList = true}

def empty : Route := ⟨"", rfl⟩

@[inline] def body (w : Route) (c : Char) : String × Route :=
  if w.val = "" ∧ c ≠ 't' then
    (String.singleton c, empty)
  else if h' : 3 ≤ w.val.length ∧ nameChar c = true then
    ("", ⟨w.val.push c, by
      rw [String.toList_push]
      exact extend _ w.property (by rw [String.length_toList]; exact h'.1) c h'.2⟩)
  else
    let r := seek routingPrefix "" (w.val.toList ++ [c])
    (r.1, ⟨String.ofList r.2, by
      rw [String.toList_ofList]
      exact seek_ok routingPrefix rfl _ _⟩)

/-- The common path through a string argument performs no marker search. -/
@[inline] def value (w : Word) (c : Char) : String × Word :=
  if w.isEmpty && c != '<' && c != '\n' then (String.singleton c, [])
  else seek valuePrefix "" (w ++ [c])

end Buffer
end Glimmer
