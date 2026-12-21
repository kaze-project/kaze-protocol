import Glimmer.JsonText

namespace Glimmer.JsonText

theorem escChar_append (x y : String) (c : Char) :
    escChar (x ++ y) c = x ++ escChar y c := by
  unfold escChar
  repeat' split
  all_goals simp [String.push_eq_append, -String.append_singleton, String.append_assoc]

theorem escape_prefix (x y : String) : y.foldl escChar x = x ++ escape y := by
  simp only [escape, String.foldl_eq_foldl_toList]
  suffices ∀ (cs : List Char) (z : String),
      cs.foldl escChar (x ++ z) = x ++ cs.foldl escChar z by
    simpa using this y.toList ""
  intro cs z
  induction cs generalizing z with
  | nil => rfl
  | cons a cs ih => rw [List.foldl_cons, List.foldl_cons, escChar_append, ih]

@[simp] theorem escape_empty : escape "" = "" := by simp [escape, String.foldl_eq_foldl_toList]

theorem escape_append (s t : String) : escape (s ++ t) = escape s ++ escape t := by
  rw [← escape_prefix, escape, escape]
  simp [String.foldl_eq_foldl_toList]

end Glimmer.JsonText
