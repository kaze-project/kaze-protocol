import Glimmer.Spec.Template

/-! The five entities used in attributes can be decoded exactly once.
The property applies to arbitrary already-sanitized Unicode keys. -/
namespace Glimmer.Spec

private theorem decoded_one (acc : String) (c : Char) (xs : Word) :
    Grammar.decodeAttr acc (attributeChar c ++ xs) = Grammar.decodeAttr (acc.push c) xs := by
  unfold attributeChar
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [List.singleton_append, Grammar.decodeAttr.eq_def]
    dsimp only
    split <;> first | contradiction | rfl

theorem decode_attribute (s : String) : Grammar.decodeAttr "" (escapeAttr s).toList = s := by
  have h (xs : Word) (a : String) :
      Grammar.decodeAttr a (xs.flatMap attributeChar) = a ++ String.ofList xs := by
    induction xs generalizing a with
    | nil => simp [Grammar.decodeAttr]
    | cons x xs ih =>
      rw [List.flatMap_cons, decoded_one, ih, String.ofList_cons]
      simp [String.push_eq_append, -String.append_singleton, String.append_assoc]
  simp [escapeAttr, h]

theorem attribute_safe (s : String) :
    '"' ∉ (escapeAttr s).toList ∧ '>' ∉ (escapeAttr s).toList := by
  have good (c : Char) : '"' ∉ attributeChar c ∧ '>' ∉ attributeChar c := by
    unfold attributeChar
    split
    · decide
    · decide
    · decide
    · decide
    · decide
    · simp_all; grind
  simp only [escapeAttr, String.toList_ofList, List.mem_flatMap]
  exact ⟨fun ⟨c,_,h⟩ => (good c).1 h, fun ⟨c,_,h⟩ => (good c).2 h⟩

end Glimmer.Spec
