import Kimi.Spec.Attribute

namespace Kimi.Spec

private theorem unescape_one (a : String) (c : Char) :
    (attrChar c).foldl Tag.entity (a, "") = (a.push c, "") := by
  have start : Tag.entity (a, "") '&' = (a, "&") := by simp [Tag.entity]
  unfold attrChar
  split
  · rw [show "&amp;".toList = ['&','a','m','p',';'] from rfl, List.foldl_cons, start,
      List.foldl_cons, show Tag.entity (a, "&") 'a' = (a, "&a") from rfl,
      List.foldl_cons, show Tag.entity (a, "&a") 'm' = (a, "&am") from rfl,
      List.foldl_cons, show Tag.entity (a, "&am") 'p' = (a, "&amp") from rfl]
    rfl
  · rw [show "&quot;".toList = ['&','q','u','o','t',';'] from rfl, List.foldl_cons, start,
      List.foldl_cons, show Tag.entity (a, "&") 'q' = (a, "&q") from rfl,
      List.foldl_cons, show Tag.entity (a, "&q") 'u' = (a, "&qu") from rfl,
      List.foldl_cons, show Tag.entity (a, "&qu") 'o' = (a, "&quo") from rfl,
      List.foldl_cons, show Tag.entity (a, "&quo") 't' = (a, "&quot") from rfl]
    rfl
  · simp_all [Tag.entity]

theorem unescape_escape (s : String) : Tag.unescape (escapeAttr s) = s := by
  have h (cs : List Char) (a : String) :
      (cs.flatMap attrChar).foldl Tag.entity (a, "") = (a ++ String.ofList cs, "") := by
    induction cs generalizing a with
    | nil => simp
    | cons c cs ih =>
      rw [List.flatMap_cons, List.foldl_append, unescape_one, ih, String.ofList_cons]
      simp [String.push_eq_append, -String.append_singleton, String.append_assoc]
  simp [escapeAttr, Tag.unescape, String.foldl_eq_foldl_toList, h]

theorem attr_safe (s : String) : '"' ∉ (escapeAttr s).toList := by
  have h (c : Char) : '"' ∉ attrChar c := by
    unfold attrChar
    split
    · decide
    · decide
    · simp_all; grind
  simp only [escapeAttr, String.toList_ofList, List.mem_flatMap]
  exact fun ⟨c, _, hc⟩ => h c hc

private theorem splitPart_plain (cs : List Char) (x : String) (xs : List String)
    (h : '"' ∉ cs) :
    cs.foldl Tag.splitPart (x :: xs) = (x ++ String.ofList cs) :: xs := by
  induction cs generalizing x with
  | nil => simp
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.foldl_cons, Tag.splitPart, ite_eq_right (by simp [Ne.symm h.1]), ih _ h.2,
      String.ofList_cons]
    simp [String.push_eq_append, -String.append_singleton, String.append_assoc]

private theorem splitPart_string (s : String) (xs : List String) (h : '"' ∉ s.toList) :
    s.toList.foldl Tag.splitPart ("" :: xs) = s :: xs := by
  simpa using splitPart_plain s.toList "" xs h

private theorem parts_of_intercalate (a b c d : String)
    (ha : '"' ∉ a.toList) (hb : '"' ∉ b.toList) (hc : '"' ∉ c.toList) (hd : '"' ∉ d.toList) :
    Tag.parts (a ++ "\"" ++ b ++ "\"" ++ c ++ "\"" ++ d ++ "\"") = [a,b,c,d,""] := by
  simp only [Tag.parts, String.foldl_eq_foldl_toList, String.toList_append, List.foldl_append,
    show "\"".toList = ['"'] by rfl, List.foldl_cons, List.foldl_nil,
    splitPart_string a _ ha, splitPart_string b _ hb, splitPart_string c _ hc,
    splitPart_string d _ hd, Tag.splitPart, beq_self_eq_true, ↓reduceIte, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.reduceLT]
  rfl

@[simp] theorem assistant_ok (name : String) :
    Tag.assistant (attr "message role=\"assistant\" name=\"" name) = true := by
  have e := parts_of_intercalate "message role=" "assistant" " name=" (escapeAttr name)
    (by decide) (by decide) (by decide) (attr_safe _)
  simp only [show "message role=" ++ "\"" ++ "assistant" ++ "\"" ++ " name=" ++ "\"" =
      "message role=\"assistant\" name=\"" from rfl] at e
  simp [Tag.assistant, attr, e]

theorem call_ok (name index : String) (valid : name ≠ "") :
    Tag.call? (callHeader name index) = some (name, some index) := by
  have e := parts_of_intercalate "call tool=" (escapeAttr name) " index=" (escapeAttr index)
    (by decide) (attr_safe _) (by decide) (attr_safe _)
  have nv : escapeAttr name ≠ "" := by
    intro h
    apply valid
    rw [← unescape_escape name, h]
    simp [Tag.unescape, String.foldl_eq_foldl_toList]
  have h : Tag.parts (callHeader name index) =
      ["call tool=", escapeAttr name, " index=", escapeAttr index, ""] := by
    simpa only [callHeader, attr, String.append_assoc, show " index=\"" = " index=" ++ "\"" from rfl,
      show "call tool=\"" = "call tool=" ++ "\"" from rfl] using e
  simp [Tag.call?, h, unescape_escape, guard, nv]

theorem field_ok (key : String) (ty : Ty) :
    Tag.field? (fieldHeader key ty) = some (key, ty) := by
  have e := parts_of_intercalate "argument key=" (escapeAttr key) " type=" (escapeAttr ty.name)
    (by decide) (attr_safe _) (by decide) (attr_safe _)
  have h : Tag.parts (fieldHeader key ty) =
      ["argument key=", escapeAttr key, " type=", escapeAttr ty.name, ""] := by
    simpa only [fieldHeader, attr, String.append_assoc, show " type=\"" = " type=" ++ "\"" from rfl,
      show "argument key=\"" = "argument key=" ++ "\"" from rfl] using e
  have t : Ty.ofName? ty.name = some ty := by cases ty <;> rfl
  simp [Tag.field?, h, unescape_escape, t]

end Kimi.Spec
