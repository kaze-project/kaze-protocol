import Glimmer.Proof.Attributes
import Glimmer.Proof.Value
import Glimmer.Proof.TextTurn

namespace Glimmer.Spec
open Kaze

theorem simple_recipient (n : String) (h : Simple n) (ne : n ≠ "") :
    Grammar.recipient .initial (" to=" ++ n) = some n := by
  rw [Grammar.recipient, String.toList_append]
  change Grammar.routeWord (' ' :: 't' :: 'o' :: '=' :: n.toList) = _
  have he : n.toList.takeWhile nameChar = n.toList := by
    simpa using (List.takeWhile_append_of_pos (l₂ := []) (List.all_eq_true.mp h))
  simp [Grammar.routeWord, he, Kaze.jsonWhitespace, ne]

private theorem quoted_ok (s : String) :
    Grammar.quoted '"' ((escapeAttr s).toList ++ ['"']) = some s := by
  have a : ∀ c ∈ (escapeAttr s).toList, (c != '"') = true := by
    intro c hc
    have ne := (attribute_safe s).1
    simp; intro e; subst c; contradiction
  unfold Grammar.quoted
  rw [List.takeWhile_append_of_pos a]
  simp [decode_attribute]

theorem named_ok (head name : String) :
    Grammar.namedTag head (named head name) = some name := by
  let w := " name=\"".toList ++ (escapeAttr name).toList ++ ['"']
  have e : (named head name).toList = head.toList ++ w := by
    simp only [named, String.toList_append, w]; rfl
  have hp : head.toList.isPrefixOf (head.toList ++ w) = true :=
    List.isPrefixOf_iff_prefix.mpr (List.prefix_append ..)
  unfold Grammar.namedTag
  simp only [e, hp, List.drop_left]
  change Grammar.quoted '"' ((escapeAttr name).toList ++ ['"']) = some name
  exact quoted_ok name

theorem textWord_append (x y : String) : textWord (x ++ y) = textWord x ++ textWord y := by
  simp [textWord]

private theorem tag_run (e : Expect) (xs ys : Word) (h : xs ≠ []) (no : '>' ∉ ys) :
    Rule.trace read (.field (.tag e) xs) (ys.map Glyph.char) =
      (.field (.tag e) (xs ++ ys), []) := by
  induction ys generalizing xs with
  | nil => simp
  | cons c ys ih =>
    simp at no
    have hc := Ne.symm no.1
    have notEmpty : (xs ++ [c]) ≠ [] := by simp
    have he := ih _ notEmpty no.2
    simp only [List.map_cons, Rule.trace, read, character, Bool.and_eq_true, List.isEmpty_iff,
      h, false_and, hc, ↓reduceIte, he]
    simp

theorem tag_exact (e : Expect) (tag : String) (z : Zone) (out : List Item)
    (h : tag.toList.head? = some '<') (no : '>' ∉ tag.toList)
    (ok : Grammar.tag e tag = some (z, out)) :
    Rule.trace read (.field (.tag e) []) (textWord (tag ++ ">")) =
      (.field z [], out) := by
  obtain ⟨cs, he⟩ := List.head?_eq_some_iff.mp h
  rw [he] at no
  have aux : Rule.trace read (.field (.tag e) []) (textWord tag) =
      (.field (.tag e) tag.toList, []) := by
    rw [textWord, he, List.map_cons, Rule.trace]
    change (let r := Rule.trace read (.field (.tag e) ['<']) (cs.map Glyph.char)
            (r.1, [] ++ r.2)) = _
    rw [tag_run _ _ _ (by simp) (fun t => no (.tail _ t))]
    rfl
  rw [textWord_append, Rule.trace_append, aux]
  have neq : tag ≠ "" := by intro eq; simp [eq] at he
  have last : textWord ">" = [.char '>'] := rfl
  simp [last, Rule.trace, read, character, neq, ok, Grammar.go, jump]

private theorem named_safe {h s : String} (a : '>' ∉ h.toList) :
    '>' ∉ (named h s).toList := by
  have hp : '>' ∉ " name=\"".toList := by decide
  have hq : '>' ∉ "\"".toList := by decide
  simp only [named, String.toList_append, List.mem_append]
  exact fun x => x.elim a fun y => y.elim (fun t => t.elim hp (attribute_safe s).2) hq

private theorem named_head (h s : String) (a : h.toList.head? = some '<') :
    (named h s).toList.head? = some '<' := by
  obtain ⟨xs, hx⟩ := List.head?_eq_some_iff.mp a
  simp only [named, String.toList_append, hx, List.cons_append, List.head?_cons]

theorem invoke_tag (name : String) (ne : name ≠ "") :
    Rule.trace read (.field (.tag .firstInvoke) []) (textWord (named "<atem:invoke" name ++ ">")) =
      (.field (.tag .parameter) [], [.invoke name]) := by
  apply tag_exact _ _ _ _ (named_head _ _ rfl) (named_safe (by decide))
  have no : (Expect.firstInvoke == Expect.nextInvoke) = false := rfl
  simp [Grammar.tag, no, named_ok, guard, ne]

theorem param_tag (name : String) :
    Rule.trace read (.field (.tag .parameter) []) (textWord (named "<atem:parameter" name ++ ">")) =
      (.field .value [], [.param name]) := by
  apply tag_exact _ _ _ _ (named_head _ _ rfl) (named_safe (by decide))
  have ne : named "<atem:parameter" name ≠ "</atem:invoke" := by
    intro he
    have he' := congrArg (fun s => s.toList[1]?) he
    change some 'a' = some '/' at he'
    contradiction
  simp [Grammar.tag, ne, named_ok]

theorem skip_lf (e : Expect) (xs : List Glyph) :
    Rule.trace read (.field (.tag e) []) (.char '\n' :: xs) =
      Rule.trace read (.field (.tag e) []) xs := by
  rw [Rule.trace]; rfl

end Glimmer.Spec
