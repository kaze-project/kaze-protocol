import Glm53.Proof.JSON.Embed

/-! Read the JSON escaping of any parameter name from the wire spelling
of the argument object. Keys include control characters and empty names. -/
namespace Glm53.JSON
open Glimmer.JsonText Glimmer.Json.Internal

def before (first : Bool) (ps : Pairs) (h : Nat) (kw : Json) : Tape :=
  (Cursor.keyAt first, {stack := [.object ps ""], high := h, keyword := kw})

def valueAt (ps : Pairs) (key : String) (h : Nat) (kw : Json) : Tape :=
  (Cursor.wrap {}, {stack := [.object ps key], high := h, keyword := kw})

private def inside (ps : Pairs) (h : Nat) (kw : Json) (s : String) : Tape :=
  (⟨.str true .normal,[.obj],.object⟩, {stack := [.object ps ""], text := s, high := h, keyword := kw})

private theorem control (ps : Pairs) (h : Nat) (kw : Json) (s : String) (n : Nat) (small : n < 32) :
    run (inside ps h kw s) (("\\u00".push (n/16).digitChar).push (n%16).digitChar) =
      inside ps h kw (s.push (Char.ofNat n)) := by
  rw [run,String.foldl_eq_foldl_toList,String.toList_push,String.toList_push]
  change step (step (⟨.str true (.hex 1 0 false),[.obj],.object⟩, (inside ps h kw s).2)
    (n/16).digitChar) (n%16).digitChar = _
  have hi := Cursor.hex_digit (n/16) (by omega)
  have lo := Cursor.hex_digit (n%16) (by omega)
  have add : 16*(n/16) + n%16 = n := by omega
  simp [step,Cursor.step,inString,Builder.step,Builder.char,Builder.push,inside,
    hi,lo,add,show n < 55296 by omega]

private theorem short (ps : Pairs) (h : Nat) (kw : Json) (s : String) (a : Char)
    (ok : inString true .slash a = .str true .normal) (ne : a ≠ 'u') :
    run (inside ps h kw s) ("\\".push a) = inside ps h kw (s.push (Builder.unescape a)) := by
  rw [run,String.foldl_eq_foldl_toList,String.toList_push]
  change step (⟨.str true .slash,[.obj],.object⟩,(inside ps h kw s).2) a = _
  simp [step,Cursor.step,ok,Builder.step,Builder.char,ne,Builder.push,inside]

private theorem escaped_char (ps : Pairs) (h : Nat) (kw : Json) (s : String) (x : Char) :
    run (inside ps h kw s) (escChar "" x) = inside ps h kw (s.push x) := by
  unfold escChar
  split
  · exact short ps h kw s '"' rfl (by decide)
  · exact short ps h kw s '\\' rfl (by decide)
  · exact short ps h kw s 'n' rfl (by decide)
  · exact short ps h kw s 'r' rfl (by decide)
  · exact short ps h kw s 't' rfl (by decide)
  · exact short ps h kw s 'b' rfl (by decide)
  · exact short ps h kw s 'f' rfl (by decide)
  split
  · next small => simpa using control ps h kw s x.toNat small
  · simp_all [run,String.foldl_eq_foldl_toList,step,inside,Cursor.step,inString,
      Builder.step,Builder.char,Builder.push]

private theorem escaped_key (ps : Pairs) (h : Nat) (kw : Json) (s : String) (xs : List Char) :
    run (inside ps h kw s) (escape (String.ofList xs)) = inside ps h kw (s ++ String.ofList xs) := by
  induction xs generalizing s with
  | nil => simp [run,String.foldl_eq_foldl_toList]
  | cons x xs ih =>
    have first : escape (String.singleton x) = escChar "" x := by
      simp [escape,String.foldl_eq_foldl_toList]
    rw [String.ofList_cons,escape_append,first,run_append,escaped_char,ih,
      ← String.append_assoc,String.append_singleton]

theorem read_key (first : Bool) (ps : Pairs) (h : Nat) (kw : Json) (key : String) :
    run (before first ps h kw) (quote key ++ ": ") = valueAt ps key h kw := by
  have start : run (before first ps h kw) "\"" = inside ps h kw "" := by
    rw [run,String.foldl_eq_foldl_toList]
    cases first <;> rfl
  have esc := escaped_key ps h kw "" key.toList
  simp only [String.ofList_toList,String.empty_append] at esc
  rw [quote,run_append,run_append,run_append,start,esc]
  simp only [run,String.foldl_eq_foldl_toList]
  rfl

end Glm53.JSON
