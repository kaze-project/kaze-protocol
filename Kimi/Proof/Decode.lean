import Kimi.Proof.Json
import Glimmer.Proof.Forced

namespace Kimi.Spec
open Glimmer (Json Kind Hint)
open Glimmer.JsonText (Cursor classify)

/-- With a hint allowing just string and object, every other root already
forces a string. The cursor's proven extension property then excludes a
later change to an object. -/
private def hint : Hint := some [.string, .object]

private theorem non_object (c : Char) (nw : Kaze.jsonWhitespace c ≠ true)
    (ne : c ≠ '{') : (Cursor.step {} c).forced hint = true := by
  simp only [Cursor.step, nw, Cursor.openValue]
  repeat' split
  all_goals first | contradiction | rfl

private theorem first_brace (cs : List Char)
    (h : (cs.foldl Cursor.step {}).finish = some .object) :
    (cs.dropWhile Kaze.jsonWhitespace).head? = some '{' := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    by_cases w : Kaze.jsonWhitespace c = true
    · have e : Cursor.step {} c = {} := by simp [Cursor.step, w]
      rw [List.foldl_cons, e] at h
      simpa [List.dropWhile, w] using ih h
    rw [List.dropWhile_cons_of_neg w]
    by_cases he : c = '{'
    · simp [he]
    have f := Cursor.forced_run _ _ (non_object c w he) (String.ofList cs)
    rw [Cursor.run, String.foldl_eq_foldl_toList, String.toList_ofList] at f
    rw [List.foldl_cons] at h
    generalize cs.foldl Cursor.step (Cursor.step {} c) = q at h f
    have eq : q.root = .object := by
      unfold Cursor.finish at h
      repeat' split at h
      all_goals first | contradiction | exact Option.some.inj h
    simp [Cursor.forced, eq, show Hint.keepsRaw hint .object = false by rfl,
      Cursor.dead_iff] at f
    simp [Cursor.finish, f] at h

theorem object_opens (s : String) (h : classify s = some .object) :
    (s.toList.dropWhile Kaze.jsonWhitespace).head? = some '{' := by
  rw [classify, String.foldl_eq_foldl_toList] at h
  exact first_brace _ h

end Kimi.Spec

namespace Kimi.Spec

theorem Args.decodes {a : Args} (h : a.Valid) :
    ∃ ps, Glimmer.Json.parse a.text = .ok (.obj ps) :=
  Glimmer.Json.parse_object_ws _ (object h) (object_opens _ (object h))

end Kimi.Spec
