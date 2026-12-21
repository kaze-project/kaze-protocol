import Glimmer.Proof.JsonText
import Glimmer.Schema

namespace Glimmer.JsonText
namespace Cursor

theorem run_append (s : Cursor) (x y : String) :
    s.run (x ++ y) = (s.run x).run y := by
  simp [run, String.foldl_eq_foldl_toList]

@[simp] theorem run_empty (s : Cursor) : s.run "" = s := by
  simp [run, String.foldl_eq_foldl_toList]

theorem run_push (s : Cursor) (x : String) (c : Char) :
    s.run (x.push c) = (s.run x).step c := by
  simp [run, String.foldl_eq_foldl_toList]

def stringPhase (key : Bool) (ps : List Container) (root : Kind) : Cursor :=
  ⟨.str key .normal, ps, root⟩

theorem hex_digit (n : Nat) (h : n < 16) :
    hexValue? n.digitChar = some n := by
  have aux : ∀ j : Fin 16, hexValue? j.val.digitChar = some j.val := by decide
  exact aux ⟨n, h⟩

private theorem control_escape (k : Bool) (ps : List Container) (root : Kind)
    (n : Nat) (h : n < 32) :
    (stringPhase k ps root).run
        (("\\u00".push (n / 16).digitChar).push (n % 16).digitChar) =
      stringPhase k ps root := by
  rw [run_push, run_push]
  have first : (stringPhase k ps root).run "\\u00" =
      ⟨.str k (.hex 1 0 false), ps, root⟩ := by
    rw [run, String.foldl_eq_foldl_toList]
    rfl
  rw [first]
  have a := hex_digit (n/16) (by omega)
  have b := hex_digit (n%16) (by omega)
  simp [step, inString, a, b, stringPhase, show 16 * (n/16) + n%16 < 55296 by omega]

theorem escaped_one (k : Bool) (ps : List Container) (root : Kind) (c : Char) :
    (stringPhase k ps root).run (escChar "" c) = stringPhase k ps root := by
  unfold escChar
  split
  all_goals try (rw [run, String.foldl_eq_foldl_toList]; rfl)
  split
  · simpa using control_escape k ps root c.toNat (by assumption)
  · rw [run_push, run_empty]
    simp_all [step, stringPhase, inString]

theorem escaped (k : Bool) (ps : List Container) (root : Kind) (text : String) :
    (stringPhase k ps root).run (escape text) = stringPhase k ps root := by
  let s := stringPhase k ps root
  suffices ∀ cs : List Char, ∀ acc : String, s.run acc = s → s.run (cs.foldl escChar acc) = s by
    simpa [escape, String.foldl_eq_foldl_toList, s] using this text.toList "" (run_empty s)
  intro cs
  induction cs with
  | nil => intro acc ha; exact ha
  | cons c cs ih =>
    intro acc ha
    rw [List.foldl_cons]
    apply ih
    have e : escChar acc c = acc ++ escChar "" c := by
      simpa using escChar_append acc "" c
    rw [e, run_append, ha]
    exact escaped_one ..

end Cursor

/-- Quoting any sequence of Unicode scalars yields exactly one JSON string. -/
theorem quote_valid (s : String) : classify (quote s) = some .string := by
  change (Cursor.run {} (quote s)).finish = _
  rw [quote, Cursor.run_append, Cursor.run_append]
  have start : Cursor.run {} "\"" = Cursor.stringPhase false [] .string := by
    rw [Cursor.run, String.foldl_eq_foldl_toList]
    rfl
  rw [start, Cursor.escaped, Cursor.run, String.foldl_eq_foldl_toList]
  rfl

end Glimmer.JsonText

namespace Glimmer

theorem encode_valid (h : Hint) (s : String) :
    JsonText.classify (encodeValue h s).json = some (encodeValue h s).kind := by
  unfold encodeValue encodeClassified
  dsimp only
  split
  · exact JsonText.quote_valid _
  · cases e : JsonText.classify s.trimAscii.copy with
    | none => exact JsonText.quote_valid _
    | some k =>
      simp only
      split
      · exact JsonText.quote_valid _
      · simpa using e

end Glimmer
