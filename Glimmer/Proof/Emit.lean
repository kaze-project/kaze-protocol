import Glimmer.Emit
import Glimmer.Spec.Emit
import Kaze.Proof.Stream
import Glimmer.Proof.Forced

namespace Glimmer
open Kaze

theorem Hint.admits_string (h : Hint) (e : Hint.onlyString h = true) :
    Hint.admits h .string = true := by
  match h with
  | none | some [] => contradiction
  | some (k :: ks) =>
    simp [Hint.onlyString] at e
    simp [Hint.admits, e.1]

theorem string_verbatim (h : Hint) (e : Hint.onlyString h = true) (raw : String) :
    encodeValue h raw = ⟨.string, JsonText.quote raw⟩ := by
  simp [encodeValue, encodeClassified, e]

theorem Tools.normalize_exact (ts : Tools) (name : String) (t : Tool)
    (h : Tools.lookup ts name = some t) : Tools.normalize ts name = name := by
  simp [Tools.normalize, h]

/-- The parser cannot silently invent a different unregistered tool name. -/
theorem Tools.normalize_known (ts : Tools) (name : String) :
    Tools.normalize ts name = name ∨ (Tools.lookup ts (Tools.normalize ts name)).isSome := by
  unfold Tools.normalize
  dsimp
  repeat' split
  all_goals simp_all [Option.isSome_iff_ne_none]

namespace Spec

namespace Field

@[simp] theorem spelling_push (f : Field) (s : String) :
    (f.push s).spelling = f.spelling ++ s := by simp [spelling, push]

@[simp] theorem cursor_push (f : Field) (s : String) :
    (f.push s).cursor = f.cursor.run s := by
  simp [cursor, JsonText.Cursor.run_append]

@[simp] theorem hint_push (f : Field) (s : String) : (f.push s).hint = f.hint := rfl

@[simp] theorem key_push (f : Field) (s : String) : (f.push s).key = f.key := rfl

@[simp] theorem stream_init (k : String) (h : Hint) :
    (Field.mk k h []).stream = Hint.onlyString h := by
  simp [stream, cursor, spelling]

theorem stream_more (f : Field) (s : String) (e : f.stream = true) :
    (f.push s).stream = true := by
  rw [stream, Bool.or_eq_true] at e ⊢
  rcases e with e|e
  · exact .inl e
  · exact .inr (by rw [cursor_push, hint_push, JsonText.Cursor.forced_run _ _ e])

theorem verbatim (f : Field) (e : f.stream = true) :
    encodeValue f.hint f.spelling = ⟨.string, JsonText.quote f.spelling⟩ := by
  rw [stream, Bool.or_eq_true] at e
  rcases e with e|e
  · exact string_verbatim _ e _
  · exact JsonText.Cursor.forced_text _ _ e

end Field

def forgetField : Option Field → Glimmer.Field
  | none => .idle
  | some f =>
    if f.stream then .string f.key (!Hint.admits f.hint .string)
    else .buffered f.key f.hint f.spelling f.cursor

def compactWriter : Writer → Glimmer.Writer
  | .between i r => .between i r
  | .call i r root keys f => .call i r root (.ofList keys) (forgetField f)

private theorem add_key (xs : List String) (k : String) :
    Std.HashSet.ofList (xs ++ [k]) = (Std.HashSet.ofList xs).insert k := by
  rw [Std.HashSet.ofList_eq_insertMany_empty, Std.HashSet.insertMany_append,
    Std.HashSet.insertMany_list_singleton, ← Std.HashSet.ofList_eq_insertMany_empty]

private theorem data_refines (ts : Tools) (i : Nat) (r : String) (root : Json)
    (ks : List String) (f : Option Field) (s : String) :
    Prod.map compactWriter id (emit ts (.call i r root ks f) (.data s)) =
      Glimmer.Writer.step ts (compactWriter (.call i r root ks f)) (.data s) := by
  cases f with
  | none => rfl
  | some f =>
    by_cases e : f.stream = true
    · simp [emit, Field.events, compactWriter, Prod.map, forgetField, Glimmer.Writer.step, e,
        f.stream_more _ e]
    · have h := e
      simp [Field.stream] at h
      have split : (f.push s).stream = (f.cursor.run s).forced f.hint := by
        simp [Field.stream, h.1]
      simp [emit, Field.events, compactWriter, Prod.map, forgetField, Glimmer.Writer.step, e,
        split]
      split <;> rfl

private theorem end_refines (ts : Tools) (i : Nat) (r : String) (root : Json)
    (ks : List String) (f : Option Field) (recov : Bool) :
    Prod.map compactWriter id (emit ts (.call i r root ks f) (.endParam recov)) =
      Glimmer.Writer.step ts (compactWriter (.call i r root ks f)) (.endParam recov) := by
  cases f with
  | none => rfl
  | some f =>
    by_cases e : f.stream = true
    · simp only [emit, compactWriter, Prod.map, forgetField, Glimmer.Writer.step, e,
        endField, f.verbatim e, ↓reduceIte, id]
    · have kind : f.cursor.finish = JsonText.classify f.spelling.trimAscii.copy :=
        JsonText.Cursor.classify_trim f.spelling
      simp [emit, compactWriter, Prod.map, forgetField, Glimmer.Writer.step, e,
        endField, Glimmer.Writer.closeField, encodeValue, kind]

theorem writer_refines (ts : Tools) : Rule.Refines (emit ts) (Glimmer.Writer.step ts) compactWriter := by
  intro w x
  cases w with
  | between i r =>
    cases x <;> first | rfl | simp [emit, compactWriter, Prod.map, Glimmer.Writer.step, schemaOf, forgetField]
  | call i r root keys f =>
    cases x with
    | data => exact data_refines ..
    | endParam => exact end_refines ..
    | param k =>
      simp only [emit, compactWriter, Glimmer.Writer.step, Glimmer.Writer.openField,
        Std.HashSet.contains_ofList, Std.HashSet.isEmpty_ofList]
      split
      · rfl
      · let hint := (Schema.property root k).hint
        by_cases only : Hint.onlyString hint = true
        · have adm := Hint.admits_string _ only
          unfold hint at only adm
          simp [Prod.map, compactWriter, forgetField, add_key, only, adm]
        · unfold hint at only
          simp [Prod.map, compactWriter, forgetField, add_key, only, Field.spelling, Field.cursor]
    | endInvoke =>
      simp [emit, compactWriter, Glimmer.Writer.step, Prod.map, Std.HashSet.contains_ofList]
    | _ => rfl

theorem write_word (ts : Tools) (xs : List Item) :
    Prod.map compactWriter id (Rule.trace (emit ts) writerStart xs) =
      Rule.trace (Glimmer.Writer.step ts) Glimmer.Writer.start xs :=
  (writer_refines ts).trace_eq writerStart xs

end Spec
end Glimmer
