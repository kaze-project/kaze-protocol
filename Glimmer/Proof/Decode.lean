import Glimmer.Proof.JsonPrefix
import Glimmer.Proof.Nesting

/-! The recognizer and the actual JSON decoder agree on acceptance. Also
check the meaning of every possible quoted field, not just its syntax. -/
namespace Glimmer.Json
open Internal JsonText

private abbrev State := Cursor × Builder × Nat

private def advance (c : Char) (s : State) : Except String (ForInStep State) :=
  let next := s.1.step c
  match next.phase with
  | .error => .error s!"invalid JSON at character {s.2.2}"
  | _ => .ok (.yield (next, s.2.1.step s.1.phase next.phase c, s.2.2 + 1))

private def finalValue (s : State) : Except String Json :=
  if s.1.finish.isNone then .error "unfinished JSON"
  else match s.1.phase with
    | .num _ => .ok s.2.1.number.result
    | _ => .ok s.2.1.result

private def decode (s : State) (xs : List Char) : Except String Json :=
  (forIn xs s advance).bind finalValue

private theorem as_decode (s : String) :
    parse s = decode ({},{},0) s.toList := by
  unfold parse
  simp only [String.forIn_eq_forIn_toList]
  rfl

private theorem decode_cons (s : State) (c : Char) (xs : List Char) :
    decode s (c :: xs) =
      let next := s.1.step c
      if next.dead then .error s!"invalid JSON at character {s.2.2}"
      else decode (next, s.2.1.step s.1.phase next.phase c, s.2.2 + 1) xs := by
  unfold decode
  rw [List.forIn_cons]
  unfold advance Cursor.dead
  dsimp only
  cases hp : (s.1.step c).phase <;> rfl

private theorem succeeds (s : State) (xs : List Char) :
    (∃ j, decode s xs = .ok j) ↔ (xs.foldl Cursor.step s.1).finish.isSome = true := by
  induction xs generalizing s with
  | nil =>
    change (∃ j, finalValue s = .ok j) ↔ s.1.finish.isSome = true
    unfold finalValue
    cases h : s.1.finish <;> simp
    split <;> simp
  | cons c cs ih =>
    rw [decode_cons, List.foldl_cons]
    dsimp only
    split
    · next h =>
      have err := Cursor.error_absorbs cs _ ((Cursor.dead_iff _).mp h)
      simp [Cursor.finish, err]
    · exact ih _

theorem parse_iff (s : String) :
    (∃ j, parse s = .ok j) ↔ (classify s).isSome = true := by
  rw [as_decode, succeeds, classify, String.foldl_eq_foldl_toList]

private theorem step_live (s : State) (c : Char) (xs : List Char) (h : (s.1.step c).dead = false) :
    decode s (c :: xs) =
      decode (s.1.step c, s.2.1.step s.1.phase (s.1.step c).phase c, s.2.2 + 1) xs := by
  simp only [decode_cons, h, Bool.false_eq_true, ↓reduceIte]

private def inside (text : String) (i : Nat) : State :=
  (⟨.str false .normal,[],.string⟩, {text}, i)

private theorem control (text : String) (i : Nat) (xs : List Char) (n : Nat) (h : n < 32) :
    decode (inside text i)
        ((("\\u00".push (n / 16).digitChar).push (n % 16).digitChar).toList ++ xs) =
      decode (inside (text.push (Char.ofNat n)) (i + 6)) xs := by
  have eq : (("\\u00".push (n / 16).digitChar).push (n % 16).digitChar).toList ++ xs =
      '\\' :: 'u' :: '0' :: '0' :: (n / 16).digitChar :: (n % 16).digitChar :: xs := by
    simp only [String.toList_push]
    rfl
  rw [eq, step_live, step_live, step_live, step_live] <;> try rfl
  change decode (⟨.str false (.hex 1 0 false),[],.string⟩, {text}, i+4)
    ((n / 16).digitChar :: (n % 16).digitChar :: xs) = _
  have hi := Cursor.hex_digit (n/16) (by omega)
  have lo := Cursor.hex_digit (n%16) (by omega)
  have add : 16 * (n/16) + n%16 = n := by omega
  simp [decode_cons, Cursor.step, inString, hi, lo, Cursor.dead, Builder.step,
    Builder.char, Builder.push, inside, add, show n < 55296 by omega]

private theorem short (s : String) (i : Nat) (xs : List Char) (a : Char)
    (ok : inString false .slash a = .str false .normal) (ne : a ≠ 'u') :
    decode (inside s i) ('\\' :: a :: xs) =
      decode (inside (s.push (Builder.unescape a)) (i+2)) xs := by
  rw [step_live]
  · change decode (⟨.str false .slash,[],.string⟩,{text := s},i+1) (a :: xs) = _
    simp [decode_cons, Cursor.step, Cursor.dead, ok, Builder.step, Builder.char, ne,
      Builder.push, inside]
  · rfl

private theorem decode_char (s : String) (i : Nat) (xs : List Char) (c : Char) :
    ∃ j, decode (inside s i) ((escChar "" c).toList ++ xs) =
      decode (inside (s.push c) j) xs := by
  unfold escChar
  split
  · exact ⟨_, short s i xs '"' rfl (by decide)⟩
  · exact ⟨_, short s i xs '\\' rfl (by decide)⟩
  · exact ⟨_, short s i xs 'n' rfl (by decide)⟩
  · exact ⟨_, short s i xs 'r' rfl (by decide)⟩
  · exact ⟨_, short s i xs 't' rfl (by decide)⟩
  · exact ⟨_, short s i xs 'b' rfl (by decide)⟩
  · exact ⟨_, short s i xs 'f' rfl (by decide)⟩
  split
  · next e =>
    refine ⟨i+6, ?_⟩
    simpa using control s i xs c.toNat e
  · refine ⟨i+1, ?_⟩
    simp_all [decode_cons, Cursor.step, Cursor.dead, inString, Builder.step,
      Builder.char, Builder.push, inside]
    rw [ite_eq_right (by omega)]

private theorem decode_body (s : String) (i : Nat) (xs : List Char) (cs : List Char) :
    ∃ j, decode (inside s i) ((escape (String.ofList cs)).toList ++ xs) =
      decode (inside (s ++ String.ofList cs) j) xs := by
  induction cs generalizing s i with
  | nil => exact ⟨i,by simp⟩
  | cons c cs ih =>
    have first : escape (String.singleton c) = escChar "" c := by
      simp [escape, String.foldl_eq_foldl_toList]
    rw [String.ofList_cons, escape_append, first, String.toList_append, List.append_assoc]
    obtain ⟨j,h⟩ := decode_char s i ((escape (String.ofList cs)).toList ++ xs) c
    rw [h, ← String.append_assoc, String.append_singleton]
    exact ih _ _

theorem parse_quote (s : String) : parse (quote s) = .ok (.str s) := by
  rw [as_decode, quote, String.toList_append, String.toList_append, List.append_assoc]
  change decode ({},{},0) ('"' :: ((escape s).toList ++ ['"'])) = _
  rw [step_live]
  · change decode (inside "" 1) ((escape s).toList ++ ['"']) = _
    obtain ⟨j,h⟩ := decode_body "" 1 ['"'] s.toList
    simp only [String.ofList_toList, String.empty_append] at h
    rw [h, step_live]
    · change finalValue (⟨.after,[],.string⟩,{result := .str s},j+1) = _
      rfl
    · rfl
  · rfl

private theorem decode_object (xs : List Char) (s : State) (h : ObjectState s.1 s.2.1)
    {j : Json} (ok : decode s xs = .ok j) : ∃ ps, j = .obj ps := by
  induction xs generalizing s with
  | nil =>
    change finalValue s = .ok j at ok
    cases h with
    | nested h =>
      have ne : s.1.stack ≠ [] := by
        intro e
        rw [e,List.length_nil] at h
        cases h
      simp [finalValue, Cursor.finish, ne] at ok
    | @closed ps empty done result =>
      simp [finalValue, Cursor.finish, empty, done, result] at ok
      exact ⟨ps,ok.symm⟩
  | cons c xs ih =>
    rw [decode_cons] at ok
    dsimp only at ok
    split at ok
    · contradiction
    · next live =>
      rw [Cursor.dead_iff] at live
      exact ih _ (h.preserve c live) ok

/-- An object starting with an opening brace is decoded as an actual
object. The ATEM writer always emits this form. -/
theorem parse_object (text : String) (ok : classify ("{" ++ text) = some .object) :
    ∃ ps, parse ("{" ++ text) = .ok (.obj ps) := by
  obtain ⟨j,h⟩ := (parse_iff ("{" ++ text)).mpr (by rw [ok]; rfl)
  have eq := h
  rw [as_decode, String.toList_append] at eq
  change decode ({},{},0) ('{' :: text.toList) = .ok j at eq
  rw [step_live] at eq
  · have opened : ObjectState (Cursor.step {} '{')
        (Builder.step {} .want .firstKey '{') := .nested (.root #[] "")
    obtain ⟨ps,rfl⟩ := decode_object _ _ opened eq
    exact ⟨ps,h⟩
  · rfl

private theorem decode_object_ws (xs : List Char) (i : Nat)
    (first : (xs.dropWhile Kaze.jsonWhitespace).head? = some '{')
    {j : Json} (ok : decode ({},{},i) xs = .ok j) : ∃ ps, j = .obj ps := by
  induction xs generalizing i with
  | nil => contradiction
  | cons c cs ih =>
    by_cases w : Kaze.jsonWhitespace c = true
    · rw [List.dropWhile_cons_of_pos w] at first
      apply ih (i+1) first
      have eq : Cursor.step {} c = {} := by simp [Cursor.step, w]
      have same : Builder.step {} .want .want c = {} := by
        simp [Kaze.jsonWhitespace] at w
        rcases w with ((h | h) | h) | h <;> subst c <;> rfl
      rw [step_live, eq, same] at ok
      · exact ok
      · rw [eq]; rfl
    · rw [List.dropWhile_cons_of_neg w, List.head?_cons] at first
      cases Option.some.inj first
      rw [step_live] at ok
      · have opened : ObjectState (Cursor.step {} '{')
            (Builder.step {} .want .firstKey '{') := .nested (.root #[] "")
        exact decode_object _ _ opened ok
      · rfl

/-- Raw argument objects may have leading whitespace. The observer still
returns an object when the first non-whitespace character opens one. -/
theorem parse_object_ws (s : String) (ok : classify s = some .object)
    (first : (s.toList.dropWhile Kaze.jsonWhitespace).head? = some '{') :
    ∃ ps, parse s = .ok (.obj ps) := by
  obtain ⟨j,h⟩ := (parse_iff s).mpr (by rw [ok]; rfl)
  have eq := h
  rw [as_decode] at eq
  obtain ⟨ps,rfl⟩ := decode_object_ws _ _ first eq
  exact ⟨ps,h⟩

end Glimmer.Json

namespace Glimmer

theorem JsonText.quote_injective {s t : String} (h : JsonText.quote s = JsonText.quote t) : s = t := by
  have e := congrArg Json.parse h
  rw [Json.parse_quote, Json.parse_quote] at e
  injection e with e
  exact Json.str.inj e

theorem string_roundtrip (h : Hint) (only : Hint.onlyString h = true) (raw : String) :
    Json.parse (encodeValue h raw).json = .ok (.str raw) := by
  simp [encodeValue, encodeClassified, only, Json.parse_quote]

end Glimmer
