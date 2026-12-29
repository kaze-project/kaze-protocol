import Glm53.Spec.Glm47
import Glm53.Proof.Decoded

/-! Relate the GLM formatter's decimal image to the incremental JSON
recognizer. Numeric conversion here is for proofs only. -/
namespace Glm47
open Glm53 Glimmer.JsonText

private def whole (s : String) : JSON.Tape :=
  (⟨.num .whole, [], .integer⟩, { text := s })

private theorem append_digit (n d : Nat) (pos : 0 < n) (lt : d < 10) :
    (10 * n + d).repr = n.repr ++ String.singleton d.digitChar := by
  rw [Nat.repr_eq_ofList_toDigits, ← Nat.toDigits_append_toDigits (by decide) pos lt,
      Nat.toDigits_of_lt_base lt, String.ofList_append, Nat.repr_eq_ofList_toDigits,
      String.singleton_eq_ofList]

private theorem read_digits (n : Nat) (pos : 0 < n) (neg : Bool) :
    let s := (if neg then "-" else "") ++ n.repr
    JSON.run ({},{}) s = whole s := by
  induction n using Nat.base_induction 10 (by decide) with
  | single d hd =>
    rw [Nat.repr_of_lt hd]
    simp only [JSON.run, String.foldl_eq_foldl_toList, String.toList_append,
      String.toList_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have digits : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases digits with h|h|h|h|h|h|h|h|h <;> subst d <;> cases neg <;> rfl
  | digit n d hd hn ih =>
    dsimp only
    rw [append_digit n d hn hd, ← String.append_assoc, JSON.run_append, ih hn]
    have digit : d.digitChar.isDigit = true := by simp [hd]
    simp [JSON.run, String.foldl_eq_foldl_toList, JSON.step, whole,
      Cursor.step, Cursor.inNumber, Glimmer.Json.Internal.Builder.step,
      Glimmer.Json.Internal.Builder.push, digit]

theorem read_integer (n : Int) :
    classify (toString n) = some .integer ∧ JSON.read (toString n) = .num (toString n) := by
  change (Cursor.run {} (toString n)).finish = _ ∧ JSON.result (JSON.run ({},{}) (toString n)) = _
  rw [← JSON.run_fst ({},{})]
  cases n with
  | ofNat n =>
    cases n with
    | zero => simp only [JSON.run, String.foldl_eq_foldl_toList]; exact ⟨rfl,rfl⟩
    | succ n =>
      have h := read_digits (n+1) (by omega) false
      simp at h
      change (JSON.run ({},{}) (n+1).repr).1.finish = _ ∧
        JSON.result (JSON.run ({},{}) (n+1).repr) = _
      rw [h]
      exact ⟨rfl,rfl⟩
  | negSucc n =>
    have h := read_digits (n+1) (by omega) true
    simp at h
    simp only [Int.toString_eq_repr, Int.repr, h]
    exact ⟨rfl,rfl⟩

private theorem tight (s : String) (cs : ∀ c ∈ s.toList, c.isWhitespace = false) :
    s.trimAscii.copy = s := by
  rw [String.trimAscii, String.Slice.trimAscii, String.Slice.trimAsciiStart,
    String.Slice.trimAsciiEnd, String.Slice.dropWhile_eq_self,
    String.Slice.dropEndWhile_eq_self, String.copy_toSlice]
  · rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    cases h : s.toList.getLast? with
    | none => rfl
    | some c => exact cs c (List.mem_of_getLast? h)
  · rw [String.Slice.startsWith_bool_eq_head?, String.copy_toSlice]
    cases h : s.toList.head? with
    | none => rfl
    | some c => exact cs c (List.mem_of_head? h)

private theorem unpadded (n : Int) : (toString n).trimAscii.copy = toString n := by
  apply tight
  intro c h
  have digit (m : Nat) (h : c ∈ m.repr.toList) : c.isWhitespace = false := by
    rw [Nat.repr_eq_ofList_toDigits, String.toList_ofList] at h
    have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
    simp [Char.isWhitespace]
    repeat' constructor
    all_goals rintro rfl <;> contradiction
  cases n with
  | ofNat m => exact digit m h
  | negSucc m =>
    change c ∈ ("-" ++ (m+1).repr).toList at h
    rw [String.toList_append] at h
    change c ∈ '-' :: (m+1).repr.toList at h
    cases h with
    | head => rfl
    | tail _ h => exact digit _ h

private theorem boundaries (s : String) (h : s.trimAscii.copy = s) :
    s.toList.head?.any Char.isWhitespace = false ∧
    s.toList.getLast?.any Char.isWhitespace = false := by
  let t := s.toSlice.dropWhile Char.isWhitespace
  have a := String.Slice.startsWith_dropWhile (s := s.toSlice) (pat := Char.isWhitespace)
  have b := String.Slice.endsWith_dropEndWhile (s := t) (pat := Char.isWhitespace)
  rw [String.Slice.startsWith_bool_eq_head?] at a
  rw [String.Slice.endsWith_bool_eq_getLast?] at b
  change (t.dropEndWhile Char.isWhitespace).copy = s at h
  rw [h] at b
  have pre : (s.toSlice.takeWhile Char.isWhitespace).copy ++ t.copy = s := by
    exact String.takeWhile_append_dropWhile
  have post := String.Slice.dropEndWhile_append_takeEndWhile (s := t) (pat := Char.isWhitespace)
  rw [h] at post
  have l₁ := congrArg String.length pre
  have l₂ := congrArg String.length post
  simp only [String.length_append] at l₁ l₂
  have empty : (t.takeEndWhile Char.isWhitespace).copy = "" := String.length_eq_zero_iff.mp (by omega)
  rw [empty, String.append_empty] at post
  change t.copy.toList.head?.any Char.isWhitespace = false at a
  rw [← post] at a
  exact ⟨a,b⟩

private def unionHint : Glimmer.Hint := some [.string, .integer]

-- Every prefix that could still produce an integer, excluding leading whitespace.
private inductive Prefix : Cursor → List Char → Prop
  | start : Prefix {} []
  | minus : Prefix ⟨.num .minus, [], .integer⟩ ['-']
  | zero (neg : Bool) :
      Prefix ⟨.num .zero, [], .integer⟩ ((if neg then ['-'] else []) ++ ['0'])
  | whole (neg : Bool) (n : Nat) (pos : 0 < n) :
      Prefix ⟨.num .whole, [], .integer⟩ ((if neg then ['-'] else []) ++ n.repr.toList)
  | after (xs : List Char) (c : Char) (ws : c.isWhitespace = true) :
      Prefix ⟨.after, [], .integer⟩ (xs ++ [c])

private theorem digitValue (c : Char) (d : c.isDigit = true) :
    ∃ k : Nat, k < 10 ∧ c = k.digitChar := by
  rw [Char.isDigit_iff_toNat] at d
  simp at d
  have lt : c.toNat - 48 < 10 := by omega
  exact ⟨_, lt, Char.toNat_inj.mp (by rw [Nat.toNat_digitChar_of_lt_ten lt]; omega)⟩

private theorem whitespace (c : Char) : Kaze.jsonWhitespace c = c.isWhitespace := by
  simp [Kaze.jsonWhitespace, Char.isWhitespace]
  grind

private theorem prefix_step {q : Cursor} {xs : List Char} (ok : Prefix q xs) (c : Char)
    (lead : (xs ++ [c]).head?.any Char.isWhitespace = false)
    (live : (q.step c).forced unionHint = false) :
    Prefix (q.step c) (xs ++ [c]) := by
  cases ok with
  | start =>
    have ws : Kaze.jsonWhitespace c = false := by rw [whitespace]; exact lead
    simp only [Cursor.step, ws, Bool.false_eq_true, ↓reduceIte, Cursor.openValue] at live ⊢
    split at live <;> first | contradiction | exact .minus | exact .zero false | skip
    split at live
    · next d =>
      have ne : c ≠ '0' := by assumption
      obtain ⟨k, lt, eq⟩ := digitValue c d
      have pos : 0 < k := Nat.pos_of_ne_zero fun z => ne (eq.trans (by rw [z]; rfl))
      simpa [Nat.repr_of_lt lt, eq, lt, Cursor.mark] using Prefix.whole false k pos
    · contradiction
  | minus =>
    by_cases d : c.isDigit = true
    · simp only [Cursor.step, Cursor.inNumber, d, ↓reduceIte]
      by_cases z : c = '0'
      · subst c; exact .zero true
      rw [ite_eq_right z]
      obtain ⟨k, lt, eq⟩ := digitValue c d
      have pos : 0 < k := Nat.pos_of_ne_zero fun r => z (eq.trans (by rw [r]; rfl))
      simpa [Nat.repr_of_lt lt, eq, lt] using Prefix.whole true k pos
    · simp +decide [Cursor.step, Cursor.inNumber, d] at live
  | whole neg n pos =>
    by_cases d : c.isDigit = true
    · simp only [Cursor.step, Cursor.inNumber, d, ↓reduceIte]
      obtain ⟨k, lt, eq⟩ := digitValue c d
      simpa [append_digit n k pos lt, eq] using Prefix.whole neg (10*n+k) (by omega)
    · simp +decide [Cursor.step, Cursor.inNumber, d, Cursor.afterValue, -List.append_assoc] at live ⊢
      repeat' split at live
      all_goals first | contradiction | simp_all only [↓reduceIte]; exact .after _ c (by rw [← whitespace]; assumption)
  | zero neg =>
    simp +decide [Cursor.step, Cursor.inNumber, Cursor.afterValue, -List.append_assoc] at live ⊢
    repeat' split at live
    all_goals first | contradiction | simp_all only [↓reduceIte]; exact .after _ c (by rw [← whitespace]; assumption)
  | after xs c' ws =>
    simp [Cursor.step, Cursor.afterValue, -List.append_assoc] at live ⊢
    split at live
    · next h =>
      rw [ite_eq_left h]
      exact .after _ c (by rw [← whitespace]; assumption)
    · contradiction

private theorem scan (xs : List Char) (lead : xs.head?.any Char.isWhitespace = false)
    (live : (xs.foldl Cursor.step {}).forced unionHint = false) :
    Prefix (xs.foldl Cursor.step {}) xs := by
  rw [← List.reverse_reverse xs] at lead live ⊢
  generalize xs.reverse = ys at lead live ⊢
  induction ys with
  | nil => exact .start
  | cons c ys ih =>
    rw [List.reverse_cons] at lead live ⊢
    generalize ys.reverse = xs at lead live ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at live ⊢
    apply prefix_step _ _ lead live
    apply ih
    · cases xs <;> first | rfl | exact lead
    · cases h : (xs.foldl Cursor.step {}).forced unionHint with
      | false => rfl
      | true =>
        have more := Cursor.forced_run _ _ h (String.singleton c)
        simp [Cursor.run, String.foldl_eq_foldl_toList, live] at more

private theorem canonical (s : String) (ok : classify s = some .integer)
    (trim : s.trimAscii.copy = s) (nz : s ≠ "-0") : ∃ n : Int, s = toString n := by
  obtain ⟨lead, last⟩ := boundaries s trim
  have live : (Cursor.run {} s).forced unionHint = false := by
    cases h : (Cursor.run {} s).forced unionHint with
    | false => rfl
    | true =>
      have bad := Cursor.forced_text _ _ h
      rw [Glimmer.encodeValue, trim, ok] at bad
      have wrong : Glimmer.Kind.integer = .string := congrArg Glimmer.Encoded.kind bad
      contradiction
  rw [Cursor.run, String.foldl_eq_foldl_toList] at live
  rw [classify, String.foldl_eq_foldl_toList] at ok
  have h := scan _ lead live
  generalize eq : s.toList = xs at h last ok
  generalize xs.foldl Cursor.step {} = q at ok h
  cases h with
  | start | minus => contradiction
  | zero neg =>
    cases neg
    · exact ⟨0, String.toList_inj.mp eq⟩
    · exact False.elim (nz (String.toList_inj.mp eq))
  | whole neg m pos =>
    cases neg
    · exact ⟨Int.ofNat m, String.toList_inj.mp eq⟩
    · cases m with
      | zero => contradiction
      | succ m =>
        refine ⟨Int.negSucc m, String.toList_inj.mp ?_⟩
        rw [eq]
        change _ = ("-" ++ (m+1).repr).toList
        rw [String.toList_append]
        rfl
  | after cs c ws => simp [ws] at last

/-- For JSON integers the only noncanonical forms are outer padding and
negative zero. This decision never materializes a machine integer. -/
def ambiguous (wire : Option String) : Bool :=
  wire.any fun s => classify s == some .integer && Glimmer.wholeOrCopy s.trimAscii == s && s != "-0"

theorem ambiguity_correct (wire : Option String) :
    ambiguous wire = true ↔ Ambiguous stringOrInteger wire := by
  rw [ambiguous_iff]
  cases wire with
  | none => simp [ambiguous]
  | some s =>
    simp only [ambiguous, Option.any_some, Bool.and_eq_true, beq_iff_eq,
      Glimmer.wholeOrCopy_eq, bne_iff_ne, Option.some.injEq]
    constructor
    · exact fun h => canonical s h.1.1 h.1.2 h.2
    · rintro ⟨n, rfl⟩
      exact ⟨⟨(read_integer n).1, unpadded n⟩, no_negative_zero n⟩

end Glm47
