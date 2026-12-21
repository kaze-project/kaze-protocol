import Glm53.Types
import Glimmer.Proof.JsonPrefix

/-! A strict JSON field can be emitted before its closing tag. The check
used on the hot path is equivalent to existence of an accepting suffix,
even in the middle of a container, a number, or a surrogate escape. -/
namespace Glm53.JsonPrefix
open Glimmer.JsonText

private theorem hex_bound (c : Char) (d : Nat) (h : hexValue? c = some d) : d < 16 := by
  unfold hexValue? at h
  split at h
  · next e =>
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
      UInt32.le_iff_toNat_le, Char.toNat_val] at e
    have lim : c.toNat ≤ 57 := e.2
    cases h; omega
  split at h
  · next e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le,
      Char.toNat_val] at e
    have lim : c.toNat ≤ 102 := e.2
    cases h; omega
  split at h
  · next e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le,
      Char.toNat_val] at e
    have lim : c.toNat ≤ 70 := e.2
    cases h; omega
  contradiction

private theorem hex_bad_last (a d : Nat) (low : Bool) (hd : d < 16)
    (bad : hexPossible 0 a low = false) :
    (if low then 0xdc00 ≤ 16*a+d ∧ 16*a+d < 0xe000
     else 16*a+d < 0xdc00 ∨ 0xe000 ≤ 16*a+d) → False := by
  cases low <;> simp [hexPossible] at * <;> omega

private theorem hex_bad_next (n a d : Nat) (low : Bool) (hd : d < 16)
    (bad : hexPossible (n+1) a low = false) : hexPossible n (16*a+d) low = false := by
  match n with
  | 0 | 1 | 2 | _+3 => cases low <;> simp [hexPossible] at * <;> omega

private theorem bad_hex (key : Bool) (n a : Nat) (low : Bool) (stack : List Container) (k : Kind)
    (c : Char) (bad : hexPossible n a low = false) :
    viable (Cursor.step ⟨.str key (.hex n a low),stack,k⟩ c) = false := by
  cases e : hexValue? c with
  | none => simp [Cursor.step, inString, e, viable]
  | some d =>
    have hd := hex_bound _ _ e
    cases n with
    | succ n =>
      simp [Cursor.step, inString, e, viable, hex_bad_next n a d low hd bad]
    | zero =>
      have z := hex_bad_last a d low hd bad
      cases low <;> simp [Cursor.step, inString, e] at *
      all_goals repeat' split
      all_goals first | rfl | omega

theorem rejected_step (s : Cursor) (h : viable s = false) (c : Char) :
    viable (s.step c) = false := by
  obtain ⟨phase,stack,k⟩ := s
  cases phase with
  | str key e =>
    cases e with
    | hex => exact bad_hex _ _ _ _ _ _ _ h
    | _ => contradiction
  | keyword xs => cases xs <;> first | rfl | contradiction
  | error => rfl
  | _ => contradiction

theorem rejected_run (s : Cursor) (h : viable s = false) (t : String) :
    viable (s.run t) = false := by
  rw [Cursor.run, String.foldl_eq_foldl_toList]
  induction t.toList generalizing s with
  | nil => exact h
  | cons c cs ih => exact ih _ (rejected_step _ h c)

theorem viable_of_finish (s : Cursor) (h : s.finish.isSome = true) : viable s = true := by
  obtain ⟨p,l,k⟩ := s
  cases p <;> first | rfl | simp [Cursor.finish] at h

theorem viable_of_run (s : Cursor) (t : String) (h : (s.run t).finish.isSome = true) :
    viable s = true := by
  cases e : viable s with
  | true => rfl
  | false => have v := viable_of_finish _ h; rw [rejected_run _ e] at v; contradiction


private def Extend (s : Cursor) : Prop :=
  ∃ xs : List Char, (xs.foldl Cursor.step s).finish.isSome = true

private theorem more (c : Char) {s : Cursor} (h : Extend (s.step c)) : Extend s := by
  obtain ⟨xs,e⟩ := h
  exact ⟨c :: xs, e⟩

private theorem done (stack : List Container) (k : Kind) : Extend ⟨.after,stack,k⟩ := by
  induction stack with
  | nil => exact ⟨[],rfl⟩
  | cons top stack ih =>
    cases top with
    | arr => exact more ']' ih
    | obj => exact more '}' ih

private theorem literal (c : Char) (cs : List Char) (stack : List Container) (k : Kind) :
    Extend ⟨.keyword (c::cs),stack,k⟩ := by
  induction cs generalizing c with
  | nil =>
    apply more c
    simpa [Cursor.step] using done stack k
  | cons x xs ih =>
    apply more c
    simpa [Cursor.step] using ih x

private theorem number (p : Numeral) (stack : List Container) (k : Kind) :
    Extend ⟨.num p,stack,k⟩ := by
  cases p <;> first
    | exact more ' ' (done stack k)
    | exact more '0' (more ' ' (done stack k))

private theorem want (stack : List Container) (k : Kind) : Extend ⟨.want,stack,k⟩ :=
  more '0' (number .zero _ _)

private theorem normal (key : Bool) (stack : List Container) (k : Kind) :
    Extend ⟨.str key .normal,stack,k⟩ := by
  cases key
  · exact more '"' (done stack k)
  · exact more '"' (more ':' (want stack k))

private theorem lowSlash (key : Bool) (stack : List Container) (k : Kind) :
    Extend ⟨.str key .lowSlash,stack,k⟩ :=
  more '\\' (more 'u' (more 'd' (more 'c' (more '0' (more '0' (normal key stack k))))))

private theorem hex_last (key low : Bool) (a : Nat) (stack : List Container) (k : Kind)
    (ok : hexPossible 0 a low = true) :
    Extend ⟨.str key (.hex 0 a low),stack,k⟩ := by
  apply more '0'
  have d : hexValue? '0' = some 0 := rfl
  have eq : inString key (.hex 0 a low) '0' = .str key .normal ∨
      inString key (.hex 0 a low) '0' = .str key .lowSlash := by
    cases low <;> simp [hexPossible, inString, d] at *
    all_goals repeat' split
    all_goals first | exact .inl rfl | exact .inr rfl | omega
  rcases eq with e|e
  · simpa [Cursor.step,e] using normal key stack k
  · simpa [Cursor.step,e] using lowSlash key stack k

private theorem hex_next (n a : Nat) (low : Bool) (ok : hexPossible (n+1) a low = true) :
    ∃ c d, hexValue? c = some d ∧ hexPossible n (16*a+d) low = true := by
  match n, low with
  | 1, true =>
    refine ⟨'c',12,rfl,?_⟩
    simp [hexPossible] at *; omega
  | 2, true =>
    refine ⟨'d',13,rfl,?_⟩
    simp [hexPossible] at *; omega
  | 0, b | _+3, b =>
    refine ⟨'0',0,rfl,?_⟩
    cases b <;> simp [hexPossible] at * <;> omega
  | 1, false =>
    refine ⟨'0',0,rfl,?_⟩
    simp [hexPossible]
    by_cases ht : a < 14 <;> omega
  | 2, false => exact ⟨'0',0,rfl,rfl⟩

private theorem hex (key low : Bool) (n a : Nat) (stack : List Container) (k : Kind)
    (ok : hexPossible n a low = true) : Extend ⟨.str key (.hex n a low),stack,k⟩ := by
  induction n generalizing a with
  | zero => exact hex_last _ _ _ _ _ ok
  | succ n ih =>
    obtain ⟨c,d,e,h⟩ := hex_next _ _ _ ok
    apply more c
    simpa [Cursor.step,inString,e] using ih _ h

private theorem extend (s : Cursor) (ok : viable s = true) : Extend s := by
  obtain ⟨p,stack,k⟩ := s
  cases p with
  | error => contradiction
  | after => exact done stack k
  | want => exact want stack k
  | firstElem => exact more '0' (number .zero _ _)
  | firstKey | key => exact more '"' (normal true stack k)
  | colon => exact more ':' (want stack k)
  | keyword cs =>
    cases cs with
    | nil => contradiction
    | cons c cs => exact literal c cs stack k
  | num n => exact number n stack k
  | str key e =>
    cases e with
    | normal => exact normal key stack k
    | slash => exact more 'n' (normal key stack k)
    | hex => exact hex _ _ _ _ _ _ ok
    | lowSlash => exact lowSlash key stack k
    | lowU => exact more 'u' (more 'd' (more 'c' (more '0' (more '0' (normal key stack k)))))

theorem viable_iff (s : Cursor) :
    viable s = true ↔ ∃ t : String, (s.run t).finish.isSome = true := by
  constructor
  · intro ok
    obtain ⟨xs,h⟩ := extend s ok
    exact ⟨String.ofList xs, by simpa [Cursor.run, String.foldl_eq_foldl_toList]⟩
  · rintro ⟨t,h⟩
    exact viable_of_run s t h

theorem prefix_iff (raw : String) :
    viable (Cursor.run {} raw) = true ↔ ∃ suffix k, classify (raw ++ suffix) = some k := by
  simp only [viable_iff, classify, ← Cursor.run_append, Option.isSome_iff_exists]
  rfl

end Glm53.JsonPrefix
