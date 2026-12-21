import Glm53.Proof.JSON.Walk

/-! A previous member may leave a high surrogate or a keyword in the
builder's scratch registers. Neither affects the decoding of the next
value. Only live registers are observed by a valid transition. -/
namespace Glm53.JSON
open Glimmer.JsonText Glimmer.Json.Internal

def needsHigh : Phase → Bool
  | .str _ .lowSlash | .str _ .lowU | .str _ (.hex _ _ true) => true
  | _ => false

def needsKeyword : Phase → Bool
  | .keyword _ => true
  | _ => false

def registers (b : Builder) (hi : Nat) (kw : Json) : Builder :=
  {b with high := hi, keyword := kw}

def clear (p : Phase) (b : Builder) :=
  registers b (if needsHigh p then b.high else 0)
    (if needsKeyword p then b.keyword else .null)

@[simp] theorem registers_registers (b : Builder) (h k w v) :
    registers (registers b h k) w v = registers b w v := rfl

@[simp] theorem registers_emit (b : Builder) (h k v) :
    (registers b h k).emit v = registers (b.emit v) h k := by
  cases b with
  | mk fs => cases fs with
    | nil => rfl
    | cons f => cases f <;> rfl

@[simp] theorem registers_number (b : Builder) (h k) :
    (registers b h k).number = registers b.number h k := by
  exact registers_emit {b with text := ""} _ _ _

@[simp] theorem registers_end (b : Builder) (h k key) :
    (registers b h k).endString key = registers (b.endString key) h k := by
  cases b with
  | mk fs => cases fs with
    | nil => cases key <;> rfl
    | cons f => cases f <;> cases key <;> rfl

@[simp] theorem registers_close (b : Builder) (h k) :
    (registers b h k).close = registers b.close h k := by
  cases b with
  | mk fs => cases fs with
    | nil => rfl
    | cons f tail =>
      cases tail with
      | nil => cases f <;> rfl
      | cons g => cases f <;> cases g <;> rfl

@[simp] theorem clear_inactive (q : Phase) (b : Builder) (hi kw)
    (h : needsHigh q = false) (k : needsKeyword q = false) :
    clear q (registers b hi kw) = clear q b := by simp [clear,h,k]

private theorem after_flags (s : Cursor) (x : Char) :
    needsHigh (s.afterValue x).phase = false ∧ needsKeyword (s.afterValue x).phase = false := by
  unfold Cursor.afterValue
  repeat' split
  all_goals exact ⟨rfl,rfl⟩

private theorem number_flags (s : Cursor) (n : Numeral) (x : Char) (phase : s.phase = .num n) :
    needsHigh (s.inNumber n x).phase = false ∧ needsKeyword (s.inNumber n x).phase = false := by
  unfold Cursor.inNumber
  repeat' split
  all_goals first | exact ⟨rfl,rfl⟩ | exact after_flags .. | skip
  all_goals rw [phase]; exact ⟨rfl,rfl⟩

private theorem char_flags (key : Bool) (e : Escape) (x : Char) :
    needsKeyword (inString key e x) = false := by
  simp only [inString]
  repeat' (first | split | dsimp only)
  all_goals rfl

private theorem char_clear (b : Builder) (key : Bool) (e : Escape) (x : Char) :
    clear (inString key e x) ((clear (.str key e) b).char key e x) =
      clear (inString key e x) (b.char key e x) := by
  have noKey := char_flags key e x
  cases e with
  | normal =>
    have noHigh : needsHigh (inString key .normal x) = false := by
      simp only [inString]; repeat' split
      all_goals rfl
    simp only [Builder.char,clear,noKey,noHigh]
    split
    · rw [registers_end]; rfl
    · split <;> rfl
  | slash =>
    have noHigh : needsHigh (inString key .slash x) = false := by
      simp only [inString]; split <;> rfl
    simp only [Builder.char,clear,noKey,noHigh]
    split <;> rfl
  | lowSlash | lowU =>
    simp only [Builder.char,clear,noKey]
    rfl
  | hex n a low =>
    cases n with
    | succ n =>
      cases low
      · have noHigh : needsHigh (inString key (.hex (n+1) a false) x) = false := by
          cases d : hexValue? x <;> simp [inString,d,needsHigh]
        simp only [Builder.char,clear,noKey,noHigh]
        rfl
      · simp only [Builder.char,clear,noKey]
        rfl
    | zero =>
      cases low with
      | true =>
        simp only [Builder.char,clear,noKey]
        rfl
      | false =>
        cases d : hexValue? x with
        | none =>
          simp [Builder.char,clear,inString,d,needsHigh,needsKeyword]
          split <;> rfl
        | some n =>
          by_cases h : 16 * a + n < 55296 ∨ 57344 ≤ 16 * a + n <;>
            by_cases l : 16 * a + n < 56320 <;>
            simp [Builder.char,clear,inString,d,needsHigh,needsKeyword,h,l] <;> rfl


private def Flags (q : Phase) (x : Char) : Prop :=
  needsHigh q = false ∧ (needsKeyword q = true → x = 'n' ∨ x = 't' ∨ x = 'f')

private theorem Flags.start (s : Cursor) (x : Char) : Flags (s.openValue x).phase x := by
  unfold Cursor.openValue
  repeat' split
  all_goals simp [Flags,Cursor.mark,Cursor.fail,needsHigh,needsKeyword]

private theorem Flags.after (s : Cursor) (x : Char) : Flags (s.afterValue x).phase x := by
  have h := after_flags s x
  exact ⟨h.1,by simp [h.2]⟩

private theorem ordinary (b : Builder) (q : Phase) (x : Char) (ok : Flags q x) :
    clear q ((registers b 0 .null).step .want q x) =
      clear q (b.step .want q x) := by
  cases e : needsKeyword q with
  | true =>
    rcases ok.2 e with rfl|rfl|rfl <;> simp only [clear,ok.1] <;> rfl
  | false =>
    simp only [clear,ok.1,e,Bool.false_eq_true,↓reduceIte,Builder.step]
    repeat' split
    all_goals first | rfl | rw [registers_close]; rfl

private theorem numeric (b : Builder) (q : Phase) (x : Char) (n : Numeral)
    (ok : needsHigh q = false ∧ needsKeyword q = false) :
    clear q ((clear (.num n) b).step (.num n) q x) =
      clear q (b.step (.num n) q x) := by
  simp only [clear,ok.1,ok.2,Builder.step,show needsHigh (.num n) = false from rfl,
    show needsKeyword (.num n) = false from rfl,Bool.false_eq_true,↓reduceIte]
  repeat' split
  all_goals first | rfl | simp only [registers_number,registers_close,registers_registers]

theorem clear_step (s : Cursor) (b : Builder) (x : Char) :
    let q := (s.step x).phase
    clear q ((clear s.phase b).step s.phase q x) = clear q (b.step s.phase q x) := by
  obtain ⟨p,stack,k⟩ := s
  dsimp only
  cases p with
  | str key e => exact char_clear b key e x
  | num n => exact numeric b _ x n (number_flags _ n x rfl)
  | keyword xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [Cursor.step]
        split
        all_goals
          change clear _ ((registers b 0 b.keyword).emit b.keyword) = _
          rw [registers_emit]; rfl
      | cons =>
        simp only [Cursor.step]
        split <;> rfl
  | error => exact ordinary b _ x ⟨rfl,by simp [Cursor.step,Cursor.fail,needsKeyword]⟩
  | after => exact ordinary b _ x (Flags.after _ _)
  | want | firstElem | firstKey | key | colon =>
    apply ordinary
    simp only [Cursor.step]
    repeat' split
    all_goals first | exact Flags.after .. | exact Flags.start .. |
      exact ⟨rfl,fun h => by contradiction⟩

private theorem congr_fold (s : Cursor) (b d : Builder) (xs : List Char)
    (same : clear s.phase b = clear s.phase d) :
    clear (xs.foldl Cursor.step s).phase (xs.foldl step (s,b)).2 =
      clear (xs.foldl Cursor.step s).phase (xs.foldl step (s,d)).2 := by
  induction xs generalizing s b d with
  | nil => exact same
  | cons x xs ih =>
    apply ih (s.step x)
    simp only [← clear_step s b x,← clear_step s d x,same]

private theorem result_clear (s : Cursor) (b : Builder) :
    result (s,clear s.phase b) = result (s,b) := by
  unfold result
  simp only [clear]
  split
  · rw [registers_number]; rfl
  all_goals rfl

theorem result_registers (s : String) (h : Nat) (kw : Json) :
    result (run ({},{high := h, keyword := kw}) s) = read s := by
  let b : Builder := {high := h, keyword := kw}
  have same := congr_fold {} b {} s.toList rfl
  simp only [read,run,String.foldl_eq_foldl_toList]
  generalize ha : s.toList.foldl step (({} : Cursor),b) = a at same
  generalize hd : s.toList.foldl step (({} : Cursor),({} : Builder)) = d at same ⊢
  have fstA := fold_fst (({} : Cursor),b) s.toList
  have fstD := fold_fst (({} : Cursor),({} : Builder)) s.toList
  rw [ha] at fstA
  rw [hd] at fstD
  obtain ⟨sa,ba⟩ := a
  obtain ⟨sd,bd⟩ := d
  dsimp only at *
  rw [← result_clear sa, ← result_clear sd, fstA, fstD, same]

end Glm53.JSON
