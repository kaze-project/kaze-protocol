import Glimmer.Proof.JsonPrefix

/-! Early commitment for mixed string schemas. Once the outer kind cannot
be a different admitted type, no continuation can change the decision. -/
namespace Glimmer.JsonText.Cursor

@[simp] theorem initial_wait (h : Hint) : forced {} h = false := by
  simp [forced, fixedFor]

private theorem fail_forced (h : Hint) : fail.forced h = true := rfl

private theorem after_forced (s : Cursor) (h : Hint)
    (raw : Hint.keepsRaw h s.root = true) (c : Char) : (s.afterValue c).forced h = true := by
  unfold afterValue
  repeat' split
  all_goals first | exact fail_forced _ | simp [forced, raw, fixedFor]
  all_goals grind

private theorem open_forced (s : Cursor) (h : Hint) (raw : Hint.keepsRaw h s.root = true)
    (deep : s.stack.isEmpty = false) (c : Char) : (s.openValue c).forced h = true := by
  unfold openValue
  repeat' split
  all_goals first | exact fail_forced _ | simp [forced, raw, fixedFor, deep, mark]

private theorem num_deep (s : Cursor) (h : Hint) (raw : Hint.keepsRaw h s.root = true)
    (deep : s.stack.isEmpty = false) (n : Numeral) (c : Char) :
    (s.inNumber n c).forced h = true := by
  unfold inNumber
  repeat' split
  all_goals first | exact fail_forced _ | exact after_forced _ _ raw _ |
    simp [forced, raw, fixedFor, deep, mark]

private theorem step_deep (s : Cursor) (h : Hint) (raw : Hint.keepsRaw h s.root = true)
    (deep : s.stack.isEmpty = false) (c : Char) : (s.step c).forced h = true := by
  unfold step
  repeat' split
  all_goals first | exact fail_forced _ | exact after_forced _ _ raw _ |
    exact open_forced _ _ raw deep _ | exact num_deep _ _ raw deep _ _ |
    simp [forced, raw, fixedFor, deep]

private theorem num_top (k : Kind) (h : Hint) (raw : Hint.keepsRaw h k = true)
    (noNumber : Hint.admits h .number = false) (n : Numeral) (c : Char) :
    (inNumber ⟨.num n,[],k⟩ n c).forced h = true := by
  have num : Hint.keepsRaw h .number = true := by
    have str := (Bool.and_eq_true _ _).mp raw |>.1
    simp [Hint.keepsRaw, str, noNumber]
  unfold inNumber
  repeat' split
  all_goals first | exact fail_forced _ | exact after_forced _ _ raw _ |
    simp [forced, raw, fixedFor, noNumber, mark, num]

private theorem string_top (k : Kind) (h : Hint) (raw : Hint.keepsRaw h k = true)
    (e : Escape) (c : Char) : (step ⟨.str false e,[],k⟩ c).forced h = true := by
  simp only [step, inString]
  repeat' split
  all_goals first | contradiction | simp [forced, fixedFor, raw, dead]

private theorem step_forced (s : Cursor) (h : Hint) (e : s.forced h = true) (c : Char) :
    (s.step c).forced h = true := by
  rw [forced, Bool.or_eq_true] at e
  rcases e with d|e
  · rw [dead_iff] at d
    simp only [step, d, fail_forced]
  rw [Bool.and_eq_true] at e
  cases s with
  | mk p stack k =>
    cases stack with
    | cons => exact step_deep _ _ e.1 rfl c
    | nil =>
      have fixed := e.2
      cases p with
      | after => exact after_forced _ _ e.1 _
      | keyword xs =>
        have raw : Hint.keepsRaw h k = true := e.1
        cases xs <;> simp only [step]
        all_goals repeat' split
        all_goals first | exact fail_forced _ | simp [forced, raw, fixedFor]
      | num n =>
        exact num_top _ _ e.1 (Bool.not_eq_true' _ |>.mp fixed) n c
      | str key esc => cases key <;> first | exact string_top _ _ e.1 _ _ | contradiction
      | _ => contradiction

theorem forced_run (s : Cursor) (h : Hint) (e : s.forced h = true) (text : String) :
    (s.run text).forced h = true := by
  rw [run, String.foldl_eq_foldl_toList]
  induction text.toList generalizing s with
  | nil => exact e
  | cons c tail ih => exact ih _ (step_forced s h e c)

private theorem finished_raw (s : Cursor) (h : Hint) (e : s.forced h = true)
    (k : Kind) (ok : s.finish = some k) : Hint.keepsRaw h k = true := by
  rw [forced, Bool.or_eq_true] at e
  rcases e with d|e
  · rw [dead_iff] at d
    simp [finish, d] at ok
  have eq : s.root = k := by
    unfold finish at ok
    repeat' split at ok
    all_goals first | contradiction | exact Option.some.inj ok
  rw [← eq]
  exact ((Bool.and_eq_true _ _).mp e).1

theorem forced_text (h : Hint) (raw : String) (e : (run {} raw).forced h = true) :
    encodeValue h raw = ⟨.string, quote raw⟩ := by
  unfold encodeValue encodeClassified
  rw [← classify_trim]
  dsimp only
  split
  · rfl
  · cases eq : classify raw with
    | none => rfl
    | some k => simp [finished_raw _ _ e _ eq]

end Glimmer.JsonText.Cursor
