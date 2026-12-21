import Glimmer.Proof.Quoted

/-! A rejected JSON prefix can be sent as a string at once. Neither later
bytes nor whitespace trimming at the end can make it a JSON value. -/
namespace Glimmer.JsonText
namespace Cursor

@[simp] theorem initial_live : dead {} = false := rfl

theorem dead_iff (s : Cursor) : s.dead = true ↔ s.phase = .error := by
  unfold dead
  cases s.phase <;> simp

theorem error_absorbs (cs : List Char) (s : Cursor) (h : s.phase = .error) :
    (cs.foldl step s).phase = .error := by
  induction cs generalizing s with
  | nil => exact h
  | cons c cs ih =>
    rw [List.foldl_cons]
    exact ih _ (by simp [step, h, fail])

theorem dead_run (s : Cursor) (h : s.dead = true) (t : String) : (s.run t).dead = true := by
  rw [dead_iff] at h ⊢
  rw [run, String.foldl_eq_foldl_toList]
  exact error_absorbs _ _ h

private theorem white (c : Char) (h : c.isWhitespace) :
    c = ' ' ∨ c = '\n' ∨ c = '\r' ∨ c = '\t' := by
  simp [Char.isWhitespace] at h
  grind

private def keywordOK : Phase → Prop
  | .keyword xs => xs.all (fun c => !c.isWhitespace) = true
  | _ => True

private theorem open_ok (s : Cursor) (c : Char) : keywordOK (s.openValue c).phase := by
  unfold openValue
  repeat' split
  all_goals first | trivial | rfl

private theorem after_ok (s : Cursor) (c : Char) : keywordOK (s.afterValue c).phase := by
  unfold afterValue
  repeat' split
  all_goals trivial

private theorem step_ok (s : Cursor) (c : Char) (h : keywordOK s.phase) :
    keywordOK (s.step c).phase := by
  cases hp : s.phase with
  | str k esc =>
    simp only [step, hp, inString]
    repeat' split
    all_goals trivial
  | num n =>
    simp only [step, hp, inNumber]
    repeat' split
    all_goals first | exact h | exact after_ok .. | trivial
  | keyword xs =>
    cases xs with
    | nil => simp [step, hp, fail, keywordOK]
    | cons a xs =>
      simp [hp, keywordOK] at h
      simp only [step, hp]
      split
      · split
        · trivial
        · simpa [keywordOK] using h.2
      · trivial
  | _ =>
    simp only [step, hp]
    repeat' split
    all_goals first | exact open_ok .. | exact after_ok .. | exact h | trivial

private theorem run_ok (s : String) : keywordOK (run {} s).phase := by
  rw [run, String.foldl_eq_foldl_toList]
  suffices ∀ (cs : List Char) (q : Cursor), keywordOK q.phase → keywordOK (cs.foldl step q).phase from
    this _ _ trivial
  intro cs q h
  induction cs generalizing q with
  | nil => exact h
  | cons c cs ih => exact ih _ (step_ok _ _ h)

private theorem finish_white (s : Cursor) (c : Char) (h : c.isWhitespace)
    (ok : keywordOK s.phase) : (s.step c).finish = s.finish := by
  have w : Kaze.jsonWhitespace c = true := by rcases white c h with h|h|h|h <;> subst c <;> rfl
  cases s with
  | mk p stack k =>
    cases p with
    | num n =>
      rcases white c h with h|h|h|h <;> subst c <;> cases n <;> cases stack <;> rfl
    | str q esc =>
      rcases white c h with h|h|h|h <;> subst c <;> cases esc <;> cases stack <;> rfl
    | keyword xs =>
      cases xs with
      | nil => simp [step, finish, fail]
      | cons a xs =>
        have ne : c ≠ a := by
          intro e
          subst a
          simp [keywordOK,h] at ok
        simp [step, finish, fail, ne]
    | _ => simp [step, finish, afterValue, fail, w]

private theorem finish_all_white (cs : List Char) (h : cs.all Char.isWhitespace)
    (s : Cursor) (ok : keywordOK s.phase) :
    (cs.foldl step s).finish = s.finish := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, ih h.2 _ (step_ok _ _ ok), finish_white _ _ h.1 ok]

private theorem start_white (cs : List Char) (h : cs.all Char.isWhitespace) :
    cs.foldl step {} = {} := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have w : step {} c = {} := by rcases white c h.1 with h|h|h|h <;> subst c <;> rfl
    rw [List.foldl_cons, w, ih h.2]

/-- Classifying online, including outer whitespace, gives exactly the
same result as trimming both ends and then classifying the whole value. -/
theorem classify_trim (s : String) : classify s = classify s.trimAscii.copy := by
  let xs := s.takeWhile Char.isWhitespace
  let t := s.dropWhile Char.isWhitespace
  let ys := t.takeEndWhile Char.isWhitespace
  have hx : xs.copy.toList.all Char.isWhitespace = true := by
    rw [← String.Slice.all_bool_eq]
    exact String.all_takeWhile
  have hy : ys.copy.toList.all Char.isWhitespace = true := by
    rw [← String.Slice.revAll_bool_eq]
    exact String.Slice.revAll_takeEndWhile
  have eq : xs.copy ++ (s.trimAscii.copy ++ ys.copy) = s := by
    rw [show s.trimAscii.copy ++ ys.copy = t.copy from String.Slice.dropEndWhile_append_takeEndWhile]
    exact String.takeWhile_append_dropWhile
  change (run {} s).finish = _
  conv => lhs; rw [← eq]
  rw [run_append, run_append, show run {} xs.copy = {} by
    rw [run, String.foldl_eq_foldl_toList]; exact start_white _ hx]
  rw [run, String.foldl_eq_foldl_toList]
  exact finish_all_white _ hy _ (run_ok _)

end Cursor

theorem dead_invalid (s : String) (h : (Cursor.run {} s).dead = true) :
    classify s.trimAscii.copy = none := by
  rw [← Cursor.classify_trim]
  change (Cursor.run {} s).finish = none
  rw [Cursor.dead_iff] at h
  simp [Cursor.finish, h]

end Glimmer.JsonText
