import Glimmer.Json

/-! Relate a recognized container to the actual JSON tree builder. The
depth of nested arrays and objects is unrestricted. -/
namespace Glimmer.Json.Internal
open JsonText

/-- Open builder frames whose outermost frame is an object. -/
inductive Nested : Nat → List Frame → Prop where
  | root (ps k) : Nested 1 [.object ps k]
  | inner {d fs} (head : Frame) : Nested d fs → Nested (d+1) (head :: fs)

inductive ObjectState (s : Cursor) (b : Builder) : Prop where
  | nested : Nested s.stack.length b.stack → ObjectState s b
  | closed {ps} : s.stack = [] → s.phase = .after → b.result = .obj ps → ObjectState s b

namespace Nested

theorem emit {d : Nat} {b : Builder} (h : Nested d b.stack) (v : Json) :
    Nested d (b.emit v).stack := by
  cases b with
  | mk fs _ _ _ _ =>
    change Nested d fs at h
    cases h with
    | root => exact .root ..
    | inner head h => cases head <;> exact .inner _ h

theorem key {d : Nat} {b : Builder} (h : Nested d b.stack) (k : Bool) :
    Nested d (b.endString k).stack := by
  cases k with
  | false => exact emit (b := { b with text := "" }) h _
  | true =>
    cases b with
    | mk fs _ _ _ _ =>
      change Nested d fs at h
      cases h with
      | root => exact .root ..
      | inner head h => cases head <;> exact .inner _ h

theorem str {d : Nat} {b : Builder} (h : Nested d b.stack)
    (k : Bool) (e : Escape) (c : Char) : Nested d (b.char k e c).stack := by
  unfold Builder.char
  repeat' split
  all_goals first | exact h | exact key h _ | (dsimp only; split <;> exact h)

theorem number {d : Nat} {b : Builder} (h : Nested d b.stack) :
    Nested d b.number.stack := emit (b := { b with text := "" }) h _

theorem close {b : Builder} {s : Cursor} {d : Nat} (h : Nested d b.stack)
    (depth : d = s.stack.length + 1) (done : s.phase = .after) : ObjectState s b.close := by
  cases b with
  | mk fs v text high kw =>
    change Nested d fs at h
    cases h with
    | root ps k =>
      have nil : s.stack = [] := List.length_eq_zero_iff.mp (by omega)
      exact .closed nil done (ps := ps) rfl
    | @inner n fs head ht =>
      have eq : n = s.stack.length := by omega
      rw [eq] at ht
      cases head <;> exact .nested (emit (b := ⟨fs,v,text,high,kw⟩) ht _)

end Nested

private inductive Move where
  | stay | enter | leave

private def closing (c : Char) : Move :=
  if c == ']' || c == '}' then .leave else .stay

private def symbol (c : Char) : Move :=
  if c == '[' || c == '{' then .enter else closing c

private def move (p : Phase) (c : Char) : Move :=
  match p with
  | .str .. | .keyword _ => .stay
  | .num _ => closing c
  | _ => symbol c

private def Fits (d : Nat) (t : Cursor) : Move → Prop
  | .stay => t.stack.length = d
  | .enter => t.stack.length = d + 1
  | .leave => d = t.stack.length + 1 ∧ t.phase = .after

private theorem digit_cases (c : Char) (h : c.isDigit) :
    c ≠ '[' ∧ c ≠ '{' ∧ c ≠ ']' ∧ c ≠ '}' := by
  constructor
  · rintro rfl; contradiction
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> contradiction

private theorem ws_cases (c : Char) (h : Kaze.jsonWhitespace c) :
    c = ' ' ∨ c = '\n' ∨ c = '\r' ∨ c = '\t' := by
  simp [Kaze.jsonWhitespace] at h
  grind

private theorem after (s : Cursor) (c : Char) (live : (s.afterValue c).phase ≠ .error) :
    Fits s.stack.length (s.afterValue c) (symbol c) ∧
    Fits s.stack.length (s.afterValue c) (closing c) := by
  unfold Cursor.afterValue at *
  split
  · next h =>
    rcases ws_cases c h with h|h|h|h <;> subst c <;> exact ⟨rfl,rfl⟩
  · split
    all_goals simp_all [symbol, closing, Fits, Cursor.fail]

private theorem opening (s : Cursor) (c : Char) (live : (s.openValue c).phase ≠ .error) :
    Fits s.stack.length (s.openValue c) (symbol c) := by
  unfold Cursor.openValue at *
  split
  all_goals first | rfl | skip
  split
  · next h =>
    obtain ⟨a,b,d,e⟩ := digit_cases c h
    simp [symbol, closing, Fits, Cursor.mark, a,b,d,e]
  · simp_all [Cursor.fail]

private theorem numeral (s : Cursor) (p : Numeral) (c : Char)
    (live : (s.inNumber p c).phase ≠ .error) :
    Fits s.stack.length (s.inNumber p c) (closing c) := by
  unfold Cursor.inNumber at *
  split
  · next h =>
    obtain ⟨_,_,x,y⟩ := digit_cases c h
    split <;> simp_all [Fits, closing, Cursor.fail]
  · repeat' split
    all_goals first | (refine (after s c ?_).2; simp_all) |
      (simp_all [Fits, closing, Cursor.mark, Cursor.fail] <;> grind)

private theorem step_fits (s : Cursor) (c : Char) (live : (s.step c).phase ≠ .error) :
    Fits s.stack.length (s.step c) (move s.phase c) := by
  cases hp : s.phase with
  | error => simp [Cursor.step, hp, Cursor.fail] at live
  | str k e => simp [Cursor.step, hp, move, Fits]
  | keyword xs =>
    cases xs <;> simp only [Cursor.step,hp,move,Fits] at *
    all_goals repeat' split
    all_goals first | rfl | simp_all [Cursor.fail]
  | num n =>
    simp only [Cursor.step,hp,move] at *
    exact numeral _ _ _ live
  | after =>
    simp only [Cursor.step,hp,move] at *
    exact (after _ _ live).1
  | _ =>
    simp only [Cursor.step,hp,move] at *
    split
    · next h => rcases ws_cases c h with h|h|h|h <;> subst c <;> rfl
    · repeat' split
      all_goals first | (apply opening; simp_all) | (refine (after s c ?_).1; simp_all) |
        simp_all [Cursor.fail, Fits, symbol, closing]

private theorem structural {d : Nat} {b : Builder} (h : Nested d b.stack)
    (c : Char) (t : Cursor) (fit : Fits d t (symbol c)) :
    ObjectState t (b.step .want t.phase c) := by
  simp only [Builder.step]
  split
  · have eq : t.stack.length = d+1 := fit
    apply ObjectState.nested
    rw [eq]
    exact .inner _ h
  · have eq : t.stack.length = d+1 := fit
    apply ObjectState.nested
    rw [eq]
    exact .inner _ h
  · exact h.close fit.1 fit.2
  · exact h.close fit.1 fit.2
  all_goals
    have eq : t.stack.length = d := by
      simp [symbol, closing, Fits] at fit
      grind
    apply ObjectState.nested
    rw [eq]
    first | exact h | (split <;> exact h)

private theorem build_fits {d : Nat} {b : Builder} (h : Nested d b.stack)
    (p : Phase) (c : Char) (t : Cursor) (fit : Fits d t (move p c)) :
    ObjectState t (b.step p t.phase c) := by
  cases p with
  | str key esc =>
    have eq : t.stack.length = d := fit
    apply ObjectState.nested
    rw [eq]
    exact h.str key esc c
  | keyword rest =>
    have eq : t.stack.length = d := fit
    apply ObjectState.nested
    rw [eq]
    cases rest with
    | nil => exact h
    | cons x xs => cases xs <;> first | exact h | exact h.emit _
  | num n =>
    by_cases close : (c == ']' || c == '}') = true
    · simp only [move,closing,close,↓reduceIte,Fits] at fit
      simp only [Builder.step, fit.2, close, ↓reduceIte]
      exact h.number.close fit.1 fit.2
    · simp only [move,closing,close,Fits] at fit
      apply ObjectState.nested
      rw [fit]
      simp only [Builder.step,close]
      split <;> first | exact h | exact h.number
  | _ => exact structural h c t fit

theorem ObjectState.preserve {s : Cursor} {b : Builder} (h : ObjectState s b) (c : Char)
    (live : (s.step c).phase ≠ .error) :
    ObjectState (s.step c) (b.step s.phase (s.step c).phase c) := by
  cases h with
  | nested h => exact build_fits h _ _ _ (step_fits _ _ live)
  | closed empty finish value =>
    by_cases space : Kaze.jsonWhitespace c = true
    · simp only [Cursor.step, finish, Cursor.afterValue, space, ↓reduceIte]
      rcases ws_cases _ space with e | e | e | e <;> subst c <;> exact .closed empty rfl value
    · simp [Cursor.step, finish, Cursor.afterValue, space, empty, Cursor.fail] at live

end Glimmer.Json.Internal
