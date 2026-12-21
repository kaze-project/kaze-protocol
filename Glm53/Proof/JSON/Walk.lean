import Glm53.Proof.Object

/-! A fold view of the actual JSON decoder on accepted words.
Error messages and character positions are irrelevant on this domain. -/
namespace Glm53.JSON
open Glimmer.JsonText Glimmer.Json.Internal

abbrev Tape := Cursor × Builder

def step (a : Tape) (x : Char) : Tape :=
  let q := a.1.step x
  (q, a.2.step a.1.phase q.phase x)

def run (a : Tape) (s : String) : Tape := s.foldl step a

def result (a : Tape) : Json :=
  match a.1.phase with
  | .num _ => a.2.number.result
  | _ => a.2.result

def read (s : String) := result (run ({},{}) s)

@[simp] theorem fold_fst (a : Tape) (xs : List Char) :
    (xs.foldl step a).1 = xs.foldl Cursor.step a.1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (step a x)

@[simp] theorem run_fst (a : Tape) (s : String) : (run a s).1 = a.1.run s := by
  simp [run,Cursor.run,String.foldl_eq_foldl_toList]

theorem run_append (a : Tape) (s t : String) :
    run a (s ++ t) = run (run a s) t := by
  simp [run,String.foldl_eq_foldl_toList]

private def go (x : Char) (a : Cursor × Builder × Nat) :
    Except String (ForInStep (Cursor × Builder × Nat)) :=
  let q := a.1.step x
  match q.phase with
  | .error => .error s!"invalid JSON at character {a.2.2}"
  | _ => .ok (.yield (q, a.2.1.step a.1.phase q.phase x, a.2.2 + 1))

private def done (a : Cursor × Builder × Nat) : Except String Json :=
  if a.1.finish.isNone then .error "unfinished JSON"
  else match a.1.phase with
    | .num _ => .ok a.2.1.number.result
    | _ => .ok a.2.1.result

private theorem walk (a : Tape) (i : Nat) (xs : List Char)
    (ok : (xs.foldl Cursor.step a.1).finish.isSome = true) :
    (forIn xs (a.1,a.2,i) go).bind done = .ok (result (xs.foldl step a)) := by
  induction xs generalizing a i with
  | nil =>
    change done (a.1,a.2,i) = .ok (result a)
    simp only [List.foldl_nil] at ok
    have live : a.1.finish.isNone = false := by cases h : a.1.finish <;> simp_all
    unfold done result
    simp only [live, Bool.false_eq_true, ↓reduceIte]
    cases a.1.phase <;> rfl
  | cons x xs ih =>
    have live : (a.1.step x).phase ≠ .error := by
      intro h
      simp [Cursor.finish,Cursor.error_absorbs xs _ h] at ok
    have next : go x (a.1,a.2,i) =
        .ok (.yield ((step a x).1,(step a x).2,i+1)) := by
      simp only [go,step]
    rw [List.forIn_cons,next,List.foldl_cons]
    exact ih (step a x) (i+1) ok

theorem parse_eq {s : String} {k : Kind} (ok : classify s = some k) :
    Json.parse s = .ok (read s) := by
  have h : (s.toList.foldl Cursor.step {}).finish.isSome = true := by
    simp only [classify,String.foldl_eq_foldl_toList] at ok
    simp [ok]
  unfold Json.parse Glimmer.Json.parse read run
  rw [String.foldl_eq_foldl_toList]
  simp only [String.forIn_eq_forIn_toList]
  exact walk ({},{}) 0 s.toList h

theorem step_wrap (s : Cursor) (c : Char) (ok : (s.step c).phase ≠ .error) :
    s.wrap.step c = (s.step c).wrap := by
  simpa [Cursor.run,String.foldl_eq_foldl_toList] using
    Cursor.run_wrap s (String.singleton c) (by simpa [Cursor.run,String.foldl_eq_foldl_toList])

end Glm53.JSON
