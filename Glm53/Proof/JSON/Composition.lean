import Glm53.Proof.JSON.Transition
import Glm53.Proof.JSON.Key
import Glm53.Proof.JSON.Scratch

namespace Glm53.JSON
open Glimmer.JsonText Glimmer.Json.Internal

/-- Both valid separators finish the child value, including a number
whose last digit directly precedes a comma or the closing brace. -/
private theorem delimiters (ps : Pairs) (k : String) (a : Tape) {kind : Kind}
    (ok : Good a.1.stack.length a.1.phase a.2) (accept : a.1.finish = some kind) :
    run (envelop ps k a) ", " = before false (ps.push (k,result a)) a.2.high a.2.keyword ∧
    result (run (envelop ps k a) "}") = .obj (ps.push (k,result a)) := by
  obtain ⟨⟨p,stack,t⟩,⟨fs,v,s,hi,kw⟩⟩ := a
  cases stack with
  | cons => simp [Cursor.finish] at accept
  | nil =>
    have depth : fs.length = 0 := ok.depth
    obtain rfl := List.length_eq_zero_iff.mp depth
    simp only [run,String.foldl_eq_foldl_toList]
    cases p with
    | after =>
      have empty : s = "" := ok.text trivial
      subst s
      exact ⟨rfl,rfl⟩
    | num u =>
      cases u <;> simp [Cursor.finish,Numeral.accept] at accept
      all_goals exact ⟨rfl,rfl⟩
    | _ => simp [Cursor.finish] at accept

theorem read_value (ps : Pairs) (k : String) (hi : Nat) (kw : Json) (s : String)
    {kind : Kind} (accept : classify s = some kind) :
    let child := run (valueAt ps k hi kw) s
    (∃ h v, run child ", " = before false (ps.push (k,read s)) h v) ∧
    result (run child "}") = .obj (ps.push (k,read s)) := by
  let a : Tape := ({},{high := hi,keyword := kw})
  have start : valueAt ps k hi kw = envelop ps k a := rfl
  have good : Good a.1.stack.length a.1.phase a.2 := ⟨rfl,fun h => False.elim h,fun _ => rfl⟩
  have valid : (s.toList.foldl Cursor.step a.1).finish = some kind := by
    simpa [classify,String.foldl_eq_foldl_toList,a] using accept
  have live : (s.toList.foldl Cursor.step a.1).phase ≠ .error := by
    intro e
    simp [Cursor.finish,e] at valid
  have h := envelop_fold ps k a s.toList good live
  have done := delimiters ps k (s.toList.foldl step a) h.1 (kind := kind)
    (by rw [fold_fst,valid])
  have value : result (s.toList.foldl step a) = read s := by
    simpa [a,run,String.foldl_eq_foldl_toList] using result_registers s hi kw
  rw [value] at done
  have eq : run (valueAt ps k hi kw) s = envelop ps k (s.toList.foldl step a) := by
    rw [start,run,String.foldl_eq_foldl_toList,h.2]
  simp only [eq]
  exact ⟨⟨_,_,done.1⟩,done.2⟩

abbrev Member := String × String

def writePair (p : Member) := quote p.1 ++ ": " ++ p.2
def readPair (p : Member) := (p.1,read p.2)
def valid (p : Member) := (classify p.2).isSome = true

private theorem read_pair (first : Bool) (ps : Pairs) (hi : Nat) (kw : Json) (x : Member)
    (ok : valid x) :
    let child := run (before first ps hi kw) (writePair x)
    (∃ h v, run child ", " = before false (ps.push (readPair x)) h v) ∧
    result (run child "}") = .obj (ps.push (readPair x)) := by
  obtain ⟨_,accept⟩ := Option.isSome_iff_exists.mp ok
  have eq : run (before first ps hi kw) (writePair x) = run (valueAt ps x.1 hi kw) x.2 := by
    rw [writePair,run_append,read_key]
  simp only [eq]
  exact read_value ps x.1 hi kw x.2 accept

private theorem nonempty (first : Bool) (ps : Pairs) (hi : Nat) (kw : Json)
    (x : Member) (xs : List Member) (ok : ∀ z ∈ x :: xs, valid z) :
    result (run (before first ps hi kw)
      (String.intercalate ", " ((x :: xs).map writePair) ++ "}")) =
      .obj (ps ++ ((x :: xs).map readPair).toArray) := by
  induction xs generalizing first ps hi kw x with
  | nil =>
    have last := (read_pair first ps hi kw x (ok x (by simp))).2
    simp only [List.map_cons,List.map_nil,String.intercalate_singleton,run_append,last]
    simp
  | cons y ys ih =>
    obtain ⟨h,v,e⟩ := (read_pair first ps hi kw x (ok x (by simp))).1
    rw [List.map_cons,List.map_cons,String.intercalate_cons_cons,String.append_assoc,
      run_append,run_append,run_append,e,← run_append]
    have tail := ih false (ps.push (readPair x)) h v y (fun z hz => ok z (.tail x hz))
    simp only [List.map_cons] at tail
    rw [tail]
    simp

/-- Compositional decoding of arbitrarily nested argument objects. -/
theorem assemble (xs : List Member) (ok : ∀ z ∈ xs, valid z) :
    read ("{" ++ String.intercalate ", " (xs.map writePair) ++ "}") =
      .obj ((xs.map readPair).toArray) := by
  have start : run ({},{}) "{" = before true #[] 0 .null := by
    rw [run,String.foldl_eq_foldl_toList]
    rfl
  rw [read,String.append_assoc,run_append,start]
  cases xs with
  | nil =>
    simp only [List.map_nil,String.intercalate_nil,String.empty_append,run,String.foldl_eq_foldl_toList]
    rfl
  | cons x xs =>
    rw [nonempty _ _ _ _ _ _ ok]
    simp

end Glm53.JSON
