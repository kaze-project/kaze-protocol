import Glimmer.Proof.JsonPrefix
import Glimmer.Spec.Arguments

/-! Embedding a complete JSON value inside one object member. -/
namespace Glimmer.JsonText.Cursor

def wrap (s : Cursor) : Cursor :=
  { s with stack := s.stack ++ [.obj], root := .object }

theorem mark_wrap (s : Cursor) (k : Kind) (p : Phase) :
    s.wrap.mark k p = (s.mark k p).wrap := by
  cases s with
  | mk ph stack _ => cases stack <;> rfl

private theorem after_wrap (s : Cursor) (c : Char) (h : (s.afterValue c).phase ≠ .error) :
    s.wrap.afterValue c = (s.afterValue c).wrap := by
  by_cases hw : Kaze.jsonWhitespace c = true
  · simp [afterValue, hw, wrap]
  cases s with
  | mk ph stack root =>
    cases stack with
    | nil =>
      simp [afterValue, hw, fail] at h
    | cons d ds =>
      cases d <;> simp [afterValue, hw, wrap]
      all_goals split <;> first | rfl | (simp_all [afterValue, fail])

private theorem open_wrap (s : Cursor) (c : Char) (h : (s.openValue c).phase ≠ .error) :
    s.wrap.openValue c = (s.openValue c).wrap := by
  unfold openValue at *
  repeat' split
  all_goals first | rfl | exact mark_wrap .. | (rw [mark_wrap]; rfl) | (simp_all [fail])

private theorem num_wrap (s : Cursor) (p : Numeral) (c : Char)
    (h : (s.inNumber p c).phase ≠ .error) :
    s.wrap.inNumber p c = (s.inNumber p c).wrap := by
  unfold inNumber at *
  repeat' split
  all_goals first | rfl | exact mark_wrap .. | (simp_all [fail] <;> exact after_wrap _ _ h)

private theorem step_wrap (s : Cursor) (c : Char) (h : (s.step c).phase ≠ .error) :
    s.wrap.step c = (s.step c).wrap := by
  unfold step at *
  have e : s.wrap.phase = s.phase := rfl
  rw [e]
  repeat' split
  all_goals try rfl
  all_goals simp_all [fail]
  all_goals first | rfl | exact num_wrap _ _ _ h | exact open_wrap _ _ h |
    exact after_wrap _ _ h | contradiction

theorem run_wrap (s : Cursor) (x : String) (h : (s.run x).phase ≠ .error) :
    s.wrap.run x = (s.run x).wrap := by
  simp only [run, String.foldl_eq_foldl_toList] at *
  generalize x.toList = cs at *
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    have hv : (s.step c).phase ≠ .error := fun he => h (error_absorbs cs _ he)
    rw [List.foldl_cons, List.foldl_cons, step_wrap s c hv, ih _ h]


def keyAt (first : Bool) : Cursor :=
  ⟨if first then .firstKey else .key, [.obj], .object⟩

def objectDone : Cursor := ⟨.after, [], .object⟩

private theorem read_key (first : Bool) (key : String) :
    (keyAt first).run (quote key ++ ": ") = wrap {} := by
  have init : (keyAt first).run "\"" = stringPhase true [.obj] .object := by
    rw [run, String.foldl_eq_foldl_toList]
    cases first <;> rfl
  rw [quote, run_append, run_append, run_append, init, escaped]
  simp only [run, String.foldl_eq_foldl_toList]
  rfl

private theorem finished_valid (s : Cursor) (ty : Kind) (h : s.finish = some ty) :
    s.phase ≠ .error ∧ s.wrap.run ", " = keyAt false ∧ s.wrap.run "}" = objectDone := by
  cases s with
  | mk phase stack root =>
    cases stack with
    | cons => simp [finish] at h
    | nil =>
      cases phase with
      | after =>
        simp only [run, String.foldl_eq_foldl_toList]
        exact ⟨by simp, rfl, rfl⟩
      | num pos =>
        cases pos <;> simp [finish, Numeral.accept] at h
        all_goals
          simp only [run, String.foldl_eq_foldl_toList]
          exact ⟨by simp, rfl, rfl⟩
      | _ => simp [finish] at h

def Member (x : String) : Prop :=
  ∃ (key value : String) (ty : Kind), x = quote key ++ ": " ++ value ∧ classify value = some ty

private theorem after_member (first : Bool) {x : String} (h : Member x) :
    ((keyAt first).run x).run ", " = keyAt false ∧
    ((keyAt first).run x).run "}" = objectDone := by
  obtain ⟨key, value, ty, rfl, hv⟩ := h
  have e := finished_valid (({} : Cursor).run value) ty hv
  rw [run_append, read_key, run_wrap _ _ e.1]
  exact e.2

private theorem object_nonempty (first : Bool) (x : String) (xs : List String)
    (h : ∀ v, v ∈ x :: xs → Member v) :
    (keyAt first).run (String.intercalate ", " (x :: xs) ++ "}") = objectDone := by
  induction xs generalizing first x with
  | nil =>
    rw [String.intercalate_singleton, run_append]
    exact (after_member first (h x (by simp))).2
  | cons y ys ih =>
    have hx := after_member first (h x (by simp))
    rw [String.intercalate_cons_cons, String.append_assoc, run_append,
      run_append, run_append, hx.1, ← run_append]
    exact ih false y (fun _ hv => h _ (.tail x hv))

theorem classify_object (xs : List String) (h : ∀ v, v ∈ xs → Member v) :
    classify ("{" ++ String.intercalate ", " xs ++ "}") = some .object := by
  change (run {} _).finish = _
  have start : run {} "{" = keyAt true := by rw [run, String.foldl_eq_foldl_toList]; rfl
  rw [String.append_assoc, run_append, start]
  cases xs with
  | nil =>
    rw [String.intercalate_nil, String.empty_append, run, String.foldl_eq_foldl_toList]
    rfl
  | cons x xs =>
    rw [object_nonempty _ _ _ h]
    rfl

end Glimmer.JsonText.Cursor

namespace Glimmer.Spec

private theorem members_valid (root : Json) (ks : List String) (ps : List Parameter) :
    ∀ v, v ∈ members root ks ps → JsonText.Cursor.Member v := by
  induction ps generalizing ks with
  | nil => simp [members]
  | cons p ps ih =>
    rw [members]
    split
    · exact ih _
    · intro v hv
      rcases List.mem_cons.mp hv with eq | tail
      · subst v
        let val := encodeValue (Schema.property root p.key).hint (String.join p.pieces)
        exact ⟨p.key, val.json, val.kind, rfl, encode_valid ..⟩
      · exact ih _ v tail

/-- Every object spelling prescribed by the parameter semantics is one complete
JSON object under the total JSON grammar, even if raw parameter values are
malformed or contain control characters. -/
theorem object_valid (root : Json) (ps : List Parameter) :
    JsonText.classify (objectText root ps) = some .object :=
  JsonText.Cursor.classify_object _ (members_valid root [] ps)

end Glimmer.Spec
