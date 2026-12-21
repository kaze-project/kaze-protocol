import Kimi.Proof.Emit
import Glimmer.Proof.Object
import Glimmer.Proof.Decode

namespace Kimi.Spec
open Glimmer (Kind Json)
open Glimmer.JsonText (quote classify)

/-- Explicitly typed fields: strings are raw text, each other type must
recognize exactly one corresponding whole JSON value. -/
def Field.Valid (f : Field) : Prop := f.ty.accepts f.actual = true

def Args.Valid : Args → Prop
  | .fields fs => (fs.map Field.key).Nodup ∧ ∀ f ∈ fs, f.Valid
  | .raw s => classify s = some .object

private theorem entered (a : Check) (k : String) :
    (a.enter k).problem = none ↔ a.problem = none ∧ k ∉ a.keys := by
  cases h : a.problem <;> by_cases e : k ∈ a.keys <;> simp [Check.enter, Problem.key, h, e]

private theorem added (a : Check) (f : Field) :
    (a.add f).problem = none ↔ a.problem = none ∧ f.key ∉ a.keys ∧ f.Valid := by
  by_cases e : f.ty.accepts f.actual = true
  · simp [Check.add, Problem.value, Field.Valid, e, Source.ty, entered]
  · cases h : (a.enter f.key).problem <;>
      simp [Check.add, Problem.value, Field.Valid, e, Source.ty, h]

private theorem nodup_snoc (ks : List String) (k : String) :
    (ks ++ [k]).Nodup ↔ ks.Nodup ∧ k ∉ ks := by
  simp [List.nodup_append]
  grind

theorem checked_iff (fs : List Field) : (check fs).problem = none ↔ (Args.fields fs).Valid := by
  suffices ∀ xs : List Field,
      (check xs.reverse).problem = none ↔ (Args.fields xs.reverse).Valid by
    simpa using this fs.reverse
  intro xs
  induction xs with
  | nil => simp [check, Args.Valid]
  | cons f fs ih =>
    simp only [List.reverse_cons, check_append, added, ih, check_keys, Args.Valid, List.map_append,
      List.map_cons, List.map_nil, nodup_snoc, List.forall_mem_append]
    simp only [List.mem_singleton, forall_eq]
    grind

theorem Args.valid_iff (a : Args) : a.problem = none ↔ a.Valid := by
  cases a with
  | fields fs => exact checked_iff fs
  | raw s =>
    cases h : classify s with
    | none => simp [Args.problem, Args.Valid, h, Problem.value, Source.ty, Ty.accepts]
    | some ty => cases ty <;> simp [Args.problem, Args.Valid, h, Problem.value, Source.ty, Ty.accepts]

theorem Field.classified {f : Field} (h : f.Valid) : ∃ k, classify f.value = some k := by
  unfold Field.value
  split
  · exact ⟨.string, Glimmer.JsonText.quote_valid _⟩
  · next e =>
    cases q : classify f.raw with
    | some k => exact ⟨k, rfl⟩
    | none =>
      simp [Valid, actual, e, q] at h
      cases ht : f.ty <;> simp [ht, Ty.accepts] at h

theorem Field.string_exact (k s : String) :
    Json.parse (Field.mk k .string s).value = .ok (.str s) :=
  Glimmer.Json.parse_quote s

namespace Compact
open Glimmer.JsonText.Cursor
open Glimmer.JsonText (Cursor)

private theorem read_key (first : Bool) (k : String) :
    (keyAt first).run (quote k ++ ":") = wrap {} := by
  have start : (keyAt first).run "\"" = stringPhase true [.obj] .object := by
    rw [Cursor.run, String.foldl_eq_foldl_toList]
    cases first <;> rfl
  rw [quote, run_append, run_append, run_append, start, escaped]
  simp only [Cursor.run, String.foldl_eq_foldl_toList]
  rfl

private theorem separator (s : Cursor) (ty : Kind) (h : s.finish = some ty) :
    s.phase ≠ .error ∧ s.wrap.run "," = keyAt false ∧ s.wrap.run "}" = objectDone := by
  cases s with
  | mk phase stack root =>
    cases stack with
    | cons => simp [finish] at h
    | nil =>
      cases phase with
      | after =>
        simp only [Cursor.run, String.foldl_eq_foldl_toList]
        exact ⟨by simp, rfl, rfl⟩
      | num pos =>
        cases pos <;> simp [finish, Glimmer.JsonText.Numeral.accept] at h
        all_goals
          simp only [Cursor.run, String.foldl_eq_foldl_toList]
          exact ⟨by simp, rfl, rfl⟩
      | _ => simp [finish] at h

private theorem member (first : Bool) (f : Field) (h : f.Valid) :
    ((keyAt first).run f.member).run "," = keyAt false ∧
    ((keyAt first).run f.member).run "}" = objectDone := by
  obtain ⟨ty, e⟩ := f.classified h
  have sep := separator (Cursor.run {} f.value) ty e
  rw [Field.member, run_append, read_key, run_wrap _ _ sep.1]
  exact sep.2

private theorem rest (first : Bool) (f : Field) (fs : List Field)
    (h : ∀ x ∈ f :: fs, x.Valid) :
    (keyAt first).run (interior (f :: fs) ++ "}") = objectDone := by
  induction fs generalizing first f with
  | nil =>
    rw [interior, List.map_cons, List.map_nil, String.intercalate_singleton, run_append]
    exact (member first f (h f (by simp))).2
  | cons g gs ih =>
    have hf := member first f (h f (by simp))
    rw [interior, List.map_cons, List.map_cons, String.intercalate_cons_cons, String.append_assoc,
      run_append, run_append, run_append, hf.1, ← run_append]
    exact ih false g (fun _ e => h _ (.tail f e))

theorem object_valid (fs : List Field) (h : ∀ f ∈ fs, f.Valid) :
    classify (objectText fs) = some .object := by
  change (Cursor.run {} _).finish = _
  have start : Cursor.run {} "{" = keyAt true := by rw [Cursor.run, String.foldl_eq_foldl_toList]; rfl
  rw [objectText, String.append_assoc, run_append, start]
  cases fs with
  | nil =>
    rw [interior, List.map_nil, String.intercalate_nil, String.empty_append, Cursor.run,
      String.foldl_eq_foldl_toList]
    rfl
  | cons f fs => rw [rest _ _ _ h]; rfl

end Compact

theorem Args.object {a : Args} (h : a.Valid) : classify a.text = some .object := by
  cases a with
  | raw => exact h
  | fields fs => exact Compact.object_valid _ h.2

end Kimi.Spec
