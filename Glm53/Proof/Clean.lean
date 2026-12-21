import Glm53.Proof.Calls

/-! The clean signal is characterized entirely in terms of the original
call and tool registry. Only the documented top-level checks are made. -/
namespace Glm53.Spec

def Argument.accepted (root : Json) (f : Argument) : Prop :=
  let p := Property.get root f.key
  p.unexpected = false ∧ Glimmer.Hint.admits p.hint (value p f.raw).kind = true

structure Checked (ts : Tools) (a : Invocation) : Prop where
  known : registered ts a.name = true
  unique : (a.fields.map Argument.key).Nodup
  accepted : ∀ f ∈ a.fields, f.accepted (schemaOf ts a.name)
  required : ∀ k ∈ Glimmer.Schema.required (schemaOf ts a.name), k ∈ a.fields.map Argument.key

namespace Summary

theorem keys_spec (root : Json) (a : Summary) (fs : List Argument) (k : String) :
    k ∈ (fs.foldl (add root) a).keys ↔ k ∈ a.keys ∨ k ∈ fs.map Argument.key := by
  induction fs generalizing a with
  | nil => simp
  | cons f fs ih =>
    by_cases old : f.key ∈ a.keys <;>
      simp [ih, add, old, duplicate] <;> grind

private theorem note_clear (xs : List Issue) (b : Bool) (x : Issue) :
    note xs b x = [] ↔ xs = [] ∧ b = false := by
  cases b <;> simp [note]

private theorem add_clear (root : Json) (a : Summary) (f : Argument) :
    (a.add root f).issues = [] ↔ a.issues = [] ∧ f.key ∉ a.keys ∧ f.accepted root := by
  by_cases old : f.key ∈ a.keys
  · simp [add, duplicate, old]
  · simp [add, old, note_clear, Argument.accepted, Property.mismatch, and_assoc]

private theorem fold_clear (root : Json) (a : Summary) (fs : List Argument) :
    (fs.foldl (add root) a).issues = [] ↔ a.issues = [] ∧ (fs.map Argument.key).Nodup ∧
      ∀ f ∈ fs, f.key ∉ a.keys ∧ f.accepted root := by
  induction fs generalizing a with
  | nil => simp
  | cons f fs ih =>
    rw [List.foldl_cons, ih, add_clear]
    by_cases old : f.key ∈ a.keys
    · simp [old]
    · simp [add, old, List.nodup_cons]
      grind

private theorem missing_clear (ts : Tools) (a : Invocation) :
    (a.summary ts).missing (schemaOf ts a.name) = [] ↔
      ∀ k ∈ Glimmer.Schema.required (schemaOf ts a.name), k ∈ a.fields.map Argument.key := by
  simp [missing, List.filter_eq_nil_iff, Invocation.summary, keys_spec, initial]

end Summary

theorem checked_iff (ts : Tools) (a : Invocation) (i : Nat) :
    (a.closed ts i).clean = true ↔ Checked ts a := by
  simp only [Call.clean, Invocation.closed, Summary.closed, Summary.call, Bool.and_eq_true,
    Array.isEmpty_iff, ← Array.toList_inj,
    List.append_eq_nil_iff, List.map_eq_nil_iff, Summary.missing_clear, true_and]
  simp only [Invocation.summary, Summary.fold_clear, Summary.initial]
  by_cases h : registered ts a.name = true
  · simp [h, -List.mem_map]
    constructor
    · rintro ⟨⟨unique,accepted⟩,required⟩
      exact ⟨h,unique,accepted,required⟩
    · intro ok
      exact ⟨⟨ok.unique,ok.accepted⟩,ok.required⟩
  · exact iff_of_false (fun x => h x.1) (fun x => h x.known)

end Glm53.Spec

namespace Glm53.Parser

theorem clean_iff (v : Vocab) (ts : Tools) (xs : List (Array TokenId)) (e : Option End)
    (i : Nat) :
    ((new v ts).collected xs e).output.calls[i]?.any Call.clean = true ↔
      ∃ a, (Spec.run v ts (flatten xs) e).document.history.calls[i]? = some a ∧ Spec.Checked ts a := by
  rw [collected_correct]
  let d := (Spec.run v ts (flatten xs) e).document
  change (d.output ts).calls[i]?.any Call.clean = true ↔ _
  constructor
  · intro ok
    cases pos : (d.output ts).calls[i]? with
    | none => simp [pos] at ok
    | some c =>
      simp only [pos,Option.any_some] at ok
      have done : c.complete = true := ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp ok).1).1
      obtain ⟨a,ha,rfl⟩ := d.complete ts pos done
      exact ⟨a,ha,(Spec.checked_iff ..).mp ok⟩
  · rintro ⟨a,ha,ok⟩
    rw [d.confirmed ts i a ha]
    exact (Spec.checked_iff ts a i).mpr ok

end Glm53.Parser
