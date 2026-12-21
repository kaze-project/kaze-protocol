import DeepSeek.Proof.Shape

namespace DeepSeek.Spec

private theorem flag_eq (f : Flag) : (f == .unspecified) = true ↔ f = .unspecified := by
  cases f <;> decide

private theorem add_issues (root : Json) (s : Summary) (p : Parameter) :
    (s.add root p).issues = [] ↔ s.issues = [] ∧ p.key ∉ s.keys ∧ p.checked root := by
  simp only [Summary.add, Summary.fieldIssues, Parameter.checked, flag_eq,
    List.contains_iff_mem]
  cases (p.member (Glimmer.Schema.property root p.key).hint).kind <;>
    simp only [Option.isNone, Option.any, Option.some.injEq] <;> repeat' split
  all_goals simp_all

private theorem step_unique {xs : List String} {p : Parameter} {ps : List Parameter}
    (h : (xs ++ (p :: ps).map Parameter.key).Nodup) :
    p.key ∉ xs ∧ ((xs ++ [p.key]) ++ ps.map Parameter.key).Nodup := by
  refine ⟨fun hm => (List.nodup_append.mp h).2.2 _ hm p.key (by simp) rfl, ?_⟩
  simpa using h

private theorem no_issues (root : Json) (s : Summary) (ps : List Parameter) (nd : s.keys.Nodup) :
    (ps.foldl (Summary.add root) s).issues = [] ↔
    s.issues = [] ∧ (s.keys ++ ps.map Parameter.key).Nodup ∧ ∀ p ∈ ps, p.checked root := by
  induction ps generalizing s with
  | nil => simp [nd]
  | cons p ps ih =>
    rw [List.foldl_cons]
    by_cases h : p.key ∈ s.keys
    · have nodup : (s.add root p).keys.Nodup := by rw [Summary.add_keys]; simp [h, nd]
      rw [ih _ nodup, add_issues]
      exact iff_of_false (fun q => q.1.2.1 h) (fun q => (step_unique q.2.1).1 h)
    · have keys : (s.add root p).keys = s.keys ++ [p.key] := by rw [Summary.add_keys]; simp [h]
      have nodup : (s.add root p).keys.Nodup := by
        rw [keys, List.nodup_append]
        exact ⟨nd, by simp, by
          intro a ha b hb e
          simp only [List.mem_singleton] at hb
          exact h ((e.trans hb) ▸ ha)⟩
      rw [ih _ nodup, add_issues, keys]
      simp [h, and_assoc, and_left_comm]

private theorem unique_keys (root : Json) (s : Summary) (ps : List Parameter)
    (nd : (s.keys ++ ps.map Parameter.key).Nodup) :
    (ps.foldl (Summary.add root) s).keys = s.keys ++ ps.map Parameter.key := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    have keys : (s.add root p).keys = s.keys ++ [p.key] := by
      rw [Summary.add_keys]; simp [(step_unique nd).1]
    rw [List.foldl_cons, ih _ (by rw [keys]; exact (step_unique nd).2), keys]
    simp

private theorem valid_values (root : Json) (s : Summary) (ps : List Parameter) (hs : s.valid = true)
    (fields : ∀ p ∈ ps, p.checked root) :
    (ps.foldl (Summary.add root) s).valid = true := by
  induction ps generalizing s with
  | nil => exact hs
  | cons p ps ih =>
    apply ih _ _ (fun q h => fields q (.tail _ h))
    obtain ⟨k,hk,_⟩ := (fields p (.head _)).2.2
    rw [Summary.add_valid, hs, hk]
    split <;> rfl

theorem Invocation.keys (ts : Tools) (inv : Invocation) (nd : (inv.parameters.map Parameter.key).Nodup) :
    (inv.summary ts).keys = inv.parameters.map Parameter.key :=
  unique_keys (inv.root ts) (Summary.initial (inv.info ts)) inv.parameters nd

private theorem missing_iff (root : Json) (s : Summary) :
    s.missing root = [] ↔ ∀ k ∈ Glimmer.Schema.required root, k ∈ s.keys := by
  simp [Summary.missing, List.filter_eq_nil_iff]

private theorem initial_iff (ts : Tools) (inv : Invocation) :
    (Summary.initial (inv.info ts)).issues = [] ↔
      (Tools.splitName inv.name).isSome = true ∧ (Tools.lookup ts inv.name).isSome = true := by
  cases h : Tools.splitName inv.name <;> simp [Summary.initial, Invocation.info, Tools.describe, h]
  cases Tools.lookup ts inv.name <;> simp

private theorem toArray_eq_empty {α : Type} (xs : List α) : xs.toArray = #[] ↔ xs = [] := by
  constructor
  · intro h
    simpa using congrArg Array.toList h
  · rintro rfl
    rfl

theorem checked_iff (ts : Tools) (inv : Invocation) (i : Nat) :
    (Invocation.snapshot ts i inv).clean = true ↔ inv.Checked ts := by
  have eq := no_issues (inv.root ts) (Summary.initial (inv.info ts)) inv.parameters (by
    simp [Summary.initial, Summary.keys])
  rw [initial_iff] at eq
  change (inv.summary ts).issues = [] ↔ _ ∧ (inv.parameters.map Parameter.key).Nodup ∧ _ at eq
  simp only [Call.clean, Call.complete, Invocation.snapshot, Summary.closed, Bool.and_eq_true,
    true_and, Array.isEmpty_iff, toArray_eq_empty, List.append_eq_nil_iff,
    List.map_eq_nil_iff, missing_iff, eq]
  constructor
  · rintro ⟨_,⟨⟨⟨name,reg⟩,nd,fields⟩,req⟩⟩
    rw [inv.keys ts nd] at req
    exact ⟨name,reg,nd,fields,req⟩
  · intro ok
    have valid : (inv.summary ts).valid = true :=
      valid_values (inv.root ts) (Summary.initial (inv.info ts)) inv.parameters rfl ok.fields
    have registered : (inv.info ts).registered = true := by
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ok.name
      simp [Invocation.info, Tools.describe, hx, ok.registered]
    rw [inv.keys ts ok.unique]
    exact ⟨⟨valid,registered⟩,⟨⟨ok.name,ok.registered⟩,ok.unique,ok.fields⟩,ok.required⟩

end DeepSeek.Spec

namespace DeepSeek.Parser
variable (v : Vocab) (ts : Tools) (m : Mode) (chunks : List (Array TokenId)) (e : Option End)

theorem clean_iff (i : Nat) (c : Call) :
    let y := (new v ts m).collected chunks e
    let doc := (Spec.run v ts m (flatten chunks) e).document
    (y.output.calls[i]? = some c ∧ c.clean = true) ↔
      ∃ inv, doc.archive[i]? = some inv ∧ c = Spec.Invocation.snapshot ts i inv ∧
        inv.Checked ts := by
  rw [collected_correct]
  let doc := (Spec.run v ts m (flatten chunks) e).document
  constructor
  · rintro ⟨h,clean⟩
    have closed : c.closed = true := by
      simp only [Call.clean, Call.complete, Bool.and_eq_true] at clean
      exact clean.1.1.1
    obtain ⟨inv,hi,rfl⟩ := (doc.closed_iff ts i c).mp ⟨h,closed⟩
    exact ⟨inv,hi,rfl,(Spec.checked_iff ts inv i).mp clean⟩
  · rintro ⟨inv,hi,rfl,ok⟩
    exact ⟨((doc.closed_iff ts i _).mpr ⟨inv,hi,rfl⟩).1,(Spec.checked_iff ts inv i).mpr ok⟩

/-- A candidate is exactly a checked invocation in the archive of a sealed,
normally stopped response. This predicate is not a permission to run a tool. -/
theorem candidate_iff (i : Nat) :
    let y := (new v ts m).collected chunks e
    let doc := (Spec.run v ts m (flatten chunks) e).document
    y.candidate i = true ↔ y.status.normalEnd = true ∧ y.status.blockClosed = true ∧
      ∃ inv, doc.archive[i]? = some inv ∧ inv.Checked ts := by
  have coh := coherent v ts m chunks e
  simp only [Result.candidate, Bool.and_eq_true, Option.any_eq_true, Output.blockClosed,
    decide_eq_true_eq, coh.sealedCount]
  constructor
  · rintro ⟨⟨normal,lt⟩,c,h,ok⟩
    obtain ⟨inv,hi,_,checked⟩ := (clean_iff v ts m chunks e i c).mp ⟨h,ok⟩
    exact ⟨normal,by split at lt <;> first | assumption | omega,inv,hi,checked⟩
  · rintro ⟨normal,hs,inv,hi,checked⟩
    have ok := (clean_iff v ts m chunks e i _).mpr ⟨inv,hi,rfl,checked⟩
    have lt := ((counts_exact v ts m chunks e).2 i _ ok.1).2.mp rfl
    exact ⟨⟨normal,by rw [ite_eq_left hs]; exact lt⟩,_,ok⟩

theorem candidate_decodes (i : Nat)
    (hc : ((new v ts m).collected chunks e).candidate i = true) :
    ∃ c fields, ((new v ts m).collected chunks e).output.calls[i]? = some c ∧
      c.clean = true ∧ Glimmer.Json.parse c.arguments = .ok (.obj fields) := by
  simp only [Result.candidate, Bool.and_eq_true, Option.any_eq_true] at hc
  obtain ⟨_,c,h,clean⟩ := hc
  have complete := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp clean).1).1
  obtain ⟨fields,parsed⟩ := complete_decodes v ts m chunks e i c h complete
  exact ⟨c,fields,h,clean,parsed⟩

end DeepSeek.Parser
