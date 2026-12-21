import DeepSeek.Proof.Shape

/-!
Witnesses in the grammatical input, independent of both the JSON encoder
and the event consumer. No syntactic well-formedness assumption on IDs.
-/
namespace DeepSeek
namespace Spec
open Item

private def lead (d : Document) : List Item :=
  (Item.text .reasoning d.reasoning).symbols ++ (Item.text .content d.content).symbols

private theorem none_names (ps : List Parameter) :
    (ps.flatMap Parameter.items).filterMap invokeName? = [] := by
  simp [List.filterMap_eq_nil_iff, List.mem_flatMap, Parameter.items, Parameter.partialItems, symbols]
  intro x p _ h
  rcases h with rfl | ⟨_,_,rfl⟩ | rfl <;> rfl

private theorem archived_names (xs : List Invocation) :
    (xs.flatMap Invocation.items).filterMap invokeName? = xs.map Invocation.name := by
  induction xs <;> simp_all [Invocation.items, Invocation.partialItems, none_names, invokeName?, List.filterMap_cons]

private theorem initial_names (d : Document) : (lead d).filterMap invokeName? = [] := by
  simp [lead, symbols, List.filterMap_map, Function.comp_def, invokeName?]

private theorem no_close (ps : List Parameter) :
    (ps.flatMap Parameter.items).countP endsCall = 0 := by
  simp [List.countP_eq_zero, List.mem_flatMap, Parameter.items, Parameter.partialItems, symbols]
  intro x p _ h
  rcases h with rfl | ⟨_,_,rfl⟩ | rfl <;> rfl

private theorem archived_close (xs : List Invocation) :
    (xs.flatMap Invocation.items).countP endsCall = xs.length := by
  induction xs <;> simp_all [Invocation.items, Invocation.partialItems, no_close, endsCall, List.countP_cons]

private theorem initial_close (d : Document) : (lead d).countP endsCall = 0 := by
  simp [List.countP_eq_zero, lead, symbols, endsCall]

theorem Document.close_count (d : Document) : d.transcript.countP endsCall = d.archive.length := by
  change (lead d ++ _ ++ _ ++ _).countP _ = _
  cases d.current <;> split <;>
    simp [initial_close, archived_close, no_close, Current.items, Invocation.partialItems,
      Parameter.partialItems, symbols, List.countP_map, Function.comp_def, endsCall]

private theorem info_name (ts : Tools) (inv : Invocation) :
    (inv.info ts).qualifiedName = inv.name := by
  simp only [Invocation.info, Tools.describe]
  split <;> rfl

private theorem finished_names (d : Document) (ts : Tools) :
    (d.finished ts).toList.map (·.info.qualifiedName) = d.archive.map Invocation.name := by
  apply List.ext_getElem?
  intro i
  simp [Document.finished, List.getElem?_mapIdx, Invocation.snapshot, Summary.closed,
    Option.map_map, Function.comp_def, info_name]

theorem Document.names (d : Document) (ts : Tools) :
    (d.view ts).calls.toList.map (·.info.qualifiedName) = d.transcript.filterMap invokeName? := by
  change (d.calls ts).toList.map _ = (lead d ++ _ ++ _ ++ _).filterMap _
  unfold Document.calls
  cases d.current <;> by_cases hs : d.sealedCount = 0 <;>
    simp [hs, List.filterMap_append, List.filterMap_cons, -List.filterMap_eq_nil_iff, initial_names, archived_names, finished_names,
      Current.items, Invocation.partialItems, Parameter.partialItems, none_names,
      Summary.waiting, Summary.inValue, symbols, List.filterMap_map, Function.comp_def,
      invokeName?, info_name]
  all_goals split <;> simp [info_name]

theorem Document.archived (d : Document) (i : Nat) (inv : Invocation) (h : d.archive[i]? = some inv) :
    ∃ before after, d.transcript = before ++ inv.items ++ after ∧
      (before.filterMap invokeName?).length = i := by
  obtain ⟨lt,he⟩ := List.getElem?_eq_some_iff.mp h
  let xs := d.archive.take i
  let ys := d.archive.drop (i+1)
  have eq : xs ++ inv :: ys = d.archive := by
    rw [← he]
    exact (congrArg (xs ++ ·) (List.drop_eq_getElem_cons lt).symm).trans (List.take_append_drop ..)
  refine ⟨lead d ++ xs.flatMap Invocation.items, ys.flatMap Invocation.items ++ d.current.items ++
      (if d.sealedCount = 0 then [] else [.endBlock]), ?_, ?_⟩
  · unfold transcript
    rw [← eq]
    simp [lead]
  · simp [initial_names, archived_names, xs, Nat.min_eq_left (Nat.le_of_lt lt)]

private theorem closed_no_preview (ts : Tools) (i : Nat) (inv : Invocation) :
    (Invocation.snapshot ts i inv).preview = none := rfl

theorem Document.preview_exact (d : Document) (ts : Tools) (i : Nat) (c : Call) (p : Preview) :
    let x : Parameter := ⟨p.key,p.flag,p.raw⟩
    ((d.view ts).calls[i]? = some c ∧ c.preview = some p) ↔
    i = d.index ∧ ∃ inv, d.current = .value inv x ∧ p.key ∉ (inv.summary ts).keys ∧
      c = (inv.summary ts).inValue i (inv.info ts) (inv.root ts) x := by
  rw [get_call]
  by_cases eq : i = d.index
  · subst i
    simp only [↓reduceIte, true_and]
    constructor
    · rintro ⟨h,hp⟩
      cases hc : d.current with
      | gap => simp [live,hc] at h
      | call => simp [live,hc] at h; subst c; contradiction
      | value inv q =>
        simp only [live, hc, Option.some.injEq] at h
        subst c
        unfold Summary.inValue at hp
        split at hp
        · contradiction
        · next absent =>
          simp only [Option.some.injEq] at hp
          subst p
          exact ⟨inv,rfl,by simpa using absent,rfl⟩
    · rintro ⟨inv,hc,absent,rfl⟩
      exact ⟨by simp [live,hc], by simp [Summary.inValue,absent]⟩
  · rw [ite_eq_right eq]
    exact iff_of_false (by
      rintro ⟨h,hp⟩
      obtain ⟨inv,_,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [closed_no_preview] at hp
      contradiction) (fun h => eq h.1)

theorem Document.final_value (d : Document) {z : Zone} (aligned : Aligned z d)
    {inv : Invocation} {x : Parameter} (h : d.current = .value inv x) :
    z = .value ∧ ∃ before, d.transcript = before ++ inv.partialItems ++ x.partialItems ∧
      (before.filterMap invokeName?).length = d.index := by
  have zero : z = .value ∧ d.sealedCount = 0 := by cases aligned <;> first | contradiction | exact ⟨rfl,rfl⟩
  refine ⟨zero.1, lead d ++ d.archive.flatMap Invocation.items, ?_, ?_⟩
  · simp [transcript, h, Current.items, zero.2, lead]
  · simp [initial_names, archived_names, index]

end Spec

namespace Parser
variable (v : Vocab) (ts : Tools) (m : Mode) (chunks : List (Array TokenId)) (e : Option End)

/-- One output slot for every grammatically identified invoke, with all
names in order, including unknown tools and the possibly unfinished last. -/
theorem names_exact :
    ((new v ts m).collected chunks e).output.calls.toList.map (·.info.qualifiedName) =
    (Spec.syntaxItems v m (flatten chunks) e).filterMap Item.invokeName? := by
  rw [collected_correct, ← Spec.transcript_exact v ts]
  exact Spec.Document.names ..

theorem closes_exact :
    ((new v ts m).collected chunks e).status.closed =
    (Spec.syntaxItems v m (flatten chunks) e).countP Item.endsCall := by
  rw [collected_correct, ← Spec.transcript_exact v ts]
  exact (Spec.Document.close_count _).symm

/-- The returned record comes from exactly these consecutive grammatical
items. In particular a partial last value cannot supply a closing tag. -/
theorem closed_source (i : Nat) (c : Call)
    (found : ((new v ts m).collected chunks e).output.calls[i]? = some c) (hc : c.closed = true) :
    ∃ before inv after, Spec.syntaxItems v m (flatten chunks) e = before ++
      Spec.Invocation.items inv ++ after ∧ (before.filterMap Item.invokeName?).length = i ∧
      c = Spec.Invocation.snapshot ts i inv := by
  rw [collected_correct] at found
  rw [← Spec.transcript_exact v ts]
  let d := (Spec.run v ts m (flatten chunks) e).document
  obtain ⟨inv,hi,eq⟩ := (d.closed_iff ts i c).mp ⟨found,hc⟩
  obtain ⟨pre,post,word,n⟩ := d.archived i inv hi
  exact ⟨pre,inv,post,word,n,eq⟩

/-- The live raw value accounts for the entire released suffix after
the opening parameter tag. It belongs to the reported invocation, is
not a duplicate, and has not yet produced an endParameter. -/
theorem preview_source (i : Nat) (c : Call) (p : Preview)
    (found : ((new v ts m).collected chunks e).output.calls[i]? = some c) (hp : c.preview = some p) :
    let x : Spec.Parameter := ⟨p.key,p.flag,p.raw⟩
    let y := (new v ts m).collected chunks e
    y.status.zone = .value ∧ ∃ before inv, Spec.syntaxItems v m (flatten chunks) e =
      before ++ Spec.Invocation.partialItems inv ++ x.partialItems ∧
      (before.filterMap Item.invokeName?).length = i ∧ p.key ∉ (inv.summary ts).keys ∧
      c = (inv.summary ts).inValue i (inv.info ts) (inv.root ts) x := by
  rw [collected_correct] at found ⊢
  rw [← Spec.transcript_exact v ts]
  let d := (Spec.run v ts m (flatten chunks) e).document
  obtain ⟨rfl,inv,hcur,nodup,eq⟩ := (d.preview_exact ts i c p).mp ⟨found,hp⟩
  obtain ⟨zone,before,word,n⟩ := d.final_value (Spec.aligned v ts m _ e) hcur
  exact ⟨zone,before,inv,word,n,nodup,eq⟩

end Parser
end DeepSeek
