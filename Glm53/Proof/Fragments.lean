import Glm53.Proof.Calls

/-! Verify the lightest possible client of the streaming API. Concatenating
only argument deltas at a fixed index is exact, even on malformed inputs.
In particular the parser never emits a delta that the full consumer would
ignore because of an out-of-range index or a previously closed call. -/
namespace Glm53

theorem Event.compatible_arguments (i : Nat) : Compatible (appendArguments i) := by
  intro acc r s t
  cases r with
  | text => rfl
  | data j d =>
    cases d <;> by_cases e : j = i <;> simp [Run.event,appendArguments,index?,arguments,e,
      Glimmer.JsonText.escape_append,String.append_assoc]

namespace Output

def writable (o : Output) (i : Nat) : Prop :=
  (o.calls[i]?.map (·.complete)) = some false

def legal (o : Output) : Event → Prop
  | .text .. => True
  | .call i .. => i = o.calls.size
  | .parameter i .. | .data i .. | .endParameter i .. | .commitString i ..
  | .duplicate i .. | .close i .. => o.writable i

def legalList (o : Output) : List Event → Prop
  | [] => True
  | e :: es => o.legal e ∧ (o.add e).legalList es

private theorem edit (o : Output) (i j : Nat) (e : Event) (pos : e.index? = some j)
    (live : o.writable j) :
    ({o with calls := o.calls.modify j (·.add e)} : Output).argumentsAt i =
      e.appendArguments i (o.argumentsAt i) := by
  by_cases eq : j = i
  · subst i
    obtain ⟨c,hc,openCall⟩ := Option.map_eq_some_iff.mp live
    simp only [argumentsAt,Array.getElem?_modify,hc,Event.appendArguments,pos]
    cases e <;> simp [Call.add,openCall]
  · simp [argumentsAt,Array.getElem?_modify,Event.appendArguments,pos,eq]

theorem argument_step (o : Output) (e : Event) (i : Nat) (ok : o.legal e) :
    (o.add e).argumentsAt i = e.appendArguments i (o.argumentsAt i) := by
  cases e with
  | text ch => cases ch <;> rfl
  | call j name known =>
    change j = o.calls.size at ok
    subst j
    by_cases eq : i = o.calls.size
    · subst i
      simp [add,argumentsAt,Event.appendArguments,Event.index?,Event.arguments,Call.start]
    · simp [add,argumentsAt,Event.appendArguments,Event.index?,Array.getElem?_push,eq,Ne.symm eq]
  | _ => exact edit o i _ _ rfl ok

theorem argument_fold (o : Output) (es : List Event) (i : Nat) (ok : o.legalList es) :
    (es.foldl add o).argumentsAt i = es.foldl (Event.appendArguments i) (o.argumentsAt i) := by
  induction es generalizing o with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,List.foldl_cons,ih _ ok.2,argument_step o e i ok.1]

theorem legal_append (o : Output) (xs ys : List Event) :
    o.legalList (xs ++ ys) ↔ o.legalList xs ∧ (xs.foldl add o).legalList ys := by
  induction xs generalizing o with
  | nil => simp [legalList]
  | cons x xs ih => simp [legalList,ih,and_assoc]

theorem still_open (o : Output) (i : Nat) (s : String) (live : o.writable i) :
    (o.add (.commitString i s)).writable i := by
  obtain ⟨c,hc,openCall⟩ := Option.map_eq_some_iff.mp live
  simp [add,writable,Array.getElem?_modify,hc,Call.add,openCall]

end Output

namespace Spec

def Legal (ts : Tools) (h : History) (m : Stage) (r : Production) : Prop :=
  ((Document.mk h m none).output ts).legalList r.2

private theorem writing (ts : Tools) (h : History) (m : Stage)
    (c : Call) (hc : (Document.mk h m none).current ts = some c) :
    ((Document.mk h m none).output ts).writable h.calls.length := by
  have active := Document.active _ _ hc
  simp [Output.writable,Document.lookup,Document.slot,hc,active.2]

private theorem named_legal (ts : Tools) (h : History) (s : String) (f : Follow) :
    Legal ts h (.name s) (named ts h s f) := by
  unfold named
  split
  · trivial
  · cases f <;>
      simp [Legal,Output.legalList,Output.legal,Document.output,Document.current,History.output,
        next,close,Output.writable,Output.add,Call.start]

private theorem raw_legal (ts : Tools) (h : History) (c : Invocation) (f : Argument) (s : String) :
    Legal ts h (.value c f) (raw ts h c f s) := by
  have w := writing ts h (.value c f) _ rfl
  simp only [raw,Legal,dataLabels]
  repeat' split
  all_goals first | trivial | exact ⟨w,trivial⟩ | exact ⟨w,Output.still_open _ _ _ w,trivial⟩

private theorem end_legal (ts : Tools) (h : History) (c : Invocation) (f : Argument) :
    Legal ts h (.value c f) (fieldEnd ts h c f) := by
  have w := writing ts h (.value c f) _ rfl
  simp only [fieldEnd,Legal]
  repeat' split
  all_goals first | trivial | exact ⟨w,trivial⟩

private theorem parameter_legal (ts : Tools) (h : History) (c : Invocation) (k : String) :
    Legal ts h (.beforeValue c k) (parameter ts h c k) := by
  have w := writing ts h (.beforeValue c k) _ rfl
  simp only [parameter,Legal]
  split <;> exact ⟨w,trivial⟩

private theorem char_legal (ts : Tools) (h : History) (m : Stage) (x : Char) :
    Legal ts h m (production ts h m (.char x)) := by
  cases m with
  | body ch => exact ⟨trivial,trivial⟩
  | value c f => exact raw_legal ..
  | key => trivial
  | name s =>
    simp only [production,name]
    repeat' split
    all_goals first | trivial | exact named_legal ts h s .space
  | _ => simp only [production,arguments,beforeValue,afterCall]; split <;> trivial

private theorem tag_legal (ts : Tools) (h : History) (m : Stage) (t : Tag) :
    Legal ts h m (production ts h m (.tag t)) := by
  cases m with
  | body ch => cases t <;> first | trivial | exact ⟨trivial,trivial⟩
  | value c f => cases t <;> first | exact end_legal .. | exact raw_legal ..
  | beforeValue c k => cases t <;> first | trivial | exact parameter_legal ..
  | arguments c => cases t <;> first | trivial | exact ⟨writing ts h (.arguments c) _ rfl,trivial⟩
  | name s =>
    cases t <;> try trivial
    case endCall => exact named_legal ts h s .close
    case key => exact named_legal ts h s .key
  | _ => cases t <;> trivial

theorem read_legal (ts : Tools) (d : Document) (x : Glyph) :
    (d.output ts).legalList (read ts d x).2 := by
  obtain ⟨h,m,_|e⟩ := d
  · cases x with
    | char => exact char_legal ..
    | tag => exact tag_legal ..
    | _ => trivial
  · cases x <;> trivial

theorem word_legal (ts : Tools) (d : Document) (xs : List Glyph) :
    (d.output ts).legalList (Kaze.Rule.trace (read ts) d xs).2 := by
  induction xs generalizing d with
  | nil => trivial
  | cons x xs ih =>
    have e := read_projects ts d x
    unfold Projects at e
    simp only [Kaze.Rule.trace,Output.legal_append,e]
    exact ⟨read_legal ts d x,ih _⟩

theorem run_legal (v : Vocab) (ts : Tools) (ids : List TokenId) (e : Option End) :
    Output.legalList {} (run v ts ids e).events :=
  word_legal ts {} (Kaze.Rule.trace unicode [] (expand v ids ++ ending e)).2

end Spec

/-- A service that just appends the arguments of each event at index i
gets exactly the argument string of that call, even before closure. -/
theorem Parser.fragments_exact (v : Vocab) (ts : Tools) (xs : List (Array TokenId))
    (e : Option End) (i : Nat) :
    ((new v ts).deliver xs e).2.foldl (Event.appendArguments i) "" =
      ((new v ts).collected xs e).output.argumentsAt i := by
  have x := replay_deliver (new v ts) _ (Event.compatible_arguments i) "" xs e
  have y := foldChunks_correct v ts _ (Event.compatible_arguments i) "" xs e
  have h := Output.argument_fold {} _ i (Spec.run_legal v ts (flatten xs) e)
  rw [Spec.run_projects] at h
  rw [collected_correct]
  exact (congrArg Prod.snd x).trans (y.2.trans h.symm)

end Glm53
