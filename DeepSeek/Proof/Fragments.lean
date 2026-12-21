import DeepSeek.Proof.Complete

/-!
A client may ignore the accumulator and simply concatenate each invocation's
argument deltas in arrival order. This proof is about the packed event array.
-/
namespace DeepSeek
open Kaze

def Event.fragments (i : Nat) (events : List Event) : String :=
  String.join (events.map (argumentAt i))

def Output.argumentsAt (o : Output) (i : Nat) : String :=
  (o.calls[i]?.map Call.arguments).getD ""

private def appendAt (i : Nat) (s : String) (e : Event) := s ++ e.argumentAt i

private theorem append_compatible (i : Nat) : Compatible (appendAt i) := by
  intro s run a b
  cases run with
  | text => simp [appendAt, Run.event, Event.argumentAt, Event.index?]
  | data j enc =>
    cases enc <;> by_cases h : j = i <;>
      simp [appendAt, Run.event, Event.argumentAt, Event.index?, Event.arguments, h,
        Encoding.fragment, Glimmer.JsonText.escape_append, String.append_assoc]

private theorem append_fold (i : Nat) (s : String) (es : List Event) :
    es.foldl (appendAt i) s = s ++ Event.fragments i es := by
  induction es generalizing s with
  | nil => simp [Event.fragments, String.join_nil]
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [appendAt, Event.fragments, List.map_cons, String.join_cons, String.append_assoc]

private theorem modified (o : Output) (j i : Nat) (e : Event) (hi : e.index? = some j)
    (c : Call) (atJ : o.calls[j]? = some c) (live : c.closed = false) :
    Output.argumentsAt {o with calls := o.calls.modify j (·.record e)} i =
      appendAt i (o.argumentsAt i) e := by
  by_cases h : j = i
  · subst i
    have changed : (c.record e).arguments = c.arguments ++ e.arguments := by
      cases e <;> simp [Call.record, live]
    simp [Output.argumentsAt, Array.getElem?_modify, atJ, appendAt, Event.argumentAt, hi, changed]
  · simp [Output.argumentsAt, Array.getElem?_modify, h, appendAt, Event.argumentAt, hi]

private theorem started (o : Output) (i : Nat) (info : CallInfo) :
    (o.add (.start o.calls.size info)).argumentsAt i =
      appendAt i (o.argumentsAt i) (.start o.calls.size info) := by
  by_cases h : o.calls.size = i
  · subst i
    simp [Output.add, Output.argumentsAt, appendAt, Event.argumentAt, Event.index?,
      Event.arguments, Call.beginCall]
  · simp [Output.add, Output.argumentsAt, Array.getElem?_push, h, Ne.symm h, appendAt,
      Event.argumentAt, Event.index?]

private theorem live {d : Spec.Document} (ts : Tools) {c : Call} (hc : d.live ts = some c)
    (i : Nat) (e : Event) (he : e.index? = some d.index) :
    let o := d.view ts
    Output.argumentsAt {o with calls := o.calls.modify d.index (·.record e)} i =
      appendAt i (o.argumentsAt i) e := by
  exact modified _ _ _ _ he c (by rw [Spec.Document.get_call, ite_eq_left rfl, hc])
    (d.live_open ts hc).2

private theorem advance (ts : Tools) (i : Nat) (d : Spec.Document) (it : Item) :
    (Spec.emit ts d it).2.foldl (appendAt i) ((d.view ts).argumentsAt i) =
    ((Spec.emit ts d it).1.view ts).argumentsAt i := by
  rw [← Spec.view_step]
  obtain ⟨r,t,xs,cur,n⟩ := d
  cases it with
  | text ch =>
    cases ch <;> simp [Spec.emit, Output.add, Output.argumentsAt, appendAt, Event.argumentAt,
      Event.index?]
  | _ =>
    cases cur <;> simp only [Spec.emit, List.foldl_nil] <;> try rfl
    all_goals try
      simp only [Spec.opening, Spec.payload, Spec.ending]
      split <;> try rfl
    all_goals simp only [List.foldl_cons, List.foldl_nil]
    all_goals first
      | (rename_i name
         let o := (Spec.Document.mk r t xs .gap n).view ts
         have size : o.calls.size = xs.length := by simp [o, Spec.Document.view,
           Spec.Document.calls, Spec.Document.finished]
         have eq := started o i (Tools.describe ts name)
         rw [size] at eq
         exact eq.symm)
      | (solve | simp [Output.add, Output.argumentsAt, appendAt, Event.argumentAt, Event.index?])
      | (symm; simp only [Output.add]; apply live; all_goals rfl)

private theorem arguments_trace (ts : Tools) (d : Spec.Document) (i : Nat) (xs : List Item) :
    (Rule.trace (Spec.emit ts) d xs).2.foldl (appendAt i) ((d.view ts).argumentsAt i) =
    ((Rule.trace (Spec.emit ts) d xs).1.view ts).argumentsAt i := by
  induction xs generalizing d with
  | nil => rfl
  | cons it xs ih =>
    simp only [Rule.trace, List.foldl_append, advance, ih]

theorem Parser.arguments_exact (v : Vocab) (ts : Tools) (m : Mode) (chunks : List (Array TokenId))
    (e : Option End) (i : Nat) :
    let p := new v ts m
    Event.fragments i (p.deliver chunks e).2.toList =
      (p.collected chunks e).output.argumentsAt i := by
  have h := foldChunks_correct v ts m (appendAt i) "" chunks e
  have eq := replay_deliver (new v ts m) (appendAt i) (append_compatible i) "" chunks e
  dsimp only at eq h ⊢
  rw [← eq] at h
  have hx := h.2
  simp only [replay, ← Array.foldl_toList, append_fold, String.empty_append] at hx
  rw [hx, collected_correct]
  let r := Rule.trace Spec.read (Spec.start m)
    (Rule.trace Spec.utf8 [] (Spec.expand v (flatten chunks) ++ Spec.terminate e)).2
  have t := arguments_trace ts {} i r.2
  rw [append_fold, show (({} : Spec.Document).view ts).argumentsAt i = "" by
    simp [Spec.Document.view, Spec.Document.calls, Spec.Document.finished, Output.argumentsAt],
    String.empty_append] at t
  exact t

end DeepSeek
