import Glimmer.Proof.Streaming

namespace Glimmer

/-- Everything already committed is stable. The live preview is a cursor,
not an append-only log (raw data has its own irrevocable events). -/
structure Call.Stable (before after : Call) : Prop where
  index : before.index = after.index
  info : before.info = after.info
  arguments : before.arguments.toList <+: after.arguments.toList
  issues : before.issues.toList <+: after.issues.toList
  closed : before.complete = true → before = after

namespace Call.Stable

theorem refl (x : Call) : x.Stable x := ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, fun _ => rfl⟩

theorem trans {x y z : Call} (a : x.Stable y) (b : y.Stable z) : x.Stable z :=
  ⟨a.index.trans b.index, a.info.trans b.info, a.arguments.trans b.arguments,
   a.issues.trans b.issues, fun h => by rw [← a.closed h] at b; exact b.closed h⟩

private theorem issue_append (xs : Array Issue) (i : Issue) :
    xs.toList <+: (xs.push i).toList := by rw [Array.toList_push]; exact List.prefix_append ..

theorem record (x : Call) (e : Event) : x.Stable (x.record e) := by
  by_cases h : x.complete = true
  · rw [Call.record.eq_def, ite_eq_left h]
    exact refl _
  rw [Call.record.eq_def, ite_eq_right h]
  cases e <;> simp only <;> constructor
  all_goals first | rfl | exact fun he => False.elim (h he) | skip
  all_goals simp only [String.toList_append, Array.toList_append, Array.toList_push]
  all_goals first | exact List.prefix_rfl | exact List.prefix_append .. | skip
  all_goals
    repeat' split
    all_goals first | exact List.prefix_rfl | exact issue_append .. |
      exact (issue_append ..).trans (issue_append ..)

end Call.Stable

/-- Pointwise observations, including sealed blocks and all four public
string projections of the response. -/
structure Output.Stable (x y : Output) : Prop where
  reasoning : x.reasoning.toList <+: y.reasoning.toList
  content : x.content.toList <+: y.content.toList
  commentary : x.commentary.toList <+: y.commentary.toList
  answer : x.answer.toList <+: y.answer.toList
  seals : x.sealedCount ≤ y.sealedCount
  length : x.calls.size ≤ y.calls.size
  calls : ∀ (i : Nat) (a : Call), x.calls[i]? = some a → ∃ b, y.calls[i]? = some b ∧ a.Stable b

namespace Output.Stable

theorem refl (x : Output) : x.Stable x :=
  ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, Nat.le_refl _,
    Nat.le_refl _, fun _ a h => ⟨a, h, .refl _⟩⟩

theorem trans {x y z : Output} (a : x.Stable y) (b : y.Stable z) : x.Stable z := by
  refine ⟨a.reasoning.trans b.reasoning, a.content.trans b.content, a.commentary.trans b.commentary,
    a.answer.trans b.answer, Nat.le_trans a.seals b.seals, Nat.le_trans a.length b.length, ?_⟩
  intro i c e
  obtain ⟨d, f, g⟩ := a.calls i c e
  obtain ⟨t, u, v⟩ := b.calls i d f
  exact ⟨t, u, g.trans v⟩

private theorem app (x y : String) : x.toList <+: (x ++ y).toList := by
  rw [String.toList_append]
  exact List.prefix_append ..

private theorem modify (x : Output) (j : Nat) (e : Event) :
    x.Stable {x with calls := x.calls.modify j (·.record e)} := by
  refine ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, Nat.le_refl _,
    by simp, ?_⟩
  intro i a h
  simp only [Array.getElem?_modify, h]
  split
  · exact ⟨a.record e, rfl, Call.Stable.record _ _⟩
  · exact ⟨a, rfl, .refl _⟩

theorem add (x : Output) (e : Event) : x.Stable (x.add e) := by
  cases e with
  | text ch s =>
    cases ch <;> simp only [Output.add, Output.addText] <;> constructor
    all_goals first | exact List.prefix_rfl | exact app .. | exact Nat.le_refl _ |
      exact (refl x).calls
  | start i info =>
    rw [Output.add]
    refine ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, Nat.le_refl _,
      by simp, ?_⟩
    intro j c h
    have ne : j ≠ x.calls.size := by
      obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp h
      omega
    exact ⟨c, by simp [Array.getElem?_push, ne, h], .refl c⟩
  | «seal» n =>
    exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
      Nat.le_max_left _ _, Nat.le_refl _, (refl x).calls⟩
  | _ => exact modify ..

theorem fold (x : Output) (es : List Event) : x.Stable (es.foldl Output.add x) := by
  induction es generalizing x with
  | nil => exact refl _
  | cons e es ih => exact (add x e).trans (ih _)

theorem of_prefix (x : Output) {as bs : List Event} (h : as <+: bs) :
    (as.foldl Output.add x).Stable (bs.foldl Output.add x) := by
  obtain ⟨more, rfl⟩ := h
  rw [List.foldl_append]
  exact fold ..

theorem frozen {x y : Output} (h : x.Stable y) {i : Nat} {c : Call}
    (e : x.calls[i]? = some c) (closed : c.complete = true) : y.calls[i]? = some c := by
  obtain ⟨d, hd, hd'⟩ := h.calls i c e
  rw [hd'.closed closed, hd]

theorem sealed {x y : Output} (h : x.Stable y) {i : Nat}
    (e : x.blockClosed i = true) : y.blockClosed i = true := by
  simp only [Output.blockClosed, decide_eq_true_eq] at *
  exact Nat.lt_of_lt_of_le e h.seals

end Output.Stable

/-- No text retraction, no change of call identity, append-only argument
strings, and finalized calls frozen even on a later malformed suffix. -/
theorem Parser.output_irrevocable (v : Vocab) (ts : Tools) (xs ys : List (Array TokenId))
    (h : flatten xs <+: flatten ys) (ending : Option End) :
    ((new v ts).collected xs none).output.Stable ((new v ts).collected ys ending).output := by
  rw [collected_correct, collected_correct]
  exact Output.Stable.of_prefix {} (Spec.log_prefix v ts h ending)

end Glimmer
