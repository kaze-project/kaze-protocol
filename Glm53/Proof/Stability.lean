import Glm53.Proof.Streaming

namespace Glm53

/-- The preview is a cursor, cleared upon completion of its field.
All its data events are separately covered by events_irrevocable. -/
structure Call.Stable (before after : Call) : Prop where
  index : before.index = after.index
  name : before.name = after.name
  registered : before.registered = after.registered
  arguments : before.arguments.toList <+: after.arguments.toList
  issues : before.issues.toList <+: after.issues.toList
  closed : before.complete = true → before = after

namespace Call.Stable

theorem refl (x : Call) : x.Stable x :=
  ⟨rfl,rfl,rfl,List.prefix_rfl,List.prefix_rfl,fun _ => rfl⟩

theorem trans {x y z : Call} (a : x.Stable y) (b : y.Stable z) : x.Stable z :=
  ⟨a.index.trans b.index, a.name.trans b.name, a.registered.trans b.registered,
    a.arguments.trans b.arguments, a.issues.trans b.issues,
    fun h => by rw [← a.closed h] at b; exact b.closed h⟩

theorem add (x : Call) (e : Event) : x.Stable (x.add e) := by
  by_cases h : x.complete = true
  · rw [Call.add.eq_def, ite_eq_left h]
    exact refl _
  rw [Call.add.eq_def, ite_eq_right h]
  cases e <;> simp only <;> constructor
  all_goals first | rfl | exact fun he => False.elim (h he) | skip
  all_goals
    repeat' split
    all_goals simp only [String.toList_append, Array.toList_append, Array.toList_push]
    all_goals first | exact List.prefix_rfl | exact List.prefix_append ..

end Call.Stable

structure Output.Stable (x y : Output) : Prop where
  reasoning : x.reasoning.toList <+: y.reasoning.toList
  content : x.content.toList <+: y.content.toList
  length : x.calls.size ≤ y.calls.size
  calls : ∀ (i : Nat) (c : Call), x.calls[i]? = some c → ∃ d, y.calls[i]? = some d ∧ c.Stable d

namespace Output.Stable

theorem refl (x : Output) : x.Stable x :=
  ⟨List.prefix_rfl,List.prefix_rfl,Nat.le_refl _,fun _ a h => ⟨a,h,.refl _⟩⟩

theorem trans {x y z : Output} (a : x.Stable y) (b : y.Stable z) : x.Stable z := by
  refine ⟨a.reasoning.trans b.reasoning, a.content.trans b.content, Nat.le_trans a.length b.length, ?_⟩
  intro i c hc
  obtain ⟨d,hd,cd⟩ := a.calls _ _ hc
  obtain ⟨t,ht,dt⟩ := b.calls _ _ hd
  exact ⟨t,ht,cd.trans dt⟩

private theorem edit (x : Output) (j : Nat) (e : Event) :
    x.Stable {x with calls := x.calls.modify j (·.add e)} := by
  refine ⟨List.prefix_rfl, List.prefix_rfl, by simp, ?_⟩
  intro i a h
  simp only [Array.getElem?_modify, h]
  split
  · exact ⟨a.add e, rfl, Call.Stable.add _ _⟩
  · exact ⟨a, rfl, .refl _⟩

theorem add (x : Output) (e : Event) : x.Stable (x.add e) := by
  cases e with
  | text ch s =>
    cases ch <;> simp only [Output.add] <;> constructor
    all_goals first | exact List.prefix_rfl | exact Nat.le_refl _ | exact (refl x).calls |
      rw [String.toList_append]; exact List.prefix_append ..
  | call i name known =>
    rw [Output.add]
    refine ⟨List.prefix_rfl,List.prefix_rfl,by simp,?_⟩
    intro j c h
    have ne : j ≠ x.calls.size := by
      obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
      omega
    exact ⟨c,by simp [Array.getElem?_push,ne,h],.refl c⟩
  | _ => exact edit ..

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
  obtain ⟨d,hd,cd⟩ := h.calls i c e
  rw [cd.closed closed, hd]

end Output.Stable

/-- Per-channel and per-index non-retraction for arbitrary finite inputs.
In particular a completed call is unchanged even when a later call fails. -/
theorem Parser.output_irrevocable (v : Vocab) (ts : Tools) (xs ys : List (Array TokenId))
    (h : flatten xs <+: flatten ys) (e : Option End) :
    ((new v ts).collected xs none).output.Stable ((new v ts).collected ys e).output := by
  rw [collected_correct, collected_correct]
  have ok := Output.Stable.of_prefix {} (Spec.log_prefix v ts h e)
  simp only [Spec.run_projects] at ok
  exact ok

end Glm53
