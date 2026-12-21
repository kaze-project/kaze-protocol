import Kimi.Proof.Streaming

namespace Kimi

structure Call.Stable (a b : Call) : Prop where
  index : a.index = b.index
  info : a.info = b.info
  arguments : a.arguments.toList <+: b.arguments.toList
  problem : ∀ p, a.problem = some p → b.problem = some p
  closed : a.closed = true → a = b

namespace Call.Stable

theorem refl (a : Call) : a.Stable a := ⟨rfl, rfl, List.prefix_rfl, fun _ => id, fun _ => rfl⟩

theorem trans {a b c : Call} (x : a.Stable b) (y : b.Stable c) : a.Stable c :=
  ⟨x.index.trans y.index, x.info.trans y.info, x.arguments.trans y.arguments,
   fun p e => y.problem p (x.problem p e),
   fun e => by rw [← x.closed e] at y; exact y.closed e⟩

theorem record (a : Call) (e : Event) : a.Stable (a.record e) := by
  by_cases h : a.closed = true
  · rw [Call.record.eq_def, ite_eq_left h]
    exact refl _
  rw [Call.record.eq_def, ite_eq_right h]
  dsimp only
  split <;> constructor
  all_goals first | rfl | exact fun he => False.elim (h he) |
    (rw [String.toList_append]; exact List.prefix_append ..) | skip
  all_goals
    intro p hp
    simp [Problem.key, Problem.value, hp]

theorem complete {a b : Call} (h : a.Stable b) (e : a.complete = true) : a = b :=
  h.closed (by simp only [Call.complete, Bool.and_eq_true] at e; exact e.1)

theorem candidate {a b : Call} (h : a.Stable b) (e : a.candidate = true) : a = b :=
  h.complete (by simp only [Call.candidate, Bool.and_eq_true] at e; exact e.1.1)

end Call.Stable

/-- Every previously delivered scalar, name and slot remains accessible.
A closed call is frozen, including a rejected one. -/
structure Output.Stable (x y : Output) : Prop where
  reasoning : x.reasoning.toList <+: y.reasoning.toList
  content : x.content.toList <+: y.content.toList
  seals : x.sealedCount ≤ y.sealedCount
  length : x.calls.size ≤ y.calls.size
  calls : ∀ (i : Nat) (a : Call), x.calls[i]? = some a → ∃ b, y.calls[i]? = some b ∧ a.Stable b

namespace Output.Stable

theorem refl (x : Output) : x.Stable x :=
  ⟨List.prefix_rfl, List.prefix_rfl, Nat.le_refl _, Nat.le_refl _,
    fun _ a h => ⟨a, h, .refl _⟩⟩

theorem trans {x y z : Output} (a : x.Stable y) (b : y.Stable z) : x.Stable z := by
  refine ⟨a.reasoning.trans b.reasoning, a.content.trans b.content, Nat.le_trans a.seals b.seals,
    Nat.le_trans a.length b.length, ?_⟩
  intro i c e
  obtain ⟨d, f, g⟩ := a.calls i c e
  obtain ⟨t, u, v⟩ := b.calls i d f
  exact ⟨t, u, g.trans v⟩

private theorem app (x y : String) : x.toList <+: (x ++ y).toList := by
  rw [String.toList_append]
  exact List.prefix_append ..

private theorem modify (x : Output) (j : Nat) (e : Event) :
    x.Stable {x with calls := x.calls.modify j (·.record e)} := by
  refine ⟨List.prefix_rfl, List.prefix_rfl, Nat.le_refl _, by simp, ?_⟩
  intro i a h
  simp only [Array.getElem?_modify, h]
  split
  · exact ⟨a.record e, rfl, Call.Stable.record _ _⟩
  · exact ⟨a, rfl, .refl _⟩

theorem add (x : Output) (e : Event) : x.Stable (x.add e) := by
  cases e with
  | text ch s =>
    cases ch <;> simp only [Output.add] <;> constructor
    all_goals first | exact List.prefix_rfl | exact app .. | exact Nat.le_refl _ |
      exact (refl x).calls
  | start i info =>
    rw [Output.add]
    refine ⟨List.prefix_rfl, List.prefix_rfl, Nat.le_refl _, by simp, ?_⟩
    intro j c h
    have ne : j ≠ x.calls.size := by
      obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp h
      omega
    exact ⟨c, by simp [Array.getElem?_push, ne, h], .refl c⟩
  | «seal» n =>
    exact ⟨List.prefix_rfl, List.prefix_rfl, Nat.le_max_left _ _, Nat.le_refl _, (refl x).calls⟩
  | _ => exact modify ..

theorem fold (x : Output) (es : List Event) : x.Stable (es.foldl Output.add x) := by
  induction es generalizing x with
  | nil => exact refl x
  | cons e es ih => exact (add x e).trans (ih _)

theorem frozen {x y : Output} (h : x.Stable y) {i : Nat} {a : Call}
    (e : x.calls[i]? = some a) (closed : a.closed = true) : y.calls[i]? = some a := by
  obtain ⟨b, hb, s⟩ := h.calls i a e
  rw [s.closed closed, hb]

theorem blockClosed {x y : Output} (h : x.Stable y) {i : Nat}
    (e : x.blockClosed i = true) : y.blockClosed i = true := by
  simp only [Output.blockClosed, decide_eq_true_eq] at *
  exact Nat.lt_of_lt_of_le e h.seals

end Output.Stable

theorem Parser.output_irrevocable (v : Vocab) (ts : Tools) (m : Mode)
    (xs ys : List (Array TokenId)) (h : flatten xs <+: flatten ys) (ending : Option End) :
    ((new v ts m).collected xs none).output.Stable
      ((new v ts m).collected ys ending).output := by
  rw [collected_correct, collected_correct, ← Spec.result_from_events, ← Spec.result_from_events]
  obtain ⟨es, e⟩ := Spec.log_prefix v ts m h ending
  rw [← e, List.foldl_append]
  exact Output.Stable.fold ..

end Kimi
