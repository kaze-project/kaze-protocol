import Kimi.Proof.Structure

/-! Delayed confirmation of the enclosing tools section. An individual
call can be closed, even complete, before its block is confirmed. -/
namespace Kimi
namespace Spec

/-- A real tools close occurs after at least i+1 invocation closes. -/
def Confirmed (i : Nat) (items : List Item) (t : Counts := {}) : Prop :=
  ∃ before after, items = before ++ .endTools :: after ∧
    i < (before.foldl Counts.add t).closes

private theorem confirmed_cons (i : Nat) (x : Item) (xs : List Item) (t : Counts) :
    Confirmed i (x :: xs) t ↔
      (x = .endTools ∧ i < t.closes) ∨ Confirmed i xs (t.add x) := by
  constructor
  · rintro ⟨_ | ⟨y, ys⟩, after, eq, lt⟩
    · exact .inl ⟨(List.cons.inj eq).1, lt⟩
    · obtain ⟨h, he⟩ := List.cons.inj eq
      subst y
      exact .inr ⟨ys, after, he, lt⟩
  · rintro (⟨rfl, lt⟩ | ⟨before, after, eq, lt⟩)
    · exact ⟨[], xs, rfl, lt⟩
    · exact ⟨x :: before, after, by rw [eq]; rfl, lt⟩

private theorem sealed_iff (i : Nat) (items : List Item) (t : Counts) :
    i < (items.foldl Counts.add t).sealedCount ↔
      i < t.sealedCount ∨ Confirmed i items t := by
  induction items generalizing t with
  | nil => simp [Confirmed]
  | cons x xs ih =>
    rw [List.foldl_cons, ih, confirmed_cons, ← or_assoc]
    cases x <;> simp [Counts.add]
    have hm : i < max t.sealedCount t.closes ↔ i < t.sealedCount ∨ i < t.closes := by omega
    rw [hm]

theorem confirmed_iff (i : Nat) (items : List Item) :
    i < (items.foldl Counts.add {}).sealedCount ↔ Confirmed i items := by
  simpa using sealed_iff i items {}

end Spec
namespace Parser

theorem blockClosed_iff (v : Vocab) (ts : Tools) (m : Mode) (chunks : List (Array TokenId))
    (e : Option End) (i : Nat) :
    ((new v ts m).collected chunks e).output.blockClosed i = true ↔
      Spec.Confirmed i (Spec.run v ts m (flatten chunks) e).items := by
  rw [Output.blockClosed, decide_eq_true_eq, (counts_exact v ts m chunks e).2.2.1]
  exact Spec.confirmed_iff ..

theorem blockClosed_closed (v : Vocab) (ts : Tools) (m : Mode)
    (chunks : List (Array TokenId)) (e : Option End) (i : Nat)
    (h : ((new v ts m).collected chunks e).output.blockClosed i = true) :
    ∃ c, ((new v ts m).collected chunks e).output.calls[i]? = some c ∧ c.closed = true := by
  obtain ⟨size, n, confirmed, le, rest⟩ := counts_exact v ts m chunks e
  rw [Output.blockClosed, decide_eq_true_eq, confirmed] at h
  have less := Nat.lt_of_lt_of_le h le
  have lt : i < ((new v ts m).collected chunks e).output.calls.size := by
    rw [size]
    rcases rest with h | h <;> omega
  have get := Array.getElem?_eq_getElem lt
  exact ⟨_, get, (slot_exact v ts m chunks e i _ get).2.1.mpr (n.symm ▸ less)⟩

end Parser
end Kimi
