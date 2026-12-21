import Kimi.Proof.Decode
import Kimi.Proof.Stability

namespace Kimi
namespace Spec

/-- A closed call in its original position, with its whole field list or
its raw block. Neither event deltas nor the implementation appear here. -/
def Witness (ts : Tools) (l : Ledger) (i : Nat) (c : Call) : Prop :=
  ∃ a, l.past[i]? = some a ∧ c = closedCall ts i a ∧ a.body.Valid

theorem Ledger.slots_length (l : Ledger) (ts : Tools) :
    (l.slots ts).size = l.past.length + l.active.toList.length := by
  unfold slots; cases l.active <;> simp

theorem Ledger.slot_at (l : Ledger) (ts : Tools) (i : Nat) :
    (l.slots ts)[i]? =
    if i = l.past.length then l.active.map (openCall ts i)
    else l.past[i]?.map (closedCall ts i) := by
  unfold slots
  cases l.active <;> dsimp only <;> try rw [Array.getElem?_push]
  all_goals by_cases h : i = l.past.length <;> simp [h, List.getElem?_mapIdx]

theorem Ledger.slot_closed (l : Ledger) (ts : Tools) (i : Nat) (c : Call)
    (atSlot : (l.slots ts)[i]? = some c) :
    c.index = i ∧ (c.closed = true ↔ i < l.past.length) ∧
      (c.info.registered = true ↔ c.info.name ∈ ts) := by
  rw [slot_at] at atSlot
  split at atSlot
  · next e =>
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp atSlot
    simp [e, openCall, Invocation.info]
  · obtain ⟨a, slot, rfl⟩ := Option.map_eq_some_iff.mp atSlot
    have lt := (List.getElem?_eq_some_iff.mp slot).choose
    simp [closedCall, Invocation.info, lt]

theorem Ledger.complete_iff (l : Ledger) (ts : Tools) (i : Nat) (c : Call) :
    (l.slots ts)[i]? = some c ∧ c.complete = true ↔ Witness ts l i c := by
  constructor
  · rintro ⟨h, ok⟩
    have hc := ((slot_closed l ts i c h).2.1.mp (by
      simp only [Call.complete, Bool.and_eq_true] at ok; exact ok.1))
    rw [slot_at, ite_eq_right (Nat.ne_of_lt hc)] at h
    obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨a, e, rfl, a.body.valid_iff.mp (by simpa [Call.complete, closedCall] using ok)⟩
  · rintro ⟨a, e, rfl, good⟩
    have lt := (List.getElem?_eq_some_iff.mp e).choose
    rw [slot_at, ite_eq_right (Nat.ne_of_lt lt), e]
    simp [Call.complete, closedCall, a.body.valid_iff.mpr good]

end Spec

namespace Parser

theorem snapshot_exact (v : Vocab) (ts : Tools) (m : Mode)
    (xs : List (Array TokenId)) (e : Option End) :
    let d := Spec.run v ts m (flatten xs) e
    let r := (new v ts m).collected xs e
    r.output.reasoning = Spec.projection .reasoning d.items ∧
    r.output.content = Spec.projection .response d.items ∧
    r.output.calls = d.ledger.slots ts ∧ r.output.sealedCount = d.ledger.sealedCount ∧
    r.status.closed = d.ledger.past.length ∧
    r.status.current = d.ledger.active.map (fun _ => d.ledger.past.length) := by
  simp only [collected_correct, Spec.Derivation.result, Spec.Ledger.publish,
    Spec.Derivation.status, and_self]

theorem slot_exact (v : Vocab) (ts : Tools) (m : Mode) (xs : List (Array TokenId))
    (e : Option End) (i : Nat) (c : Call)
    (h : ((new v ts m).collected xs e).output.calls[i]? = some c) :
    c.index = i ∧ (c.closed = true ↔ i < ((new v ts m).collected xs e).status.closed) ∧
      (c.info.registered = true ↔ c.info.name ∈ ts) := by
  rw [collected_correct] at h ⊢
  exact Spec.Ledger.slot_closed (Spec.run v ts m (flatten xs) e).ledger ts i c h

theorem complete_iff (v : Vocab) (ts : Tools) (m : Mode) (xs : List (Array TokenId))
    (e : Option End) (i : Nat) (c : Call) :
    ((new v ts m).collected xs e).output.calls[i]? = some c ∧ c.complete = true ↔
    Spec.Witness ts (Spec.run v ts m (flatten xs) e).ledger i c := by
  rw [collected_correct]
  exact Spec.Ledger.complete_iff ..

theorem candidate_iff (v : Vocab) (ts : Tools) (m : Mode) (xs : List (Array TokenId))
    (e : Option End) (i : Nat) (c : Call) :
    ((new v ts m).collected xs e).output.calls[i]? = some c ∧ c.candidate = true ↔
    Spec.Witness ts (Spec.run v ts m (flatten xs) e).ledger i c ∧
      c.info.name ∈ ts ∧ c.info.wireIndex = some (toString (i + 1)) := by
  rw [← complete_iff]
  simp only [Call.candidate, Call.indexMatches, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h, ⟨hc, reg⟩, ix⟩
    have slot := slot_exact v ts m xs e i c h
    exact ⟨⟨h, hc⟩, slot.2.2.mp reg, slot.1 ▸ ix⟩
  · rintro ⟨⟨h, hc⟩, reg, ix⟩
    have slot := slot_exact v ts m xs e i c h
    exact ⟨h, ⟨hc, slot.2.2.mpr reg⟩, by rw [slot.1, ix]⟩

theorem complete_decodes (v : Vocab) (ts : Tools) (m : Mode) (xs : List (Array TokenId))
    (e : Option End) (i : Nat) (c : Call)
    (slot : ((new v ts m).collected xs e).output.calls[i]? = some c) (ok : c.complete = true) :
    Glimmer.JsonText.classify c.arguments = some .object ∧
      ∃ ps, Glimmer.Json.parse c.arguments = .ok (.obj ps) := by
  obtain ⟨a, _, rfl, valid⟩ := (complete_iff v ts m xs e i c).mp ⟨slot, ok⟩
  exact ⟨Spec.Args.object valid, Spec.Args.decodes valid⟩

end Parser
end Kimi
