import Glm53.Proof.Markers
import Glm53.Proof.Termination

/-! Exact timing of a completed invocation, observable from the public
status before a single token. Ending a turn has a separate contract. -/
namespace Glm53

/-- The only positions at which a dedicated end-call ID will close
a call. A name with no fields can start and finish in the same feed. -/
def Status.canClose (s : Status) : Bool :=
  !s.terminal && s.heldBytes == 0 &&
    (s.zone == .arguments || (s.zone == .name && !s.pending.isEmpty))

def Event.closedIndex : Event → Option Nat
  | .close i _ => some i
  | _ => none

namespace Machine

private def Report (n : Nat) (hit : Bool) (q : Packet) : Prop :=
  q.1.closed = n + hit.toNat ∧ q.2.filterMap Event.closedIndex = if hit then [n] else []

private theorem data_report (n : Nat) (c : Context) (f : Field) (s : String) :
    Report n false (data n c f s) := by
  cases f <;> simp only [data]
  all_goals repeat' split
  all_goals exact ⟨rfl,rfl⟩

private theorem value_report (n : Nat) (c : Context) (f : Field) :
    Report n false (endValue n c f) := by
  cases f <;> simp only [endValue]
  all_goals repeat' split
  all_goals exact ⟨rfl,rfl⟩

private theorem other (ts : Tools) (m : Machine) (g : Glyph) (ne : g ≠ .tag .endCall) :
    Report m.closed false (step ts m g) := by
  obtain ⟨n,m,_|e⟩ := m
  · cases g with
    | char x =>
      cases m <;> simp only [step,char,beginCall]
      all_goals repeat' split
      all_goals first | exact ⟨rfl,rfl⟩ | apply data_report
    | tag t =>
      cases t <;> try contradiction
      all_goals cases m <;> simp only [step,marker,beginCall,beginValue]
      all_goals repeat' split
      all_goals first | exact ⟨rfl,rfl⟩ | apply data_report | apply value_report
    | _ => exact ⟨rfl,rfl⟩
  · cases g <;> exact ⟨rfl,rfl⟩

private theorem others (ts : Tools) (m : Machine) (gs : List Glyph)
    (ne : Glyph.tag .endCall ∉ gs) : Report m.closed false (Kaze.Rule.trace (step ts) m gs) := by
  induction gs generalizing m with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have a := other ts m x (fun h => ne (by simp [h]))
    have b := ih (step ts m x).1 (fun h => ne (.tail x h))
    simp only [Report, Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] at a b
    simp [Kaze.Rule.trace,Report,a.1,a.2,b.1,b.2]

private theorem endCall (ts : Tools) (m : Machine) (b : Nat) :
    Report m.closed (m.mode.status m.closed m.halt b).canClose
      (step ts m (boundary b (.tag .endCall))) := by
  obtain ⟨n,m,_|e⟩ := m
  · cases b with
    | zero =>
      cases m with
      | name s =>
        cases h : s.isEmpty <;>
          simp only [step,boundary,marker,beginCall,h,Mode.status,Status.canClose,Mode.zone,
            Mode.pending,Option.isSome_none,beq_self_eq_true,↓reduceIte,Bool.false_eq_true] <;>
          exact ⟨rfl,rfl⟩
      | body ch => cases ch <;> exact ⟨rfl,rfl⟩
      | value => exact data_report ..
      | _ => exact ⟨rfl,rfl⟩
    | succ => exact ⟨rfl,rfl⟩
  · cases b <;> exact ⟨rfl,rfl⟩

end Machine

namespace Parser

private def pushClose (a : List Nat) (e : Event) := a ++ e.closedIndex.toList

private theorem closedLog (xs : List Event) (a : List Nat) :
    xs.foldl pushClose a = a ++ xs.filterMap Event.closedIndex := by
  induction xs generalizing a with
  | nil => simp
  | cons e xs ih => cases e <;> simp [ih,pushClose,Event.closedIndex,List.filterMap_cons]

private theorem close_wire (p : Parser) (i : TokenId) :
    Machine.Report p.status.closed (i == 154844 && p.status.canClose)
      (Kaze.Rule.trace (Machine.step p.tools) p.machine
        (Kaze.Rule.trace decode p.utf (Spec.piece p.vocab i)).2) := by
  by_cases eq : i = 154844
  · subst i
    have eq : Spec.piece p.vocab 154844 = [.ctrl (.tag .endCall)] := by
      simp only [Spec.piece,show ¬(154844 : Nat) < 154820 by decide,↓reduceIte]
      rfl
    rw [eq]
    simp only [Kaze.Rule.trace,decode,List.append_nil,beq_self_eq_true,Bool.true_and]
    exact Machine.endCall p.tools p.machine p.utf.size
  · simp only [beq_eq_false_iff_ne.mpr eq, Bool.false_and]
    apply Machine.others
    intro h
    have hh := (Spec.Source.piece_markers p.utf p.vocab i).subset
      (List.mem_filterMap.mpr ⟨.tag .endCall,h,rfl⟩)
    exact eq (List.mem_singleton.mp hh).symm

/-- For any token in any state, the public count and the actual close
events change immediately and exactly at the prescribed boundary. -/
theorem close_on_id (p : Parser) (i : TokenId) :
    let q := p.feed #[i]
    let hit := i == 154844 && p.status.canClose
    q.1.status.closed = p.status.closed + hit.toNat ∧
      q.2.toList.filterMap Event.closedIndex = if hit then [p.status.closed] else [] := by
  have ok : Compatible pushClose := by intro a r s t; cases r <;> simp [pushClose,Run.event,Event.closedIndex]
  have log := Batch.preserves pushClose ok [] (p.wire (Spec.piece p.vocab i)).2
  simp only [← Array.foldl_toList,closedLog,List.nil_append] at log
  simp only [feed,feed_wire p _ Batch.compatible,Spec.expand,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,log]
  exact close_wire p i

end Parser

/-- Predicted status when the application ends a live prefix. The first
terminal condition wins. No content or call is synthesized. -/
def Status.atEnd (s : Status) (r : End) : Status :=
  if s.terminal then s
  else
    let fault := if s.heldBytes > 0 then some Fault.incompleteUtf8
      else match s.zone with
        | .reasoning => some .incompleteReasoning
        | .content | .afterCall => none
        | _ => some .incompleteTool
    {s with terminal := true, reason := some r, fault}

namespace Parser

theorem finish_status (p : Parser) (r : End) :
    (p.finish r).1.status = p.status.atEnd r ∧ (p.finish r).2 = #[] := by
  obtain ⟨v,ts,u,⟨n,m,_|e⟩⟩ := p
  · cases m with
    | body ch => cases ch <;> exact ⟨rfl,rfl⟩
    | _ => exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

/-- A cutoff can change the end reason and diagnostic. In particular,
the full snapshot, including previews and every completion flag, survives. -/
theorem finish_snapshot (p : Parser) (xs : List (Array TokenId)) (r : End) :
    let live := p.collected xs none
    p.collected xs (some r) = {live with status := live.status.atEnd r} ∧
      (p.deliver xs (some r)).2 = (p.deliver xs none).2 := by
  have eq := p.deliver_append xs [] (some r)
  rw [List.append_nil] at eq
  have h := (p.deliver xs none).1.finish_status r
  simp only [collected,eq,deliver,h.1,h.2,Array.append_empty,and_self]

/-- Keeping a stop ID (even with garbage after it) agrees exactly with
stripping it and supplying the corresponding external end reason. -/
theorem retained_stop (p : Parser) (xs ys : List (Array TokenId)) (e : Option End)
    (i : TokenId) (r : End)
    (stop : (i = 154820 ∧ r = .eos) ∨ (i = 154827 ∧ r = .user) ∨
      (i = 154829 ∧ r = .observation)) :
    p.collected (xs ++ #[i] :: ys) e = p.collected xs (some r) ∧
    (p.deliver (xs ++ #[i] :: ys) e).2 = (p.deliver xs (some r)).2 := by
  have eq : ∀ q : Parser, q.feed #[i] = q.finish r := by
    intro q
    rcases stop with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  let q := (p.deliver xs none).1
  have a := (q.finish r).1.stopped_deliver (q.finish_terminal r) ys e
  have b := p.deliver_append xs [] (some r)
  rw [List.append_nil] at b
  simp only [collected,deliver_append,b,deliver,eq]
  simp only [q] at a
  rw [a.1,a.2,Array.append_empty]
  exact ⟨rfl,rfl⟩

end Parser
end Glm53
