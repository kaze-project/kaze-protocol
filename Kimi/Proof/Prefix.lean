import Kimi.Proof.Template

/-! Intermediate delivery guarantees stated directly against a message
and its wire rendering. They need no tokenizer inverse or assumptions
that the rest of the template will actually arrive. -/
namespace Kimi
open Spec
open Kaze.Rule (trace)

/-- A prefix may end inside a scalar, delimiter, name, escape, or argument.
It only needs to match the start of the rendering at the byte/control level.
No retokenization of the unseen remainder is required. -/
theorem Parser.template_prefix (v : Vocab) (ts : Tools) (style : Style) (a : Assistant)
    (h : a.Named) (chunks : List (Array TokenId)) (e : Option End)
    (wire : expand v (flatten chunks) <+: a.render style) :
    ((new v ts (a.mode style)).collected chunks e).output.Stable (a.expected ts) := by
  have last := rendered ts a style h []
  rw [List.append_nil] at last
  have same : ((new v ts (a.mode style)).collected chunks e).output =
      ((new v ts (a.mode style)).collected chunks none).output := by
    cases e with
    | none => rfl
    | some r => exact end_output ..
  rw [same, collected_correct, run, terminate, List.append_nil,
    ← show ((derive ts (a.mode style) (a.render style)).result ts).output = a.expected ts
       from congrArg Result.output last, ← derive_result, ← derive_result]
  obtain ⟨es, eq⟩ := wire_log_prefix ts (a.mode style) wire
  rw [← eq, List.foldl_append]
  exact Output.Stable.fold ..

namespace Spec.Assistant

/-- The prefix just after any number of calls in an as yet unsealed block.
For an empty list this stops immediately after the opening tools tag. -/
def throughCalls (a : Assistant) (style : Style) :=
  a.channels style ++ opening "tools" ++ requests 0 a.calls

def afterCalls (a : Assistant) := Zone.tools (!a.calls.isEmpty)

def unsealed (a : Assistant) (ts : Tools) : Output := {a.expected ts with sealedCount := 0}

def callsStatus (a : Assistant) : Status :=
  {zone := a.afterCalls, terminal := false, closed := a.calls.length, current := none}

theorem calls_read (a : Assistant) (style : Style) (h : a.Named) :
    Reads (start (a.mode style)) (a.throughCalls style) (At a.afterCalls)
      (a.lines style ++ (numbered 0 a.calls).flatMap invocation) := by
  have tools := Reads.openTag .afterResponse "tools" (.tools false) [] (by simp) rfl
  have e := ((Reads.channels a style).append tools).append (Reads.calls 0 false a.calls h)
  have hz : a.afterCalls = .tools (if a.calls.isEmpty then false else true) := by
    unfold afterCalls; cases a.calls.isEmpty <;> rfl
  rw [hz]
  simpa [throughCalls] using e

theorem calls_given (ts : Tools) (a : Assistant) (style : Style) :
    Gives ts {} (a.lines style ++ (numbered 0 a.calls).flatMap invocation)
        {past := numbered 0 a.calls} (a.reasoning.getD "") a.content := by
  simpa using (Gives.lines {} a style).append (Gives.calls [] (numbered 0 a.calls))

theorem ready (ts : Tools) (a : Assistant) (style : Style) (h : a.Named) :
    (derive ts (a.mode style) (a.throughCalls style)).result ts =
      ⟨a.unsealed ts, a.callsStatus⟩ := by
  obtain ⟨parts, hu, hr⟩ := calls_read a style h
  have publish := calls_given ts a style
  have slots := numbered_map ts a.calls 0
  simp only [Nat.add_zero] at slots
  simp only [derive, hu, hr, Derivation.result, publish.1, publish.2.1, publish.2.2,
    Ledger.publish, Ledger.slots, unsealed, expected, slots, Derivation.status, numbered_length,
    callsStatus, At, Scan.position, Scan.terminal, afterCalls]
  rfl

def nextCall (a : Assistant) (style : Style) (name : String) :=
  a.throughCalls style ++ opening (callHeader name (toString (a.calls.length + 1)))

def withNext (a : Assistant) (ts : Tools) (name : String) : Output :=
  let slot : Call := {
    index := a.calls.length
    info := ⟨name, some (toString (a.calls.length + 1)), ts.contains name⟩}
  {a.unsealed ts with calls := (a.unsealed ts).calls.push slot}

def nextStatus (a : Assistant) : Status :=
  {a.callsStatus with zone := .call .empty, current := some a.calls.length}

theorem next_ready (ts : Tools) (a : Assistant) (style : Style) (h : a.Named)
    (name : String) (hn : name ≠ "") :
    (derive ts (a.mode style) (a.nextCall style name)).result ts =
      ⟨a.withNext ts name, a.nextStatus⟩ := by
  let ix := toString (a.calls.length + 1)
  have openCall : Reads (At a.afterCalls) (opening (callHeader name ix)) (At (.call .empty))
      [.beginCall name (some ix)] := by
    apply Reads.openTag _ _ _ _ (by simp [afterCalls])
    simp [afterCalls, Grammar.tag, call_ok _ _ hn]
  have action : Gives ts {past := numbered 0 a.calls} [.beginCall name (some ix)]
      {past := numbered 0 a.calls, active := some ⟨name, some ix, .fields []⟩} "" "" :=
    ⟨rfl, rfl, rfl⟩
  obtain ⟨parts, hu, hr⟩ := (calls_read a style h).append openCall
  have publish := (calls_given ts a style).append action
  have slots := numbered_map ts a.calls 0
  simp only [Nat.add_zero] at slots
  simp only [nextCall, ← show ix = toString (a.calls.length + 1) from rfl, derive, hu, hr,
    Derivation.result, publish.1, publish.2.1, publish.2.2, Ledger.publish, Ledger.slots, slots,
    unsealed, expected, Derivation.status, numbered_length, withNext, nextStatus, callsStatus,
    At, Scan.position, Scan.terminal, String.append_empty]
  rfl

end Spec.Assistant

/-- All prior calls, including their validation decisions, are available on
the last SEP of each call close. The tools block can still be incomplete. -/
theorem Parser.calls_ready (v : Vocab) (ts : Tools) (style : Style) (a : Assistant)
    (h : a.Named) (chunks : List (Array TokenId))
    (wire : expand v (flatten chunks) = a.throughCalls style) :
    (new v ts (a.mode style)).collected chunks none = ⟨a.unsealed ts, a.callsStatus⟩ := by
  rw [collected_correct, run, wire, terminate, List.append_nil, Assistant.ready ts a style h]

/-- The name and a fresh stable slot appear on the SEP of the call header,
before even the first argument arrives. -/
theorem Parser.name_ready (v : Vocab) (ts : Tools) (style : Style) (a : Assistant)
    (h : a.Named) (name : String) (hn : name ≠ "") (chunks : List (Array TokenId))
    (wire : expand v (flatten chunks) = a.nextCall style name) :
    (new v ts (a.mode style)).collected chunks none =
      ⟨a.withNext ts name, a.nextStatus⟩ := by
  rw [collected_correct, run, wire, terminate, List.append_nil,
    Assistant.next_ready ts a style h name hn]

end Kimi
