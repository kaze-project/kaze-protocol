import Kimi.Proof.Publish
import Kimi.Proof.Termination

namespace Kimi
namespace Spec
open Kaze.Rule (trace trace_append)

theorem numbered_map (ts : Tools) (cs : List Request) (n : Nat) :
    (numbered n cs).mapIdx (fun i => closedCall ts (i+n)) =
      cs.mapIdx fun i c =>
        Call.mk (i+n) ⟨c.name, some (toString (i+n+1)), ts.contains c.name⟩
          c.arguments.text true c.arguments.problem := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    rw [numbered, List.mapIdx_cons, List.mapIdx_cons]
    simp only [show ∀ i, i + 1 + n = i + (n + 1) from fun _ => by omega, Nat.zero_add, ih]
    rfl

private theorem published (ts : Tools) (a : Assistant) (style : Style)
    (d : Derivation) (he : d.items = a.lines style ++ Reads.toolItems a.calls)
    (hl : d.ledger = (trace (emit ts) {} d.items).1) :
    (d.result ts).output = a.expected ts ∧ d.ledger.past.length = a.calls.length ∧
      d.ledger.active = none := by
  have e := Gives.message ts a style
  have hmap := numbered_map ts a.calls 0
  simp only [Nat.add_zero] at hmap
  simp only [Derivation.result, hl, he, e.1, e.2.1, e.2.2, Ledger.publish, Ledger.slots,
    hmap, Assistant.expected, numbered_length, and_self]

/-- Even without a stop token the complete message is observable. -/
theorem beforeEnd_result (ts : Tools) (a : Assistant) (style : Style) (h : a.Named) :
    (derive ts (a.mode style) (a.beforeEnd style)).result ts =
      ⟨a.expected ts, a.expectedStatus none⟩ := by
  obtain ⟨parts, hu, hr⟩ := Reads.beforeEnd a style h
  let d := derive ts (a.mode style) (a.beforeEnd style)
  have items : d.items = a.lines style ++ Reads.toolItems a.calls := by
    simp only [d, derive, hu, hr]
  have scan : d.scan = At .messageClosed := by simp only [d, derive, hu, hr]
  have pub := published ts a style d items rfl
  change d.result ts = _
  rw [Derivation.result, Result.mk.injEq]
  constructor
  · exact pub.1
  · change d.status = _
    rw [Derivation.status, scan, pub.2.1, pub.2.2]; rfl

private theorem stopped (x : Exit) (ps : List Part) :
    trace read (.stopped x) ps = (.stopped x, []) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [trace, read, ih]

theorem rendered (ts : Tools) (a : Assistant) (style : Style) (h : a.Named) (tail : List Octet) :
    (derive ts (a.mode style) (a.render style ++ tail)).result ts =
      ⟨a.expected ts, a.expectedStatus (some .eom)⟩ := by
  obtain ⟨parts, hu, hr⟩ := Reads.beforeEnd a style h
  let d := derive ts (a.mode style) (a.render style ++ tail)
  let exit : Exit := {zone := .messageClosed, reason := some .eom}
  have he : read (At .messageClosed) (.ctrl (.finish .eom)) = (.stopped exit, []) := rfl
  have hx : trace utf8 [] (a.render style ++ tail) =
      ((trace utf8 [] tail).1, parts ++ (.ctrl (.finish .eom) :: (trace utf8 [] tail).2)) := by
    rw [Assistant.render, List.append_assoc, trace_append, hu]
    rfl
  have hy : trace read (start (a.mode style)) (trace utf8 [] (a.render style ++ tail)).2 =
      (.stopped exit, a.lines style ++ Reads.toolItems a.calls) := by
    rw [hx]
    simp only [trace_append, hr, trace, he, stopped, List.append_nil]
  have items : d.items = a.lines style ++ Reads.toolItems a.calls := by
    simp only [d, derive, hy]
  have scan : d.scan = .stopped exit := by simp only [d, derive, hy]
  have pub := published ts a style d items rfl
  change d.result ts = _
  rw [Derivation.result, Result.mk.injEq]
  constructor
  · exact pub.1
  · change d.status = _
    rw [Derivation.status, scan, pub.2.1, pub.2.2]; rfl

end Spec

open Spec

/-- A rendered assistant message, with any BPE subdivision and any
subsequent input. No assumptions on the tool set, texts, key spellings,
number of calls, field types, validity of their values, or chunking. -/
theorem Parser.template_roundtrip (v : Vocab) (ts : Tools) (style : Style) (a : Assistant)
    (h : a.Named) (chunks : List (Array TokenId)) (ending : Option End)
    (tail : List Octet) (wire : expand v (flatten chunks) = a.render style ++ tail) :
    (new v ts (a.mode style)).collected chunks ending =
      ⟨a.expected ts, a.expectedStatus (some .eom)⟩ := by
  rw [collected_correct, Spec.run, wire, List.append_assoc, rendered ts a style h]

theorem Parser.template_before_end (v : Vocab) (ts : Tools) (style : Style) (a : Assistant)
    (h : a.Named) (chunks : List (Array TokenId))
    (wire : expand v (flatten chunks) = a.beforeEnd style) :
    (new v ts (a.mode style)).collected chunks none =
      ⟨a.expected ts, a.expectedStatus none⟩ := by
  rw [collected_correct, Spec.run, wire, terminate, List.append_nil, beforeEnd_result ts a style h]

theorem parse_template (v : Vocab) (ts : Tools) (style : Style) (a : Assistant)
    (h : a.Named) (ids : Array TokenId) (e : End)
    (wire : expand v ids.toList = a.render style) :
    parse v ts ids (a.mode style) e = ⟨a.expected ts, a.expectedStatus (some .eom)⟩ := by
  rw [parse_correct, Spec.run, wire, rendered ts a style h]

end Kimi
