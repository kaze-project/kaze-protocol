import Glimmer.Proof.Complete

namespace Glimmer.Spec
open Kaze

def closes : Item → Bool
  | .endInvoke => true
  | _ => false

def opens : Item → Bool
  | .invoke _ => true
  | _ => false

def Slot.active : Slot → Bool
  | .outside => false
  | _ => true

/-- Both directions of the completion test, independent of the output
accumulator. There is one and only one close per finished invocation. -/
structure Count (ts : Tools) (xs : List Item) (z : Slot) : Prop where
  closed : (written ts xs).1.closed = xs.countP closes
  active : (written ts xs).1.active = z.active
  started : xs.countP opens = xs.countP closes + z.active.toNat

private def neutral (xs : List Item) : Prop :=
  ∀ x, x ∈ xs → closes x = false ∧ opens x = false

private theorem neutral_params (ps : List Parameter) : neutral (ps.flatMap Parameter.items) := by
  intro x h
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp h
  simp [Parameter.items, List.mem_map] at hp
  rcases hp with h | ⟨s, _, h⟩ | h <;> subst x <;> exact ⟨rfl,rfl⟩

private theorem neutral_value (k : String) (chunks : List String) : neutral (openValue k chunks) := by
  intro x h
  simp [openValue, List.mem_map] at h
  rcases h with h | ⟨s, _, h⟩ <;> subst x <;> exact ⟨rfl,rfl⟩

private theorem neutral_emit (ts : Tools) (w : Writer) (xs : List Item) (h : neutral xs) :
    (Rule.trace (emit ts) w xs).1.closed = w.closed ∧
    (Rule.trace (emit ts) w xs).1.active = w.active := by
  induction xs generalizing w with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have e := ih (emit ts w x).1 (fun y hy => h y (.tail x hy))
    have hx := h x (.head _)
    simp only [Rule.trace, e.1, e.2]
    cases w with
    | between => cases x <;> first | exact ⟨rfl,rfl⟩ | simp [opens] at hx
    | call n r root ks f =>
      cases x with
      | param => simp only [emit]; split <;> exact ⟨rfl,rfl⟩
      | endInvoke => contradiction
      | data | endParam => cases f <;> exact ⟨rfl,rfl⟩
      | _ => exact ⟨rfl,rfl⟩

private theorem neutral_count {ps : List Item} (h : neutral ps) :
    ps.countP closes = 0 ∧ ps.countP opens = 0 := by
  constructor <;> apply List.countP_eq_zero.mpr <;> intro x hx
  · simp [(h x hx).1]
  · simp [(h x hx).2]

private theorem Count.more {ts : Tools} {xs extra : List Item} {z : Slot}
    (c : Count ts xs z) (h : neutral extra) : Count ts (xs ++ extra) z := by
  have he := neutral_emit ts (written ts xs).1 extra h
  have hq := neutral_count h
  have hw : (written ts (xs ++ extra)).1 =
      (Rule.trace (emit ts) (written ts xs).1 extra).1 := by
    unfold written; rw [Rule.trace_append]
  constructor <;> simp [hw, he.1, he.2, c.closed, c.active, c.started, hq.1, hq.2]

theorem Count.ready {ts : Tools} {xs : List Item} (c : Count ts xs .outside) :
    ∃ r, (written ts xs).1 = .between (xs.countP closes) r := by
  rw [← c.closed]
  have e := c.active
  cases h : (written ts xs).1 with
  | between _ r => exact ⟨r, rfl⟩
  | call => rw [h] at e; contradiction

theorem sequence_count (ts : Tools) {xs : List Item} (h : Sequence xs) : Count ts xs .outside := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | text _ ih | tool _ ih | block _ ih =>
    apply ih.more; intro x hx; simp at hx; subst x; exact ⟨rfl,rfl⟩
  | @call xs name ps _ ih =>
    obtain ⟨r, hr⟩ := ih.ready
    have hw : (written ts (xs ++ invocation name ps)).1 =
        .between (xs.countP closes + 1) r := by
      unfold written at *
      rw [Rule.trace_append]
      simp only [hr, (invocation_exact ts (xs.countP closes) r name ps).1]
    have e := neutral_count (neutral_params ps)
    constructor <;> (try rw [hw]) <;> simp [ ih.started, invocation, List.countP_cons, e.1, e.2,
      closes, opens, Writer.closed, Writer.active, Slot.active]

private theorem open_count (ts : Tools) {xs : List Item} (h : Sequence xs)
    (name : String) (ps : List Parameter) : Count ts (xs ++ openCall name ps) .params := by
  have ih := sequence_count ts h
  obtain ⟨r, hr⟩ := ih.ready
  have hw : (written ts (xs ++ [.invoke name])).1 =
      .call (xs.countP closes) r (schemaOf ts (Tools.describe ts r name).name) [] none := by
    unfold written at *
    rw [Rule.trace_append]; simp [hr, Rule.trace, emit]
  rw [show xs ++ openCall name ps = (xs ++ [.invoke name]) ++ ps.flatMap Parameter.items by
        simp [openCall]]
  apply Count.more _ (neutral_params _)
  constructor <;> simp [hw, ih.started, List.countP_cons, closes, opens, Writer.closed,
    Writer.active, Slot.active]

theorem prefix_count (ts : Tools) {xs : List Item} {z : Slot} (h : Prefix z xs) : Count ts xs z := by
  cases h with
  | outside h => exact sequence_count _ h
  | params h => exact open_count _ h _ _
  | @raw ys name ps k chunks h =>
    have a := (open_count ts h name ps).more (neutral_value k chunks)
    exact ⟨a.closed,a.active,a.started⟩

theorem derive_count (ts : Tools) (cs : List Octet) :
    let d := derive ts cs
    let is := (Rule.trace read start (Rule.trace utf8 [] cs).2).2
    d.status.closed = is.countP closes ∧
    d.status.current.isSome = (slot d.status.zone).active ∧
    d.result.output.calls.size = is.countP opens := by
  have proj (d : Derivation) :
      d.status.closed = d.writer.closed ∧ d.status.current.isSome = d.writer.active ∧
      slot d.status.zone = d.scan.slot := by
    cases d with
    | mk _ s w _ => cases s <;> cases w <;> exact ⟨rfl, rfl, rfl⟩
  let scan := Rule.trace read start (Rule.trace utf8 [] cs).2
  have h := prefix_count ts (grammatical (Rule.trace utf8 [] cs).2)
  dsimp only
  rw [(proj _).1, (proj _).2.1, (proj _).2.2]
  refine ⟨h.closed, h.active, ?_⟩
  have ledger := trace_calls ts writerStart scan.2 [] {} CallsMatch.initial
  change ((written ts scan.2).2.foldl Output.add {}).calls.size = scan.2.countP opens
  rw [h.started]
  exact ledger.size.trans (congrArg₂' h.closed h.active)
where
  congrArg₂' {i j : Nat} {b c : Bool} (a : i = j) (e : b = c) :
      i + b.toNat = j + c.toNat := by rw [a,e]

end Glimmer.Spec

namespace Glimmer.Parser

theorem counts_exact (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : Option End) :
    let r := (new v ts).collected chunks e
    let is := Spec.items v (flatten chunks) e
    r.status.closed = is.countP Spec.closes ∧
    r.status.current.isSome = (Spec.slot r.status.zone).active ∧
    r.output.calls.size = is.countP Spec.opens := by
  rw [collected_correct]
  exact Spec.derive_count ts _

end Glimmer.Parser
