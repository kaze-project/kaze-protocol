import Glimmer.Proof.Count

/-! An end-of-invoke is finer than an end-of-block. Count exactly the
invocations preceding the last ATEM block closer, on every finite prefix. -/
namespace Glimmer.Spec
open Kaze

def notBlock : Item → Bool
  | .endBlock => false
  | _ => true

/-- Compute from the item word alone. Ignore everything after its last
block closer, then count invoke closers in the part that remains. -/
def confirmed (xs : List Item) : Nat :=
  (xs.reverse.dropWhile notBlock).countP closes

private theorem invariant_one (ts : Tools) (w : Writer) (x : Item) (o : Output)
    (h : x ≠ .endBlock) :
    ((emit ts w x).2.foldl Output.add o).sealedCount = o.sealedCount := by
  cases w with
  | between =>
    cases x with
    | text ch => cases ch <;> rfl
    | endBlock => contradiction
    | _ => rfl
  | call _ _ _ _ f =>
    cases x with
    | text ch => cases ch <;> rfl
    | param => simp only [emit]; split <;> rfl
    | data =>
      cases f with
      | none => rfl
      | some =>
        simp only [emit, Field.events]
        split
        · rfl
        · split <;> rfl
    | endParam => cases f <;> rfl
    | _ => rfl

private theorem invariant_tail (ts : Tools) (w : Writer) (xs : List Item) (o : Output)
    (h : .endBlock ∉ xs) :
    ((Rule.trace (emit ts) w xs).2.foldl Output.add o).sealedCount = o.sealedCount := by
  induction xs generalizing w o with
  | nil => rfl
  | cons x xs ih =>
    have ne : x ≠ .endBlock := fun e => h (by rw [e]; exact .head _)
    have tail : .endBlock ∉ xs := fun e => h (.tail _ e)
    simp only [Rule.trace, List.foldl_append, ih _ _ tail, invariant_one _ _ _ _ ne]

private def Confirmed (ts : Tools) (xs : List Item) : Prop :=
  ((written ts xs).2.foldl Output.add {}).sealedCount = confirmed xs

private theorem later {ts : Tools} {xs : List Item} (p : Confirmed ts xs) (ys : List Item)
    (h : .endBlock ∉ ys) : Confirmed ts (xs ++ ys) := by
  have no : ∀ a ∈ ys.reverse, notBlock a = true := by
    intro a ha
    rw [List.mem_reverse] at ha
    cases a <;> first | rfl | contradiction
  unfold Confirmed written confirmed at *
  rw [List.reverse_append, List.dropWhile_append_of_pos no, Rule.trace_append]
  simp only [List.foldl_append, invariant_tail _ _ _ _ h, p]

private theorem sequence_confirmed (ts : Tools) {xs : List Item} (h : Sequence xs) :
    Confirmed ts xs := by
  induction h with
  | nil => rfl
  | text _ ih | tool _ ih => exact later ih _ (by simp)
  | call _ ih => exact later ih _ (by simp [invocation, List.mem_flatMap, Parameter.items])
  | @block xs h _ =>
    obtain ⟨r,e⟩ := (sequence_count ts h).ready
    have lt := (word_calls ts xs).seals
    rw [e] at lt
    change ((written ts xs).2.foldl Output.add {}).sealedCount ≤ xs.countP closes at lt
    unfold Confirmed written at *
    rw [Rule.trace_append]
    have neg : ¬notBlock .endBlock = true := by decide
    simp only [e, Rule.trace, emit, List.append_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Output.add, Nat.max_eq_right lt, confirmed, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.dropWhile_cons_of_neg neg,
      List.countP_cons, List.countP_reverse]
    simp [closes]

theorem prefix_confirmed (ts : Tools) {xs : List Item} {z : Slot} (h : Prefix z xs) :
    ((written ts xs).2.foldl Output.add {}).sealedCount = confirmed xs := by
  cases h with
  | outside h => exact sequence_confirmed ts h
  | params h =>
    exact later (sequence_confirmed ts h) _
      (by simp [openCall, List.mem_flatMap, Parameter.items])
  | raw h =>
    exact later (later (sequence_confirmed ts h) _
      (by simp [openCall, List.mem_flatMap, Parameter.items])) _ (by simp [openValue])

end Glimmer.Spec

namespace Glimmer

theorem Parser.blocks_exact (v : Vocab) (ts : Tools) (chunks : List (Array TokenId))
    (e : Option End) :
    ((new v ts).collected chunks e).output.sealedCount =
      Spec.confirmed (Spec.items v (flatten chunks) e) := by
  rw [collected_correct]
  exact Spec.prefix_confirmed ts (Spec.grammatical _)

theorem Output.Stable.clean {x y : Output} (s : x.Stable y) {i : Nat}
    (e : x.clean i = true) : y.clean i = true := by
  rw [Output.clean, Bool.and_eq_true] at e ⊢
  refine ⟨s.sealed e.1, ?_⟩
  have ok := e.2
  cases h : x.calls[i]? with
  | none => simp [h] at ok
  | some c =>
    simp only [h, Option.any_some, Bool.and_eq_true] at ok
    simp [s.frozen h ok.1, ok.1, ok.2]

end Glimmer

namespace Glimmer

private def Identified (o : Output) : Prop :=
  ∀ (i : Nat) (c : Call), o.calls[i]? = some c → c.issues.isEmpty = true →
    c.info.registered = true ∧ c.info.aligned = true

private theorem identified_add {o : Output} (ok : Identified o) (e : Event) :
    Identified (o.add e) := by
  intro i c pos good
  cases old : o.calls[i]? with
  | some a =>
    obtain ⟨b,here,s⟩ := (Output.Stable.add o e).calls i a old
    rw [pos] at here
    cases here
    rw [← s.info]
    apply ok i a old
    have h := s.issues.length_le
    rw [Array.isEmpty_iff_size_eq_zero] at good ⊢
    simp only [Array.length_toList] at h
    omega
  | none =>
    cases e with
    | start j info =>
      simp only [Output.add, Array.getElem?_push] at pos
      split at pos
      · cases pos
        cases hr : info.registered <;> cases ha : info.aligned <;>
          simp [Call.beginCall, hr, ha] at good ⊢
      · rw [old] at pos; contradiction
    | text ch => cases ch <;> simp [Output.add, Output.addText, old] at pos
    | «seal» => simp [Output.add, old] at pos
    | _ => simp [Output.add, Array.getElem?_modify, old] at pos

private theorem identified (es : List Event) (o : Output) (h : Identified o) :
    Identified (es.foldl Output.add o) := by
  induction es generalizing o with
  | nil => exact h
  | cons x xs ih => exact ih _ (identified_add h x)

/-- These positive facts are safe to use when deciding which calls to send
on to full schema validation. No assumption is made about other calls,
later syntax errors, or a successful end of the whole turn. -/
theorem Parser.clean_sound (v : Vocab) (ts : Tools) (chunks : List (Array TokenId))
    (e : Option End) (i : Nat) (h : ((new v ts).collected chunks e).output.clean i = true) :
    let r := (new v ts).collected chunks e
    ∃ c : Call, r.output.calls[i]? = some c ∧ c.index = i ∧ c.complete = true ∧
      i < Spec.confirmed (Spec.items v (flatten chunks) e) ∧
      (Tools.lookup ts c.info.name).isSome = true ∧ c.info.aligned = true ∧
      c.issues = #[] ∧ JsonText.classify c.arguments = some .object := by
  let o := ((new v ts).collected chunks e).output
  have ok : Identified o := by
    unfold o
    rw [collected_correct]
    exact identified _ {} (by simp [Identified])
  change o.clean i = true at h
  rw [Output.clean, Bool.and_eq_true] at h
  have good := h.2
  cases pos : o.calls[i]? with
  | none => simp [pos] at good
  | some c =>
    simp only [pos, Option.any_some, Bool.and_eq_true] at good
    have pair := ok i c pos good.2
    have sound := complete_sound v ts chunks e pos good.1
    have idx := ((calls_correct v ts chunks e).1.index _ _ pos).1
    have known : (Tools.lookup ts c.info.name).isSome = true := by
      obtain ⟨_,_,n,r,_,_,_,he,_⟩ := sound.1
      rw [he] at pair ⊢
      exact pair.1
    refine ⟨c,pos,idx,good.1,?_,known,pair.2,Array.isEmpty_iff.mp good.2,sound.2⟩
    rw [← blocks_exact v ts]
    exact of_decide_eq_true h.1

end Glimmer
