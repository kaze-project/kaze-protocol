import Glimmer.Proof.Stability
import Glimmer.Proof.Arguments
import Glimmer.Proof.Shape
import Glimmer.Proof.Object

/-!
Decompose every completed call in an arbitrary execution, including an
execution that later failed or was truncated. Recover a whole invocation
from the item word, and identify the actual returned argument object with
the independent list-of-parameters semantics.
-/
namespace Glimmer.Spec
open Kaze

def written (ts : Tools) (xs : List Item) := Rule.trace (emit ts) writerStart xs

def items (v : Vocab) (ids : List TokenId) (e : Option End) : List Item :=
  let cs := Rule.trace utf8 [] (expand v ids ++ terminate e)
  (Rule.trace read start cs.2).2

/-- Evidence that an observed call is backed by a closed ATEM production at
the correct offset in the item word. -/
def Witness (ts : Tools) (xs : List Item) (n : Nat) (info : CallInfo) (args : String) : Prop :=
  ∃ before after name r ps,
    xs = before ++ invocation name ps ++ after ∧
    (written ts before).1 = .between n r ∧
    info = Tools.describe ts r name ∧
    args = objectText (schemaOf ts info.name) ps

theorem word_calls (ts : Tools) (xs : List Item) :
    let y := written ts xs
    CallsMatch y.2 (y.2.foldl Output.add {}) y.1.closed y.1.active := by
  have h := trace_calls ts writerStart xs [] {} CallsMatch.initial
  simp only [List.nil_append] at h
  exact h

private def Backed (ts : Tools) (xs : List Item) (i : Nat) : Prop :=
  ∃ c, ((written ts xs).2.foldl Output.add {}).calls[i]? = some c ∧ c.complete = true ∧
    Witness ts xs i c.info c.arguments

private theorem later {ts : Tools} {xs : List Item} {i : Nat} (h : Backed ts xs i)
    (more : List Item) : Backed ts (xs ++ more) i := by
  obtain ⟨c, pos, done, pre, post, name, r, ps, eq, w, hi, ha⟩ := h
  have stable := Output.Stable.of_prefix {} (Rule.trace_prefix (emit ts) writerStart xs more)
  exact ⟨c, stable.frozen pos done, done, pre, post ++ more, name, r, ps,
    by rw [eq, List.append_assoc], w, hi, ha⟩

theorem after_invoke_exact (ts : Tools) (xs : List Item) (n : Nat) (r name : String)
    (ps : List Parameter) (hw : (written ts xs).1 = .between n r) :
    (written ts (xs ++ invocation name ps)).1 = .between (n+1) r ∧
      ∃ c, ((written ts (xs ++ invocation name ps)).2.foldl Output.add {}).calls[n]? = some c ∧
        c.complete = true ∧ c.info = Tools.describe ts r name ∧
        c.arguments = objectText (schemaOf ts c.info.name) ps := by
  let more := invocation name ps
  let tail := Rule.trace (emit ts) (.between n r) more
  let before := (written ts xs).2
  let info := Tools.describe ts r name
  have ht := invocation_exact ts n r name ps
  have eq : written ts (xs ++ more) = (Writer.between (n+1) r, before ++ tail.2) := by
    unfold written at *
    rw [Rule.trace_append]
    simp only [hw, more, ht.1]
    rfl
  have ho := word_calls ts xs
  have hm := word_calls ts (xs ++ more)
  dsimp only at ho hm
  rw [hw] at ho
  rw [eq] at hm
  have firstSize : (before.foldl Output.add {}).calls.size = n := ho.size
  have noneAt : (before.foldl Output.add {}).calls[n]? = none :=
    Array.getElem?_eq_none (by omega)
  have lastSize : ((before ++ tail.2).foldl Output.add {}).calls.size = n+1 := hm.size
  let out := (before ++ tail.2).foldl Output.add {}
  have lt : n < out.calls.size := by unfold out; omega
  let c := out.calls[n]
  have atN : out.calls[n]? = some c := by simp [c, lt]
  have nameAt : c.info = info := by
    have hn : (before.foldl Output.add {}).calls[n]?.map Call.info =
        before.findSome? (Event.declares n) := ho.first n
    rw [noneAt] at hn
    have hn' : out.calls[n]?.map Call.info =
        (before ++ tail.2).findSome? (Event.declares n) := hm.first n
    rw [atN, List.findSome?_append, ← hn] at hn'
    obtain ⟨rest, he⟩ := List.head?_eq_some_iff.mp ht.2.1
    have head : tail.2 = Event.start n info :: rest := he
    simpa [head, Event.declares, List.findSome?_cons] using hn'
  have argsAt : c.arguments = objectText (schemaOf ts info.name) ps := by
    have a : ((before.foldl Output.add {}).calls[n]?.map Call.arguments).getD "" =
        Event.fragments n before := ho.fragments n
    have b : (out.calls[n]?.map Call.arguments).getD "" =
        Event.fragments n (before ++ tail.2) := hm.fragments n
    rw [atN, Event.fragments_append, ← a, noneAt] at b
    have last : Event.fragments n tail.2 = objectText (schemaOf ts info.name) ps := ht.2.2
    simpa [last] using b
  refine ⟨congrArg Prod.fst eq, c, ?_, ?_, nameAt, ?_⟩
  · rw [show written ts (xs ++ invocation name ps) = _ from eq]; exact atN
  · exact (hm.index n c atN).2.mpr (Nat.lt_succ_self n)
  · rw [nameAt]; exact argsAt

private theorem sequence_backed (ts : Tools) (xs : List Item) (h : Sequence xs) :
    ∃ n r, (written ts xs).1 = .between n r ∧ ∀ i, i < n → Backed ts xs i := by
  induction h with
  | nil => exact ⟨0, "", rfl, by simp⟩
  | @text xs ch s _ ih =>
    obtain ⟨n,r,w,ok⟩ := ih
    refine ⟨n,r,?_,fun i hi => later (ok i hi) _⟩
    unfold written at *
    rw [Rule.trace_append]
    simp [w, Rule.trace, emit]
  | @tool xs name _ ih =>
    obtain ⟨n,r,w,ok⟩ := ih
    refine ⟨n,name,?_,fun i hi => later (ok i hi) _⟩
    unfold written at *
    rw [Rule.trace_append]
    simp [w, Rule.trace, emit]
  | @block xs _ ih =>
    obtain ⟨n,r,w,ok⟩ := ih
    refine ⟨n,r,?_,fun i hi => later (ok i hi) _⟩
    unfold written at *
    rw [Rule.trace_append]
    simp [w, Rule.trace, emit]
  | @call xs name ps _ ih =>
    obtain ⟨n,r,w,ok⟩ := ih
    have t := after_invoke_exact ts xs n r name ps w
    refine ⟨n+1,r,t.1,?_⟩
    intro i hi
    by_cases eq : i = n
    · subst i
      obtain ⟨c,pos,done,info,args⟩ := t.2
      exact ⟨c,pos,done,xs,[],name,r,ps,by simp,w,info,args⟩
    · exact later (ok i (by omega)) _

private theorem no_end (ts : Tools) (w : Writer) (xs : List Item) (h : Item.endInvoke ∉ xs) :
    (Rule.trace (emit ts) w xs).1.closed = w.closed := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    have nh : Item.endInvoke ∉ xs := fun e => h (.tail _ e)
    simp only [Rule.trace, ih _ nh]
    cases w with
    | between => cases x <;> rfl
    | call n r root keys f =>
      cases x with
      | param => simp only [emit]; split <;> rfl
      | data | endParam => cases f <;> rfl
      | endInvoke => exact False.elim (h (.head _))
      | _ => rfl

private theorem partial_tail (ts : Tools) (xs tail : List Item) (h : Sequence xs)
    (ht : Item.endInvoke ∉ tail) (i : Nat) (hi : i < (written ts (xs ++ tail)).1.closed) :
    Backed ts (xs ++ tail) i := by
  obtain ⟨n,r,w,ok⟩ := sequence_backed ts xs h
  unfold written at hi w
  rw [Rule.trace_append] at hi
  simp only [w] at hi
  rw [no_end _ _ _ ht] at hi
  exact later (ok i hi) _

private theorem no_end_open (name : String) (ps : List Parameter) :
    Item.endInvoke ∉ openCall name ps := by
  simp [openCall, List.mem_flatMap, Parameter.items]

private theorem prefix_backed (ts : Tools) {z : Slot} {xs : List Item} (h : Prefix z xs)
    (i : Nat) (hi : i < (written ts xs).1.closed) : Backed ts xs i := by
  cases h with
  | outside h =>
    obtain ⟨n,r,w,ok⟩ := sequence_backed ts _ h
    rw [w] at hi
    exact ok i hi
  | params h => exact partial_tail ts _ _ h (no_end_open _ _) i hi
  | @raw ys name ps k chunks h =>
    rw [List.append_assoc] at hi ⊢
    exact partial_tail ts _ _ h (by simp [no_end_open, openValue]) i hi

theorem complete_witness (v : Vocab) (ts : Tools) (ids : List TokenId) (e : Option End)
    {i : Nat} {c : Call} (h : (run v ts ids e).result.output.calls[i]? = some c)
    (hc : c.complete = true) : Witness ts (items v ids e) i c.info c.arguments := by
  have inRange := ((word_calls ts (items v ids e)).index i c h).2.mp hc
  have ok : Prefix _ (items v ids e) := grammatical _
  obtain ⟨d, hd, _, w⟩ := prefix_backed ts ok i inRange
  change ((written ts (items v ids e)).2.foldl Output.add {}).calls[i]? = some c at h
  rw [h] at hd
  cases hd
  exact w

end Glimmer.Spec

namespace Glimmer.Parser

/-- Any call reported as complete by the public API has a corresponding whole
invoke in the spec. No well-formedness assumption on the rest of the turn. -/
theorem complete_sound (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : Option End)
    {i : Nat} {c : Call} (h : ((new v ts).collected chunks e).output.calls[i]? = some c)
    (hc : c.complete = true) :
    Spec.Witness ts (Spec.items v (flatten chunks) e) i c.info c.arguments ∧
    JsonText.classify c.arguments = some .object := by
  rw [collected_correct] at h
  have w := Spec.complete_witness v ts _ e h hc
  refine ⟨w, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, ha⟩ := w
  rw [ha, Spec.object_valid]

end Glimmer.Parser
