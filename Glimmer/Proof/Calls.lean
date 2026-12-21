import Glimmer.Proof.Streaming

/-!
The summary can be inspected by index. Relate each slot to the first
declaration and the concatenation of exactly its own fragments. This proof
does not assume the model followed the grammar.
-/
namespace Glimmer
open Kaze

def Event.declares (i : Nat) : Event → Option CallInfo
  | .start j c => if i = j then some c else none
  | _ => none

def Event.fragments (i : Nat) (es : List Event) : String :=
  String.join (es.map (Event.argumentAt i))

theorem Event.fragments_append (i : Nat) (es fs : List Event) :
    fragments i (es ++ fs) = fragments i es ++ fragments i fs := by
  simp [fragments, String.join_append]

@[simp] theorem Event.fragments_single (i : Nat) (e : Event) :
    fragments i [e] = e.argumentAt i := by
  simp [fragments, String.join_cons, String.join_nil]

@[simp] theorem Event.fragments_nil (i : Nat) : fragments i [] = "" := by
  simp [fragments, String.join_nil]

/-- Exactly n closed invocations in order, optionally followed by the
single open one. The block confirmation never exceeds the closure count. -/
structure CallsMatch (es : List Event) (o : Output) (n : Nat) (active : Bool) : Prop where
  size : o.calls.size = n + active.toNat
  seals : o.sealedCount ≤ n
  index : ∀ (i : Nat) (c : Call), o.calls[i]? = some c →
    c.index = i ∧ (c.complete = true ↔ i < n)
  first : ∀ i : Nat, o.calls[i]?.map Call.info = es.findSome? (Event.declares i)
  fragments : ∀ i : Nat, (o.calls[i]?.map Call.arguments).getD "" = Event.fragments i es

namespace CallsMatch

variable {es : List Event} {o : Output} {n : Nat} {b : Bool}

theorem initial : CallsMatch [] {} 0 false := by
  constructor <;> simp

theorem text (h : CallsMatch es o n b) (ch : Channel) (s : String) :
    CallsMatch (es ++ [.text ch s]) (o.add (.text ch s)) n b := by
  have e : (o.add (.text ch s)).calls = o.calls := by cases ch <;> rfl
  have f : (o.add (.text ch s)).sealedCount = o.sealedCount := by cases ch <;> rfl
  refine ⟨e ▸ h.size, f ▸ h.seals, ?_, ?_, ?_⟩
  · rw [e]; exact h.index
  · intro i
    simp [e, h.first, List.findSome?_append, Event.declares]
  · intro i
    simp [e, h.fragments, Event.fragments_append, Event.argumentAt, Event.index?]

theorem confirm (h : CallsMatch es o n false) :
    CallsMatch (es ++ [.seal n]) (o.add (.seal n)) n false := by
  refine ⟨h.size, Nat.max_le.mpr ⟨h.seals, Nat.le_refl _⟩, h.index, ?_, ?_⟩
  · intro i; simp [Output.add, h.first, List.findSome?_append, Event.declares]
  · intro i; simp [Output.add, h.fragments, Event.fragments_append, Event.argumentAt, Event.index?]

theorem start (h : CallsMatch es o n false) (c : CallInfo) :
    CallsMatch (es ++ [.start n c]) (o.add (.start n c)) n true := by
  have size : o.calls.size = n := h.size
  have empty : o.calls[n]? = none := Array.getElem?_eq_none (by omega)
  refine ⟨by simp [Output.add, size], h.seals, ?_, ?_, ?_⟩
  · intro i d hd
    simp only [Output.add, Array.getElem?_push, size] at hd
    split at hd
    · next e =>
      subst i
      cases hd
      simp [Call.beginCall]
    · exact h.index i d hd
  · intro i
    simp only [Output.add, Array.getElem?_push, size, List.findSome?_append,
      List.findSome?_singleton, Event.declares, ← h.first i]
    by_cases e : i = n
    · subst i; simp [empty, Call.beginCall]
    · simp [e]
  · intro i
    simp only [Output.add, Array.getElem?_push, size, Event.fragments_append,
      Event.fragments_single, ← h.fragments i]
    by_cases e : i = n
    · subst i; simp [empty, Call.beginCall, Event.argumentAt, Event.arguments]
    · simp [e, Event.argumentAt, Event.index?, Event.arguments]

/-- Only these events may update the current index. -/
inductive Edit (i : Nat) : Event → Bool → Prop where
  | field {k f s u} : Edit i (.field i k f s u) false
  | commit {s} : Edit i (.commitString i s) false
  | raw {s x} : Edit i (.raw i s x) false
  | ending {k t x m r} : Edit i (.endField i k t x m r) false
  | duplicate {k} : Edit i (.duplicate i k) false
  | close {e ks} : Edit i (.close i e ks) true

theorem edit (h : CallsMatch es o n true) {x : Event} {last : Bool} (e : Edit n x last) :
    CallsMatch (es ++ [x]) (o.add x) (n + last.toNat) (!last) := by
  have a : (o.add x).calls = o.calls.modify n (·.record x) := by cases e <;> rfl
  have b : (o.add x).sealedCount = o.sealedCount := by cases e <;> rfl
  have d (i : Nat) : x.declares i = none := by cases e <;> rfl
  have idx : x.index? = some n := by cases e <;> rfl
  have sn : o.calls.size = n+1 := h.size
  have lt : n < o.calls.size := by omega
  have cur : o.calls[n]? = some o.calls[n] := by simp [lt]
  have openCall : o.calls[n].complete = false := by
    have hc := (h.index n _ cur).2
    simp at hc
    exact hc
  have r : (o.calls[n].record x).info = o.calls[n].info ∧
      (o.calls[n].record x).index = n ∧
      (o.calls[n].record x).complete = last ∧
      (o.calls[n].record x).arguments = o.calls[n].arguments ++ x.arguments := by
    cases e <;> simp [Call.record, openCall, (h.index n _ cur).1]
  constructor
  · rw [a, Array.size_modify, sn]; cases last <;> rfl
  · rw [b]; exact Nat.le_trans h.seals (Nat.le_add_right ..)
  · intro i c hc
    rw [a, Array.getElem?_modify] at hc
    by_cases eq : n = i
    · subst i
      simp only [↓reduceIte, cur, Option.map_some, Option.some.injEq] at hc
      subst c
      rw [r.2.2.1]
      exact ⟨r.2.1, by cases last <;> simp⟩
    · rw [ite_eq_right eq] at hc
      have old := h.index i c hc
      obtain ⟨il, _⟩ := Array.getElem?_eq_some_iff.mp hc
      exact ⟨old.1, by rw [old.2]; omega⟩
  · intro i
    rw [a, Array.getElem?_modify, List.findSome?_append, List.findSome?_singleton, d, ← h.first]
    by_cases eq : n = i
    · subst i; simp [cur, r.1]
    · simp [eq]
  · intro i
    rw [a, Array.getElem?_modify, Event.fragments_append, Event.fragments_single, ← h.fragments]
    by_cases eq : n = i
    · subst i; simp [cur, r.2.2.2, Event.argumentAt, idx]
    · simp [eq, Event.argumentAt, idx]

end CallsMatch

namespace Spec

def Writer.closed : Writer → Nat
  | .between i _ | .call i .. => i

def Writer.active : Writer → Bool
  | .between .. => false
  | .call .. => true

theorem emit_calls (ts : Tools) (w : Writer) (item : Item) (es : List Event) (o : Output)
    (h : CallsMatch es o w.closed w.active) :
    let r := emit ts w item
    CallsMatch (es ++ r.2) (r.2.foldl Output.add o) r.1.closed r.1.active := by
  cases w with
  | between n r =>
    cases item with
    | text => exact h.text ..
    | invoke => exact h.start _
    | endBlock => exact h.confirm
    | _ => simp [emit, Writer.closed, Writer.active] at h ⊢; exact h
  | call n r root keys f =>
    cases item with
    | text => exact h.text ..
    | param k =>
      simp only [emit]
      split
      · exact h.edit .duplicate
      · exact h.edit .field
    | data s =>
      cases f with
      | none => simp [emit] at *; exact h
      | some g =>
        simp only [emit, Field.events]
        split
        · exact h.edit .raw
        · split
          · have a := h.edit (.commit (s := g.spelling))
            have b := a.edit (.raw (s := true) (x := s))
            simp only [List.append_assoc, List.cons_append, List.nil_append] at b
            exact b
          · exact h.edit .raw
    | endParam =>
      cases f with
      | none => simp [emit] at *; exact h
      | some => exact h.edit .ending
    | endInvoke => exact h.edit .close
    | _ => simp [emit] at *; exact h

theorem trace_calls (ts : Tools) (w : Writer) (items : List Item) (es : List Event) (o : Output)
    (h : CallsMatch es o w.closed w.active) :
    let r := Rule.trace (emit ts) w items
    CallsMatch (es ++ r.2) (r.2.foldl Output.add o) r.1.closed r.1.active := by
  induction items generalizing w es o with
  | nil => simpa using h
  | cons x xs ih =>
    have e := emit_calls ts w x es o h
    simp only [Rule.trace, List.foldl_append, ← List.append_assoc]
    exact ih _ _ _ e

theorem run_calls (v : Vocab) (ts : Tools) (ids : List TokenId) (ending : Option End) :
    let d := run v ts ids ending
    CallsMatch d.events d.result.output d.status.closed d.status.current.isSome := by
  have a (d : Derivation) : d.status.closed = d.writer.closed ∧
      d.status.current.isSome = d.writer.active := by
    cases d with
    | mk bs s w es => cases s <;> cases w <;> exact ⟨rfl, rfl⟩
  dsimp only
  rw [(a _).1, (a _).2]
  let octets := expand v ids ++ terminate ending
  let items := (Rule.trace read start (Rule.trace utf8 [] octets).2).2
  have e := trace_calls ts writerStart items [] {} CallsMatch.initial
  simp only [List.nil_append] at e
  exact e

theorem current_index (v : Vocab) (ts : Tools) (ids : List TokenId) (ending : Option End) :
    let s := (run v ts ids ending).status
    s.current = none ∨ s.current = some s.closed := by
  generalize run v ts ids ending = d
  cases d with
  | mk bs s w es => cases s <;> cases w <;> first | exact .inl rfl | exact .inr rfl

end Spec

/-- A client can use `i < status.closed` as an exact test of invoke
completion. Per-index names and JSON fragments agree with the event log. -/
theorem Parser.calls_correct (v : Vocab) (ts : Tools) (chunks : List (Array TokenId))
    (ending : Option End) :
    let r := (new v ts).collected chunks ending
    CallsMatch (Spec.run v ts (flatten chunks) ending).events r.output r.status.closed
      r.status.current.isSome ∧
    (r.status.current = none ∨ r.status.current = some r.status.closed) := by
  rw [collected_correct]
  exact ⟨Spec.run_calls .., Spec.current_index ..⟩

end Glimmer
