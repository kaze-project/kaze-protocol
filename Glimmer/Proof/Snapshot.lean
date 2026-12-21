import Glimmer.Spec.Snapshot
import Glimmer.Proof.Count

/-! Compare the public record, including its raw preview and diagnostics,
to whole-parameter interpretation at every possible point in an invoke. -/
namespace Glimmer.Spec
open Kaze

open Summary

private def AtCall (o : Output) (i : Nat) (c : Call) : Prop := o.calls[i]? = some c

private theorem AtCall.edit {o : Output} {i : Nat} {c : Call} {e : Event} {last : Bool}
    (h : AtCall o i c) (he : CallsMatch.Edit i e last) :
    AtCall (o.add e) i (c.record e) := by
  have eq : (o.add e).calls = o.calls.modify i (·.record e) := by cases he <;> rfl
  unfold AtCall at *
  simp [eq, Array.getElem?_modify, h]

private theorem toArray_note (xs : List Issue) (b : Bool) (e : Issue) :
    (note xs b e).toArray = if b then xs.toArray.push e else xs.toArray := by
  cases b <;> simp [note]

private def watching (a : Summary) (i : Nat) (info : CallInfo) (extra : Bool) (f : Field) : Call :=
  { a.asCall i info with
    arguments := a.prefixFor f.key ++ f.committed
    issues := (note a.notes extra (.unexpected f.key)).toArray
    preview := some ⟨f.key, f.spelling⟩ }

private theorem at_field {o : Output} {a : Summary} {i : Nat} {info : CallInfo}
    (k : String) (p : Schema.Property) (h : AtCall o i (a.asCall i info)) :
    AtCall (o.add (.field i k a.keys.isEmpty (Hint.onlyString p.hint) p.unexpected)) i
      (watching a i info p.unexpected ⟨k,p.hint,[]⟩) := by
  have e := h.edit (.field (k := k) (f := a.keys.isEmpty) (s := Hint.onlyString p.hint)
    (u := p.unexpected))
  simpa [watching, Call.record, asCall, prefixFor, toArray_note, Event.fieldPrefix,
    Event.arguments, Field.committed, Field.spelling, JsonText.escape, String.append_assoc] using e

private theorem at_data {o : Output} {a : Summary} {i : Nat} {info : CallInfo}
    {extra : Bool} {f : Field} (s : String) (h : AtCall o i (watching a i info extra f)) :
    AtCall ((f.events i s).foldl Output.add o) i (watching a i info extra (f.push s)) := by
  have eq := f.committed_step i s
  simp only [Field.events] at eq ⊢
  split
  · next e =>
    have z := h.edit (.raw (s := true) (x := s))
    simp [e, Event.argumentAt, Event.index?] at eq
    simpa [watching, asCall, Call.record, ← eq, String.append_assoc] using z
  · next e =>
    split
    · next t =>
      have z := (h.edit (.commit (s := f.spelling))).edit (.raw (s := true) (x := s))
      simp [e, t, Event.fragments, Event.argumentAt, Event.index?, String.join_cons,
        String.join_nil] at eq
      simpa [watching, asCall, Call.record, ← eq, String.append_assoc] using z
    · next t =>
      have z := h.edit (.raw (s := false) (x := s))
      simp [e, t, Event.argumentAt, Event.index?] at eq
      simpa [watching, asCall, Call.record, ← eq, String.append_assoc] using z

private theorem at_chunks (ts : Tools) (a : Summary) (i : Nat) (info : CallInfo)
    (r : String) (root : Json) (ks : List String) (extra : Bool) (f : Field) (xs : List String)
    (o : Output) (h : AtCall o i (watching a i info extra f)) :
    let y := Rule.trace (emit ts) (.call i r root ks (some f)) (xs.map Item.data)
    let next := f.push (String.join xs)
    y.1 = .call i r root ks (some next) ∧
      AtCall (y.2.foldl Output.add o) i (watching a i info extra next) := by
  induction xs generalizing o f with
  | nil => simpa [Rule.trace, Field.push, String.join_nil] using h
  | cons x xs ih =>
    have t := ih _ _ (at_data x h)
    have eq : (f.push x).push (String.join xs) = f.push (String.join (x :: xs)) := by
      simp [Field.push, String.join_cons]
    simp only [eq] at t
    simp only [List.map_cons, Rule.trace, emit, List.foldl_append]
    exact t

private def full (root : Json) (k : String) (xs : List String) : Field :=
  ⟨k,(Schema.property root k).hint,(String.join xs).toList⟩

private theorem fresh_preview (ts : Tools) (i : Nat) (a : Summary) (r : String)
    (info : CallInfo) (root : Json) (o : Output) (h : AtCall o i (a.asCall i info))
    (k : String) (xs : List String) (new : ¬a.keys.contains k = true) :
    let y := Rule.trace (emit ts) (.call i r root a.keys none) (openValue k xs)
    y.1 = .call i r root (a.keys ++ [k]) (some (full root k xs)) ∧
      AtCall (y.2.foldl Output.add o) i (watching a i info (Schema.property root k).unexpected
        (full root k xs)) := by
  have q := at_chunks ts a i info r root (a.keys ++ [k]) _ _ xs _ (at_field k (Schema.property root k) h)
  simp only [openValue, Rule.trace, emit, new, Bool.false_eq_true, ↓reduceIte,
    List.cons_append, List.nil_append, List.foldl_cons]
  simpa [full, Field.push] using q

private theorem repeat_preview (ts : Tools) (i : Nat) (a : Summary) (r : String)
    (info : CallInfo) (root : Json) (o : Output) (h : AtCall o i (a.asCall i info))
    (k : String) (xs : List String) (old : a.keys.contains k = true) :
    let y := Rule.trace (emit ts) (.call i r root a.keys none) (openValue k xs)
    y.1 = .call i r root a.keys none ∧
      AtCall (y.2.foldl Output.add o) i ((a.duplicate k).asCall i info) := by
  have d := h.edit (.duplicate (k := k))
  simp only [openValue, Rule.trace, emit, old, ↓reduceIte, ignored_trace, List.append_nil,
    true_and, List.foldl_cons, List.foldl_nil]
  simpa [Call.record, asCall, duplicate, Event.arguments] using d

private theorem at_parameter (ts : Tools) (i : Nat) (a : Summary) (r : String)
    (info : CallInfo) (root : Json) (o : Output) (h : AtCall o i (a.asCall i info))
    (p : Parameter) :
    let y := Rule.trace (emit ts) (.call i r root a.keys none) p.items
    let b := add root a p
    y.1 = .call i r root b.keys none ∧
      AtCall (y.2.foldl Output.add o) i (b.asCall i info) := by
  rw [show p.items = openValue p.key p.pieces ++ [.endParam p.recovered] by rfl,
    Rule.trace_append]
  by_cases old : a.keys.contains p.key = true
  · have q := repeat_preview ts i a r info root o h p.key p.pieces old
    simp only [q.1, Rule.trace, emit, List.append_nil, add, old, ↓reduceIte]
    exact ⟨rfl, q.2⟩
  · have q := fresh_preview ts i a r info root o h p.key p.pieces old
    simp only [q.1, Rule.trace, emit, List.append_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    let f := full root p.key p.pieces
    have hm := f.committed_end i p.recovered
    simp [Event.argumentAt, endField, Event.index?] at hm
    have he : AtCall _ i ((watching a i info (Schema.property root p.key).unexpected f).record
        (endField i f p.recovered)) := q.2.edit .ending
    simp only [add, old, Bool.false_eq_true, ↓reduceIte, true_and]
    simp only [watching, Call.record, asCall, Bool.false_eq_true, ↓reduceIte, endField,
      toArray_note, String.append_assoc] at he ⊢
    rw [hm] at he
    simpa only [f, full, Field.spelling, String.ofList_toList] using he

private theorem at_tail (ts : Tools) (i : Nat) (a : Summary) (r : String)
    (info : CallInfo) (root : Json) (o : Output) (h : AtCall o i (a.asCall i info))
    (last : Tail) :
    let y := Rule.trace (emit ts) (.call i r root a.keys none) last.items
    AtCall (y.2.foldl Output.add o) i (a.view i info root last) := by
  cases last with
  | pending => exact h
  | closed =>
    let missing := (Schema.required root).filter (fun k => !a.keys.contains k)
    have he := h.edit (.close (e := a.keys.isEmpty) (ks := missing))
    simpa [Tail.items, Rule.trace, emit, view, asCall, Call.record, Event.arguments, missing] using he
  | raw k xs =>
    by_cases old : a.keys.contains k = true
    · simp only [Tail.items, view, old, ↓reduceIte]
      exact (repeat_preview ts i a r info root o h k xs old).2
    · have e := (fresh_preview ts i a r info root o h k xs old).2
      simpa only [Tail.items, view, old, Bool.false_eq_true, ↓reduceIte, watching, full,
        Field.committed, Field.stream, Field.cursor, Field.spelling, String.ofList_toList] using e

private theorem at_rest (ts : Tools) (i : Nat) (a : Summary) (r : String)
    (info : CallInfo) (root : Json) (o : Output) (h : AtCall o i (a.asCall i info))
    (ps : List Parameter) (last : Tail) :
    let y := Rule.trace (emit ts) (.call i r root a.keys none)
      (ps.flatMap Parameter.items ++ last.items)
    AtCall (y.2.foldl Output.add o) i ((ps.foldl (add root) a).view i info root last) := by
  induction ps generalizing a o with
  | nil => exact at_tail ts i a r info root o h last
  | cons p ps ih =>
    have q := at_parameter ts i a r info root o h p
    simp only [List.flatMap_cons, List.append_assoc, Rule.trace_append _ _ p.items,
      q.1, List.foldl_append, List.foldl_cons]
    exact ih _ _ q.2

private theorem init_equal (i : Nat) (info : CallInfo) :
    Call.beginCall i info = (initial info).asCall i info := by
  cases hr : info.registered <;> cases ha : info.aligned <;>
    simp [Call.beginCall, asCall, initial, hr, ha, note]

/-- This also characterizes all partial invocations. No closure need have
been seen for a prefix to contain decidable information. -/
theorem snapshot_at (ts : Tools) (before : List Item) (i : Nat) (r name : String)
    (ps : List Parameter) (last : Tail)
    (ready : (written ts before).1 = .between i r) :
    let xs := before ++ openCall name ps ++ last.items
    ((written ts xs).2.foldl Output.add {}).calls[i]? =
      some (snapshot ts i r name ps last) := by
  let o := (written ts before).2.foldl Output.add {}
  let info := Tools.describe ts r name
  have size : o.calls.size = i := by
    have h := (word_calls ts before).size
    rw [ready] at h
    exact h
  have e : AtCall (o.add (.start i info)) i ((initial info).asCall i info) := by
    simp only [AtCall, Output.add, Array.getElem?_push, size, ↓reduceIte, init_equal]
  have done := at_rest ts i (initial info) r info (schemaOf ts info.name) _ e ps last
  unfold written at ready ⊢
  simp only [List.append_assoc, Rule.trace_append _ _ before, ready, openCall, List.cons_append,
    Rule.trace, emit, List.foldl_append, List.nil_append, List.foldl_cons]
  exact done

end Glimmer.Spec
