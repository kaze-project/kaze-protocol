import Glimmer.Proof.Snapshot

open Kaze

namespace Glimmer.Spec

/-- A decomposition of the item word for any returned call. Only a closed
invoke may have a nonempty suffix. The *entire* public call record must
equal the independent whole-parameter interpretation. -/
def Accounted (ts : Tools) (word : List Item) (i : Nat) (c : Call) : Prop :=
  ∃ before r name ps last after,
    word = before ++ openCall name ps ++ last.items ++ after ∧
    (written ts before).1 = .between i r ∧
    (last.complete = false → after = []) ∧
    c = snapshot ts i r name ps last

private theorem unique_live (ts : Tools) (xs : List Item) {i j : Nat} {c d : Call}
    (hi : ((written ts xs).2.foldl Output.add {}).calls[i]? = some c)
    (hj : ((written ts xs).2.foldl Output.add {}).calls[j]? = some d)
    (hc : c.complete = false) (hd : d.complete = false) : i = j := by
  have q := word_calls ts xs
  have h := (q.index i _ hi).2
  have k := (q.index j _ hj).2
  have size := q.size
  have ib := (Array.getElem?_eq_some_iff.mp hi).choose
  have jb := (Array.getElem?_eq_some_iff.mp hj).choose
  cases e : (written ts xs).1.active <;> simp [e,hc,hd] at h k size <;> omega

private theorem open_account (ts : Tools) {before : List Item} (ok : Sequence before)
    (name : String) (ps : List Parameter) (last : Tail) (live : last.complete = false)
    {i : Nat} {c : Call}
    (pos : ((written ts (before ++ openCall name ps ++ last.items)).2.foldl Output.add
      {}).calls[i]? = some c) (hc : c.complete = false) :
    Accounted ts (before ++ openCall name ps ++ last.items) i c := by
  obtain ⟨r, ready⟩ := (sequence_count ts ok).ready
  have snap := snapshot_at ts before _ r name ps last ready
  have eq := unique_live ts _ pos snap hc (by rw [snapshot_complete,live])
  subst i
  refine ⟨before, r, name, ps, last, [], by simp, ready, fun _ => rfl, ?_⟩
  exact Option.some.inj (pos.symm.trans snap)

private theorem open_snapshot (ts : Tools) {xs : List Item} {z : Slot} (wf : Prefix z xs)
    {i : Nat} {c : Call} (pos : ((written ts xs).2.foldl Output.add {}).calls[i]? = some c)
    (hc : c.complete = false) : Accounted ts xs i c := by
  cases wf with
  | outside ok =>
    obtain ⟨r, ready⟩ := (sequence_count ts ok).ready
    have h := word_calls ts xs
    have done := (h.index _ _ pos).2
    have size := h.size
    have bound := (Array.getElem?_eq_some_iff.mp pos).choose
    rw [ready] at done size
    simp [hc, Writer.closed, Writer.active] at done size
    omega
  | @params before name ps ok =>
    have h := open_account ts ok name ps .pending rfl (i := i) (c := c)
    simpa [Tail.items] using h
      (by simpa [Tail.items] using pos) hc
  | @raw before name ps k xs ok => exact open_account ts ok name ps (.raw k xs) rfl pos hc

theorem accounted (v : Vocab) (ts : Tools) (ids : List TokenId) (e : Option End)
    {i : Nat} {c : Call} (h : (run v ts ids e).result.output.calls[i]? = some c) :
    Accounted ts (items v ids e) i c := by
  cases hc : c.complete with
  | false => exact open_snapshot ts (grammatical _) h hc
  | true =>
    obtain ⟨before,after,name,r,ps,eq,ready,_,_⟩ := complete_witness v ts ids e h hc
    have snap := snapshot_at ts before i r name ps .closed ready
    have split : items v ids e = before ++ openCall name ps ++ Tail.closed.items ++ after := by
      simp [eq, openCall, invocation, Tail.items]
    have ext := Output.Stable.of_prefix {} (Rule.trace_prefix (emit ts) writerStart
      (before ++ openCall name ps ++ Tail.closed.items) after)
    have fixed := ext.frozen snap (by rw [snapshot_complete]; rfl)
    change ((written ts (items v ids e)).2.foldl Output.add {}).calls[i]? = some c at h
    rw [split] at h
    exact ⟨before, r, name, ps, .closed, after, split, ready, by simp [Tail.complete],
      Option.some.inj (h.symm.trans fixed)⟩

end Glimmer.Spec

namespace Glimmer.Parser

/-- This compares all columns of a call to its source parameters, including
the preview, accumulated JSON prefix and all diagnostics, at any cutoff. -/
theorem snapshot_exact (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : Option End)
    {i : Nat} {c : Call} (h : ((new v ts).collected chunks e).output.calls[i]? = some c) :
    Spec.Accounted ts (Spec.items v (flatten chunks) e) i c := by
  rw [collected_correct] at h
  exact Spec.accounted v ts _ e h

end Glimmer.Parser

namespace Glimmer.Spec

theorem keys_spec (root : Json) (a : Summary) (ps : List Parameter) (k : String) :
    k ∈ (ps.foldl (Summary.add root) a).keys ↔ k ∈ a.keys ∨ ∃ p ∈ ps, p.key = k := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    simp only [Summary.add]
    split
    · next h =>
      simp [Summary.duplicate] at h ⊢
      grind
    · simp
      grind

theorem Accounted.preview {ts : Tools} {word : List Item} {i : Nat} {c : Call}
    (h : Accounted ts word i c) {p : Preview} (hp : c.preview = some p) :
    c.complete = false ∧ ∃ before name ps xs,
      word = before ++ openCall name ps ++ openValue p.key xs ∧
      (∀ q ∈ ps, q.key ≠ p.key) ∧ p.raw = String.join xs := by
  obtain ⟨before,r,name,ps,last,after,wordEq,_,noTail,rfl⟩ := h
  cases last with
  | closed | pending => contradiction
  | raw k xs =>
    rw [noTail rfl, List.append_nil] at wordEq
    simp only [snapshot, Summary.view] at hp
    split at hp
    · contradiction
    · next fresh =>
      cases hp
      refine ⟨by rw [snapshot_complete]; rfl,before,name,ps,xs,wordEq,?_,rfl⟩
      intro q hq eq
      apply fresh
      rw [List.contains_iff_mem, keys_spec]
      exact .inr ⟨q,hq,eq⟩

/-- Even for a broken or interrupted call there exists a whole object that
extends the committed prefix. This is an existence proof, not a recovery
rule. No synthetic delimiters are delivered to the client. -/
theorem Accounted.extend {ts : Tools} {word : List Item} {i : Nat} {c : Call}
    (h : Accounted ts word i c) :
    ∃ obj : String, c.arguments.toList <+: obj.toList ∧ JsonText.classify obj = some .object := by
  obtain ⟨before,r,name,ps,last,_,_,ready,_,rfl⟩ := h
  let head := before ++ openCall name ps ++ last.items
  have current := snapshot_at ts before i r name ps last ready
  obtain ⟨more,qs,he⟩ : ∃ extra qs, head ++ extra = before ++ invocation name qs := by
    cases last with
    | pending => exact ⟨[.endInvoke], ps, by simp [head, openCall, Tail.items, invocation]⟩
    | closed => exact ⟨[], ps, by simp [head, openCall, Tail.items, invocation]⟩
    | raw k xs =>
      refine ⟨[.endParam false, .endInvoke], ps ++ [⟨k,xs,false⟩], ?_⟩
      simp [head, openCall, Tail.items, openValue, invocation, Parameter.items]
  have stable := Output.Stable.of_prefix {} (Rule.trace_prefix (emit ts) writerStart head more)
  obtain ⟨d,hd,hpre⟩ := stable.calls _ _ current
  obtain ⟨call,pos,_,_,args⟩ := (after_invoke_exact ts before i r name qs ready).2
  change ((written ts (head ++ more)).2.foldl Output.add {}).calls[i]? = some d at hd
  rw [he, pos] at hd
  cases hd
  exact ⟨d.arguments,hpre.arguments, by rw [args, object_valid]⟩

end Glimmer.Spec

namespace Glimmer.Parser

/-- A displayed preview consists exactly of the data declared stable in the
unclosed source field. An earlier spelling of the same key cannot exist. -/
theorem preview_sound (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : Option End)
    {i : Nat} {c : Call} (h : ((new v ts).collected chunks e).output.calls[i]? = some c)
    {p : Preview} (hp : c.preview = some p) :
    c.complete = false ∧ ∃ before name ps xs,
      Spec.items v (flatten chunks) e =
        before ++ Spec.openCall name ps ++ Spec.openValue p.key xs ∧
      (∀ q ∈ ps, q.key ≠ p.key) ∧ p.raw = String.join xs :=
  (snapshot_exact v ts chunks e h).preview hp

theorem arguments_prefix (v : Vocab) (ts : Tools) (chunks : List (Array TokenId)) (e : Option End)
    {i : Nat} {c : Call} (h : ((new v ts).collected chunks e).output.calls[i]? = some c) :
    ∃ obj : String, c.arguments.toList <+: obj.toList ∧ JsonText.classify obj = some .object :=
  (snapshot_exact v ts chunks e h).extend

end Glimmer.Parser
