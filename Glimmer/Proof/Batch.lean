import Glimmer.Parser
import Glimmer.Proof.JsonText
import Glimmer.Proof.Core

namespace Glimmer
open Kaze
variable {A : Type}

/-- Observers may ignore the division of a run into transport packets. -/
def Compatible (k : Sink A Event) : Prop :=
  ∀ a r s t, k (k a (Run.event r s)) (r.event t) = k a (r.event (s ++ t))

private theorem record_raw_append (c : Call) (i : Nat) (b : Bool) (s t : String) :
    (c.record (.raw i b s)).record (.raw i b t) = c.record (.raw i b (s ++ t)) := by
  cases he : c.complete <;> cases b <;>
    simp [Call.record, he, Event.arguments, JsonText.escape_append, String.append_assoc]
  all_goals cases c.preview <;> simp [String.append_assoc]

private theorem update_raw (xs : Array Call) (i : Nat) (b : Bool) (s t : String) :
    (xs.modify i (·.record (.raw i b s))).modify i (·.record (.raw i b t)) =
      xs.modify i (·.record (.raw i b (s ++ t))) := by
  apply Array.ext_getElem?
  intro j
  by_cases e : i = j
  · subst j
    cases h : xs[i]? <;> simp [Array.getElem?_modify, h, record_raw_append]
  · simp [Array.getElem?_modify, e]

theorem Output.compatible : Compatible add := by
  intro o r s t
  cases r with
  | text ch => cases ch <;> simp [Run.event, add, addText, String.append_assoc]
  | raw i b => simp [Run.event, add, update_raw]

/-- The normalized event word retains order of all channels, raw characters,
and structural events. It only erases transport run boundaries. -/
def Event.atoms : Event → List Event
  | .text ch s => s.toList.map (fun c => .text ch (String.singleton c))
  | .raw i b s => s.toList.map (fun c => .raw i b (String.singleton c))
  | e => [e]

def Event.log (xs : List Event) (e : Event) := xs ++ e.atoms

theorem Event.compatible : Compatible log := by
  intro a r x y
  cases r <;> simp [log, Run.event, atoms, List.append_assoc]

@[simp] theorem Event.log_eq (es acc : List Event) :
    es.foldl Event.log acc = acc ++ es.flatMap Event.atoms := by
  induction es generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp [log]

namespace Batch

theorem fold_extend (k : Sink A Event) (h : Compatible k) (a : A) (b : Batch)
    (r : Run) (s : String) :
    (b.extend r s).flush.foldl k a = k (b.flush.foldl k a) (r.event s) := by
  cases b with
  | mk es p =>
    cases p with
    | none => simp [extend, flush]
    | some v =>
      obtain ⟨p, t⟩ := v
      by_cases hp : p = r <;> simp [extend, flush, hp, h _ r t s]

theorem fold_add (k : Sink A Event) (h : Compatible k) (a : A) (b : Batch) (e : Event) :
    (b.add e).flush.foldl k a = k (b.flush.foldl k a) e := by
  cases e with
  | text c s => exact fold_extend k h a b (.text c) s
  | raw i m s => exact fold_extend k h a b (.raw i m) s
  | _ => simp [add, flush]

theorem preserves (k : Sink A Event) (h : Compatible k) (a : A) (es : List Event) :
    (es.foldl add {}).flush.foldl k a = es.foldl k a := by
  suffices ∀ b, (es.foldl add b).flush.foldl k a = es.foldl k (b.flush.foldl k a) from this {}
  intro b
  induction es generalizing b with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, fold_add k h, List.foldl_cons]

end Batch

namespace Parser

/-- Auxiliary denotation for an arbitrary continuation, not just a new turn. -/
def wire (p : Parser) (xs : List Octet) : Parser × List Event :=
  let u := Rule.trace Utf8.step p.utf xs
  let r := Rule.trace Reader.step p.reader u.2
  let w := Rule.trace (Writer.step p.tools) p.writer r.2
  ({ p with utf := u.1, reader := r.1, writer := w.1 }, w.2)

theorem wire_eq (p : Parser) (k : Sink A Event) (a : A) (xs : List Octet) :
    p.unpack (xs.foldl (pipeline p.tools k) (p.pack a)) =
    let y := p.wire xs
    (y.1, y.2.foldl k a) := by
  simp only [pipeline, unpack, pack, wire, Rule.push_eq]

theorem feed_wire (p : Parser) (k : Sink A Event) (a : A) (ids : Array TokenId) :
    p.feedWith k a ids =
    let y := p.wire (Spec.expand p.vocab ids.toList)
    (y.1, y.2.foldl k a) := by
  rw [feedWith, Vocab.feed_eq, wire_eq]

theorem finish_wire (p : Parser) (k : Sink A Event) (a : A) (r : End) :
    p.finishWith k a r =
    let y := p.wire [.ctrl (.finish r)]
    (y.1, y.2.foldl k a) :=
  wire_eq p k a [.ctrl (.finish r)]

def replay (k : Sink A Event) (a : A) (q : Parser × Array Event) : Parser × A :=
  (q.1, q.2.foldl k a)

theorem replay_feed (p : Parser) (k : Sink A Event) (h : Compatible k) (a : A)
    (xs : Array TokenId) :
    replay k a (p.feed xs) = p.feedWith k a xs := by
  simp only [replay, feed, feed_wire, Batch.preserves k h]

theorem replay_finish (p : Parser) (k : Sink A Event) (h : Compatible k) (a : A) (r : End) :
    replay k a (p.finish r) = p.finishWith k a r := by
  simp only [replay, finish, finish_wire, Batch.preserves k h]

end Parser
end Glimmer
