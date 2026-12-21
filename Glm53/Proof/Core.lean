import Glm53.Proof.Fast
import Glm53.Proof.Projection

namespace Glm53
open Kaze
variable {A : Type}

namespace Parser

/-- Bridge from *any* parser state to the mathematical word of deltas. -/
def wire (p : Parser) (xs : List Octet) : Parser × List Event :=
  let u := Rule.trace decode p.utf xs
  let m := Rule.trace (Machine.step p.tools) p.machine u.2
  ({p with utf := u.1, machine := m.1}, m.2)

theorem wire_eq (p : Parser) (k : Sink A Event) (a : A) (xs : List Octet) :
    p.unpack (xs.foldl (pipeline p.tools k) (p.pack a)) =
    let y := p.wire xs
    (y.1, y.2.foldl k a) := by
  simp only [pipeline, unpack, pack, wire, Rule.push_eq]

theorem feed_wire (p : Parser) (k : Sink A Event) (h : Compatible k) (a : A)
    (ids : Array TokenId) :
    p.feedWith k a ids =
    let y := p.wire (Spec.expand p.vocab ids.toList)
    (y.1, y.2.foldl k a) := by
  rw [feed_eq p k h, wire_eq]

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
  simp only [replay, feed, feed_wire p _ Batch.compatible, feed_wire p k h, Batch.preserves k h]

theorem replay_finish (p : Parser) (k : Sink A Event) (h : Compatible k) (a : A) (r : End) :
    replay k a (p.finish r) = p.finishWith k a r := by
  simp only [replay, finish, finish_wire, Batch.preserves k h]

/-- A representation invariant including both the UTF-8 residual and
the full grammar continuation, including errors and all typed buffers. -/
def Models (p : Parser) (d : Spec.Derivation) : Prop :=
  p.utf.pending = d.pending ∧ p.machine = Spec.compact p.tools d.document

theorem Models.status {p : Parser} {d : Spec.Derivation} (h : p.Models d) :
    p.status = d.document.status d.pending.length := by
  rw [Parser.status, h.2, ← h.1, pending_length, Spec.compact_status]

theorem wire_refines (v : Vocab) (ts : Tools) (xs : List Octet) :
    let q := (new v ts).wire xs
    let d := Spec.derive ts xs
    q.1.Models d ∧ q.2 = d.events := by
  have h := decode_refines.trace_eq .ready xs
  change Prod.map _ _ _ = Rule.trace Spec.unicode [] xs at h
  simp only [new, wire, Spec.derive, Models, ← h, Prod.map, id_eq, ← Spec.read_word, and_self]

def flatten (chunks : List (Array TokenId)) := chunks.flatMap Array.toList

def foldChunks (p : Parser) (k : Sink A Event) (a : A) (chunks : List (Array TokenId)) :
    Parser × A := chunks.foldl (fun (q,b) ids => q.feedWith k b ids) (p,a)

def optionalEnd (p : Parser) (k : Sink A Event) (a : A) (e : Option End) : Parser × A :=
  match e with
  | none => (p,a)
  | some r => p.finishWith k a r

/-- Chunk associativity does not require a compatible observer. -/
theorem feed_append (p : Parser) (k : Sink A Event) (a : A) (xs ys : Array TokenId) :
    p.feedWith k a (xs ++ ys) =
    let q := p.feedWith k a xs
    q.1.feedWith k q.2 ys := by
  simp only [feedWith, ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  rfl

theorem foldChunks_eq (p : Parser) (k : Sink A Event) (h : Compatible k) (a : A)
    (chunks : List (Array TokenId)) :
    p.foldChunks k a chunks =
      p.unpack ((Spec.expand p.vocab (flatten chunks)).foldl (pipeline p.tools k) (p.pack a)) := by
  induction chunks generalizing p a with
  | nil => rfl
  | cons ids xs ih =>
    simp only [foldChunks, List.foldl_cons] at *
    rw [feed_eq _ _ h]
    simp only [flatten, List.flatMap_cons, Spec.expand, List.flatMap_append, List.foldl_append]
    exact ih _ _

theorem optionalEnd_eq (p : Parser) (k : Sink A Event) (a : A) (e : Option End) :
    p.optionalEnd k a e =
      p.unpack ((Spec.ending e).foldl (pipeline p.tools k) (p.pack a)) := by
  cases e <;> rfl

theorem foldChunks_correct (v : Vocab) (ts : Tools) (k : Sink A Event) (h : Compatible k)
    (a : A) (chunks : List (Array TokenId)) (e : Option End) :
    let q := (new v ts).foldChunks k a chunks
    let final := q.1.optionalEnd k q.2 e
    let d := Spec.run v ts (flatten chunks) e
    final.1.Models d ∧ final.2 = d.events.foldl k a := by
  let xs := Spec.expand v (flatten chunks) ++ Spec.ending e
  let p := new v ts
  have w := wire_refines v ts xs
  have eq := wire_eq p k a xs
  simp only [foldChunks_eq _ k h, optionalEnd_eq]
  have aux :
      let q := p.unpack (xs.foldl (pipeline p.tools k) (p.pack a))
      q.1.Models (Spec.derive ts xs) ∧ q.2 = (Spec.derive ts xs).events.foldl k a := by
    rw [eq]
    exact ⟨w.1, congrArg (fun es : List Event => es.foldl k a) w.2⟩
  simp only [xs, List.foldl_append] at aux
  exact aux

end Parser

/-- All token ids and all tool lists. The right side is projected from
the raw document, without invoking the event consumer or parser. -/
theorem parse_correct (v : Vocab) (ts : Tools) (ids : Array TokenId) (e : End) :
    parse v ts ids e = Spec.meaning v ts ids.toList (some e) := by
  have h := Parser.foldChunks_correct v ts Output.add Output.compatible {} [ids] (some e)
  simp only [Parser.foldChunks, Parser.flatten, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.foldl_cons, List.foldl_nil, Parser.optionalEnd] at h
  simp only [parse, Spec.meaning, Spec.Document.result, h.2, h.1.status, Spec.run_projects]

end Glm53
