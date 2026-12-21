import Kimi.Proof.Join
import Kimi.Proof.Reader
import Kimi.Proof.Emit
import Kimi.Proof.Snapshot

/-! Refinement from the native token path to the word semantics. -/
namespace Kimi
open Kaze
variable {A : Type}

namespace Parser

def Models (p : Parser) (d : Spec.Derivation) : Prop :=
  p.utf.pending = d.bytes ∧ p.reader.view = d.scan ∧ p.writer = Spec.compactWriter d.ledger

theorem Models.status {p : Parser} {d : Spec.Derivation} (h : p.Models d) :
    p.status = d.status := by
  have sz : p.utf.size = d.bytes.length := by rw [← h.1]; cases p.utf <;> rfl
  simp [Parser.status, Spec.Derivation.status, h.2.2, ← h.2.1, sz]

/-- Byte-level execution from arbitrary states, for reasoning about
continuations independently of any batching or sink. -/
def wire (p : Parser) (xs : List Octet) : Parser × List Event :=
  let u := Kaze.Rule.trace Decode.step p.utf xs
  let r := Kaze.Rule.trace Reader.step p.reader u.2
  let w := Kaze.Rule.trace (Writer.step p.tools) p.writer r.2
  ({p with utf := u.1, reader := r.1, writer := w.1}, w.2)

theorem wire_eq (p : Parser) (k : Sink A Event) (a : A) (xs : List Octet) :
    p.unpack (xs.foldl (Decode.push (consume p.tools k)) (p.pack a)) =
    let y := p.wire xs
    (y.1, y.2.foldl k a) := by
  rw [show Decode.push (consume p.tools k) = Kaze.Rule.push Decode.step (consume p.tools k) by rfl]
  simp only [consume, pack, unpack, wire, Kaze.Rule.push_eq]

theorem feed_wire (p : Parser) (k : Sink A Event) (h : Compatible k) (a : A)
    (ids : Array TokenId) :
    p.feedWith k a ids =
    let y := p.wire (Spec.expand p.vocab ids.toList)
    (y.1, y.2.foldl k a) := by
  rw [feedWith, Decode.feed_eq _ _ (consume_joins _ _ h), wire_eq]

theorem finish_wire (p : Parser) (k : Sink A Event) (a : A) (r : End) :
    p.finishWith k a r =
    let y := p.wire [.ctrl (.finish r)]
    (y.1, y.2.foldl k a) :=
  wire_eq p k a [.ctrl (.finish r)]

theorem wire_refines (v : Vocab) (ts : Tools) (m : Mode) (xs : List Octet) :
    let y := (new v ts m).wire xs
    let d := Spec.derive ts m xs
    y.1.Models d ∧ y.2 = d.events := by
  have h := Decode.refines.trace_eq .ready xs
  change Prod.map Glimmer.Utf8.pending id _ = Kaze.Rule.trace Spec.utf8 [] xs at h
  have hr := Reader.refines.trace_eq (Reader.start m)
    (Kaze.Rule.trace Decode.step .ready xs).2
  change Prod.map Reader.view id _ = Kaze.Rule.trace Spec.read (Spec.start m) _ at hr
  simp only [wire, new, Models, Spec.derive, ← h, Prod.map, id_eq, ← hr,
    ← Spec.write_word, and_self]

def flatten (chunks : List (Array TokenId)) := chunks.flatMap Array.toList

def foldChunks (p : Parser) (k : Sink A Event) (a : A) (chunks : List (Array TokenId)) :
    Parser × A :=
  chunks.foldl (fun (p, a) ids => p.feedWith k a ids) (p, a)

def optionalEnd (p : Parser) (k : Sink A Event) (a : A) (ending : Option End) : Parser × A :=
  match ending with
  | none => (p, a)
  | some e => p.finishWith k a e

/-- Even a custom observer that counts individual callbacks is independent
of input chunking. It need not respect arbitrary changes of tokenization. -/
theorem feed_append (p : Parser) (k : Sink A Event) (a : A) (xs ys : Array TokenId) :
    p.feedWith k a (xs ++ ys) =
    let q := p.feedWith k a xs
    q.1.feedWith k q.2 ys := by
  simp only [feedWith, Array.foldl_append]; rfl

theorem foldChunks_eq (p : Parser) (k : Sink A Event) (a : A) (chunks : List (Array TokenId)) :
    p.foldChunks k a chunks = p.feedWith k a (flatten chunks).toArray := by
  induction chunks generalizing p a with
  | nil => rfl
  | cons ids more ih =>
    simp only [foldChunks, List.foldl_cons] at *
    simp only [flatten, List.flatMap_cons, ← List.append_toArray, Array.toArray_toList, feed_append]
    exact ih _ _

theorem foldChunks_correct (v : Vocab) (ts : Tools) (m : Mode)
    (k : Sink A Event) (h : Compatible k) (a : A)
    (chunks : List (Array TokenId)) (ending : Option End) :
    let q := (new v ts m).foldChunks k a chunks
    let final := q.1.optionalEnd k q.2 ending
    let d := Spec.run v ts m (flatten chunks) ending
    final.1.Models d ∧ final.2 = d.events.foldl k a := by
  let p := new v ts m
  let xs := Spec.expand v (flatten chunks) ++ Spec.terminate ending
  have eq : (let q := p.foldChunks k a chunks; q.1.optionalEnd k q.2 ending) =
      ((p.wire xs).1, (p.wire xs).2.foldl k a) := by
    rw [foldChunks_eq, feedWith, Decode.feed_eq _ _ (consume_joins _ _ h), List.toList_toArray]
    change _ = Prod.mk _ _
    rw [← wire_eq]
    simp only [xs, List.foldl_append]
    cases ending <;> rfl
  have hw := wire_refines v ts m xs
  dsimp only at eq hw ⊢
  rw [eq, hw.2]
  exact ⟨hw.1, rfl⟩

end Parser

/-- Actual batch entry point, all vocabularies, modes, tool sets, end
reasons and finite ID arrays. No grammaticality hypothesis. -/
theorem parse_correct (v : Vocab) (ts : Tools) (ids : Array TokenId) (m : Mode) (r : End) :
    parse v ts ids m r = (Spec.run v ts m ids.toList (some r)).result ts := by
  have h := Parser.foldChunks_correct v ts m Output.add Output.compatible {} [ids] (some r)
  simp only [Parser.foldChunks, Parser.flatten, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.foldl_cons, List.foldl_nil, Parser.optionalEnd] at h
  simp only [parse, h.1.status, h.2, Spec.result_from_events]
  rfl

end Kimi
