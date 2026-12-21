import Glimmer.Parser
import Glimmer.Spec
import Glimmer.Proof.Input
import Glimmer.Proof.Reader
import Glimmer.Proof.Emit

namespace Glimmer
open Kaze
variable {A : Type}

namespace Parser
/-- Representation invariant after a whole finite wire word. -/
def Models (p : Parser) (d : Spec.Derivation) : Prop :=
  p.utf.pending = d.bytes ∧ p.reader = Spec.compact d.scan ∧ p.writer = Spec.compactWriter d.writer

theorem Models.status {p : Parser} {d : Spec.Derivation} (h : p.Models d) :
    p.status = d.status := by
  have hs : p.utf.size = d.bytes.length := by
    rw [← h.1]
    cases p.utf <;> rfl
  obtain ⟨bytes, scan, w, es⟩ := d
  simp only [Parser.status, Spec.Derivation.status, h.2.1, h.2.2, hs]
  cases w <;> cases scan with
  | done => rfl
  | field z xs =>
    cases z <;>
      simp [Spec.compact, Spec.compactWriter, Reader.pending, Reader.terminal, Reader.position,
        Writer.closed, Writer.current, Spec.Scan.pending, Spec.hold]

/-- Fusion of all three stages. Applies to *any* caller accumulator. -/
theorem pipeline_refines (v : Vocab) (ts : Tools) (k : Sink A Event) (a : A)
    (xs : List Octet) :
    let p := new v ts
    let result := p.unpack (xs.foldl (pipeline ts k) (p.pack a))
    let d := Spec.derive ts xs
    result.1.Models d ∧ result.2 = d.events.foldl k a := by
  simp only [new, pack, unpack, Models, pipeline, Rule.push_eq]
  have h := Utf8.refines.trace_eq .ready xs
  change Prod.map Utf8.pending id _ = Rule.trace Spec.utf8 [] xs at h
  simp only [Spec.derive, ← h, Prod.map, id_eq, ← Spec.read_word, ← Spec.write_word,
    and_self]

/-- A sequence of arbitrary batches; no restriction on empty chunks. -/
def foldChunks (p : Parser) (k : Sink A Event) (a : A) (chunks : List (Array TokenId)) :
    Parser × A :=
  chunks.foldl (fun (p, a) ids => p.feedWith k a ids) (p, a)

def optionalEnd (p : Parser) (k : Sink A Event) (a : A) (ending : Option End) : Parser × A :=
  match ending with
  | none => (p, a)
  | some e => p.finishWith k a e

def flatten (chunks : List (Array TokenId)) : List TokenId := chunks.flatMap Array.toList

theorem foldChunks_eq (p : Parser) (k : Sink A Event) (a : A) (chunks : List (Array TokenId)) :
    p.foldChunks k a chunks =
      p.unpack ((Spec.expand p.vocab (flatten chunks)).foldl (pipeline p.tools k) (p.pack a)) := by
  induction chunks generalizing p a with
  | nil => rfl
  | cons ids xs ih =>
    simp only [foldChunks, List.foldl_cons] at *
    rw [feedWith, Vocab.feed_eq]
    simp only [flatten, List.flatMap_cons, Spec.expand, List.flatMap_append, List.foldl_append]
    exact ih _ _

theorem optionalEnd_eq (p : Parser) (k : Sink A Event) (a : A) (ending : Option End) :
    p.optionalEnd k a ending =
      p.unpack ((Spec.terminate ending).foldl (pipeline p.tools k) (p.pack a)) := by
  cases ending <;> rfl

theorem foldChunks_correct (v : Vocab) (ts : Tools) (k : Sink A Event) (a : A)
    (chunks : List (Array TokenId)) (ending : Option End) :
    let q := (new v ts).foldChunks k a chunks
    let final := q.1.optionalEnd k q.2 ending
    let d := Spec.run v ts (flatten chunks) ending
    final.1.Models d ∧ final.2 = d.events.foldl k a := by
  simp only [foldChunks_eq, optionalEnd_eq]
  have h := pipeline_refines v ts k a (Spec.expand v (flatten chunks) ++ Spec.terminate ending)
  simp only [List.foldl_append] at h
  exact h

theorem feed_append (p : Parser) (k : Sink A Event) (a : A) (xs ys : Array TokenId) :
    p.feedWith k a (xs ++ ys) =
    let q := p.feedWith k a xs
    q.1.feedWith k q.2 ys := by
  simp only [feedWith, ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  rfl

theorem live_correct (v : Vocab) (ts : Tools) (k : Sink A Event) (a : A) (xs : Array TokenId) :
    let q := (new v ts).feedWith k a xs
    let d := Spec.run v ts xs.toList none
    q.1.Models d ∧ q.2 = d.events.foldl k a := by
  simpa [foldChunks, flatten, optionalEnd] using foldChunks_correct v ts k a [xs] none

end Parser

/-- The actual one-shot entry point. No assumptions about tools, lengths,
token validity, or well-formed Glimmer output. -/
theorem parse_correct (v : Vocab) (ts : Tools) (ids : Array TokenId) (r : End) :
    parse v ts ids r = (Spec.run v ts ids.toList (some r)).result := by
  have h := Parser.foldChunks_correct v ts Output.add {} [ids] (some r)
  simp only [Parser.foldChunks, Parser.flatten, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.foldl_cons, List.foldl_nil, Parser.optionalEnd] at h
  simp only [parse, Spec.Derivation.result, h.2, h.1.status]

end Glimmer
