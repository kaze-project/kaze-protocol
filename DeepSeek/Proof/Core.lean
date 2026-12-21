import DeepSeek.Proof.Runs
import DeepSeek.Parser
import DeepSeek.Spec
import DeepSeek.Proof.Input
import DeepSeek.Proof.Reader
import DeepSeek.Proof.Document

namespace DeepSeek
open Kaze
open Glimmer (Utf8)
variable {A : Type}

/-- Independent interpretation of the whole document and all fine-grained
events agree. This holds for malformed as well as canonical words. -/
theorem Spec.observe_events (v : Vocab) (ts : Tools) (m : Mode) (xs : List TokenId)
    (e : Option End) :
    let d := Spec.run v ts m xs e
    d.events.foldl Output.add {} = d.document.view ts :=
  Spec.view_trace ts {} _

namespace Parser

def Models (p : Parser) (ts : Tools) (d : Spec.Derivation) : Prop :=
  p.utf.pending = d.bytes ∧ p.reader = Spec.compact d.scan ∧
  p.writer = Spec.compactWriter ts d.document

theorem Models.status {p : Parser} {ts : Tools} {d : Spec.Derivation}
    (h : p.Models ts d) : p.status = d.status := by
  have hs : p.utf.size = d.bytes.length := by rw [← h.1]; cases p.utf <;> rfl
  simp only [Parser.status, Spec.Derivation.status, h.2.1, h.2.2, hs]
  have pos : (Spec.compact d.scan).position = d.scan.position := by cases d.scan <;> rfl
  have done : (Spec.compact d.scan).terminal = d.scan.terminal := by cases d.scan <;> rfl
  have size : (Spec.compact d.scan).size = d.scan.size := by cases d.scan <;> rfl
  rw [pos, done, size]
  simp only [Spec.compactWriter, Spec.Document.currentIndex, Spec.Document.index]
  cases d.document.current <;> simp only <;> first | rfl | (split <;> rfl)

/-- The fusion law quantifies over arbitrary event consumers. It avoids
allocating the intermediate byte, glyph, syntax and event sequences. -/
theorem pipeline_refines (v : Vocab) (ts : Tools) (m : Mode) (k : Sink A Event) (a : A)
    (xs : List Octet) :
    let p := new v ts m
    let result := p.unpack (xs.foldl (pipeline ts k) (p.pack a))
    let d := Spec.derive ts m xs
    result.1.Models ts d ∧ result.2 = d.events.foldl k a := by
  simp only [new, pack, unpack, Models, pipeline, Rule.push_eq]
  have h := decode_refines.trace_eq .ready xs
  change Prod.map Utf8.pending id _ = Rule.trace Spec.utf8 [] xs at h
  simp only [Spec.derive, ← h, Prod.map, id_eq, ← Spec.read_word, ← Spec.write_word, and_self]

def foldChunks (p : Parser) (k : Sink A Event) (a : A) (chunks : List (Array TokenId)) :
    Parser × A :=
  chunks.foldl (fun (p, a) ids => p.feedWith k a ids) (p, a)

def optionalEnd (p : Parser) (k : Sink A Event) (a : A) (ending : Option End) : Parser × A :=
  match ending with
  | none => (p, a)
  | some r => p.finishWith k a r

def flatten (chunks : List (Array TokenId)) : List TokenId := chunks.flatMap Array.toList

theorem foldChunks_eq (p : Parser) (k : Sink A Event) (a : A) (chunks : List (Array TokenId)) :
    p.foldChunks k a chunks =
      p.unpack ((Spec.expand p.vocab (flatten chunks)).foldl (pipeline p.tools k) (p.pack a)) := by
  induction chunks generalizing p a with
  | nil => rfl
  | cons ids xs ih =>
    simp only [foldChunks, List.foldl_cons] at *
    rw [feedWith, fastPipeline_eq, Vocab.feed_eq]
    simp only [flatten, List.flatMap_cons, Spec.expand, List.flatMap_append, List.foldl_append]
    exact ih _ _

theorem optionalEnd_eq (p : Parser) (k : Sink A Event) (a : A) (ending : Option End) :
    p.optionalEnd k a ending =
      p.unpack ((Spec.terminate ending).foldl (pipeline p.tools k) (p.pack a)) := by
  cases ending <;> rfl

theorem foldChunks_correct (v : Vocab) (ts : Tools) (m : Mode) (k : Sink A Event) (a : A)
    (chunks : List (Array TokenId)) (ending : Option End) :
    let q := (new v ts m).foldChunks k a chunks
    let final := q.1.optionalEnd k q.2 ending
    let d := Spec.run v ts m (flatten chunks) ending
    final.1.Models ts d ∧ final.2 = d.events.foldl k a := by
  simp only [foldChunks_eq, optionalEnd_eq]
  have h := pipeline_refines v ts m k a (Spec.expand v (flatten chunks) ++ Spec.terminate ending)
  simp only [List.foldl_append] at h
  exact h

theorem feed_append (p : Parser) (k : Sink A Event) (a : A) (xs ys : Array TokenId) :
    p.feedWith k a (xs ++ ys) =
    let q := p.feedWith k a xs
    q.1.feedWith k q.2 ys := by
  simp only [feedWith, ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  rfl

end Parser

theorem observe_correct (v : Vocab) (ts : Tools) (ids : Array TokenId) (m : Mode)
    (e : Option End) :
    observe v ts ids m e = (Spec.run v ts m ids.toList e).result ts := by
  have h := Parser.foldChunks_correct v ts m Output.add {} [ids] e
  simp only [Parser.foldChunks, Parser.flatten, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.foldl_cons, List.foldl_nil] at h
  have obs := Spec.observe_events v ts m ids.toList e
  cases e <;> simp only [Parser.optionalEnd] at h <;>
    simp only [observe, Parser.feedRuns_eq _ _ Output.compatible, Spec.Derivation.result, h.2, h.1.status, obs]

/-- Actual batch entry point. No premises about token validity, tool
schemas, message syntax, UTF-8, JSON or how far generation progressed. -/
theorem parse_correct (v : Vocab) (ts : Tools) (ids : Array TokenId) (m : Mode) (r : End) :
    parse v ts ids m r = (Spec.run v ts m ids.toList (some r)).result ts :=
  observe_correct v ts ids m (some r)

end DeepSeek
