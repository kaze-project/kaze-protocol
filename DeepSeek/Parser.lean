import DeepSeek.Engine
import DeepSeek.Batch
import DeepSeek.Result

/-!
Native single-turn API. Start *after* the assistant prompt. The selected
mode says which side of the reasoning boundary the prompt already reached.
-/
namespace DeepSeek
open Kaze
open Glimmer (Utf8)

structure Parser where
  vocab : Vocab
  tools : Tools
  utf : Utf8 := .ready
  reader : Reader
  writer : Writer := Writer.start

namespace Parser

def new (vocab : Vocab) (tools : Tools := []) (mode : Mode := .thinking) : Parser :=
  { vocab, tools, reader := Reader.start mode }

/-- Read only the last prompt ID. Prompt text never enters the output. -/
def fromPrompt? (v : Vocab) (tools : Tools) (prompt : Array TokenId) : Option Parser :=
  (Mode.fromPrompt? prompt).map (fun m => new v tools m)

def status (p : Parser) : Status :=
  let t := p.reader.terminal
  { zone := p.reader.position
    terminal := t.isSome
    reason := t.bind (·.reason)
    fault := t.bind (·.fault)
    closed := p.writer.closed
    current := p.writer.current
    heldAtoms := p.reader.size
    heldBytes := (t.map (·.heldBytes)).getD p.utf.size }

variable {A : Type}
@[inline] def pack (p : Parser) (a : A) : Pipeline A := (p.utf, p.reader, p.writer, a)

@[inline] def unpack (p : Parser) (q : Pipeline A) : Parser × A :=
  ({ p with utf := q.1, reader := q.2.1, writer := q.2.2.1 }, q.2.2.2)

/-- Immediately fold events into a caller's accumulator without an event log. -/
@[inline] def feedWith (p : Parser) (k : Sink A Event) (a : A) (ids : Array TokenId) : Parser × A :=
  p.unpack (ids.foldl (p.vocab.feedId (fastPipeline p.tools k)) (p.pack a))

@[inline] def finishWith (p : Parser) (k : Sink A Event) (a : A) (r : End := .eof) :
    Parser × A :=
  p.unpack (pipeline p.tools k (p.pack a) (.finish r))

/-- Like `feedWith` with consecutive payloads in an ordinary piece joined.
For a `Compatible` sink the two results are equal. -/
@[inline] def feedRuns (p : Parser) (k : Sink A Event) (a : A) (ids : Array TokenId) : Parser × A :=
  p.unpack (ids.foldl (runId p.vocab p.tools k) (p.pack a))

/-- Only the deltas produced by this chunk. Empty chunks are allowed. -/
def feed (p : Parser) (ids : Array TokenId) : Parser × Array Event :=
  let (q, b) := p.feedRuns Batch.add {} ids
  (q, b.flush)

/-- Supply the actual stop condition once. The first terminal result wins. -/
def finish (p : Parser) (r : End := .eof) : Parser × Array Event :=
  let (q, b) := p.finishWith Batch.add {} r
  (q, b.flush)

end Parser

/-- Materialize a complete observation. Pass `none` to inspect a live prefix. -/
def observe (v : Vocab) (tools : Tools) (ids : Array TokenId)
    (mode : Mode := .thinking) (ending : Option End := none) : Result :=
  let (p, o) := (Parser.new v tools mode).feedRuns Output.add {} ids
  match ending with
  | none => ⟨o, p.status⟩
  | some r =>
    let (q, out) := p.finishWith Output.add o r
    ⟨out, q.status⟩

def parse (v : Vocab) (tools : Tools) (ids : Array TokenId)
    (mode : Mode := .thinking) (reason : End := .eof) : Result :=
  observe v tools ids mode (some reason)

end DeepSeek
