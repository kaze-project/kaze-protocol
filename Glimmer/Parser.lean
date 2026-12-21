import Glimmer.Utf8
import Glimmer.Reader
import Glimmer.Emit
import Glimmer.Result
import Glimmer.Batch

namespace Glimmer
open Kaze

/-- A single request. The vocabulary is immutable and can be shared across
all requests. `tools` is fixed for the whole turn. -/
structure Parser where
  vocab : Vocab
  tools : Tools
  utf : Utf8 := .ready
  reader : Reader := Reader.start
  writer : Writer := Writer.start

namespace Parser

def new (vocab : Vocab) (tools : Tools := []) : Parser := { vocab, tools }

def status (p : Parser) : Status :=
  let terminal := p.reader.terminal
  { zone := p.reader.position
    terminal := terminal.isSome
    reason := terminal.bind (·.reason)
    fault := terminal.bind (·.fault)
    closed := p.writer.closed
    current := p.writer.current
    heldChars := (terminal.map (·.heldChars)).getD p.reader.pending.length
    heldBytes := (terminal.map (·.heldBytes)).getD p.utf.size }

variable {A : Type}
abbrev Pipeline (A : Type) := Utf8 × Reader × Writer × A

@[inline] def pipeline (ts : Tools) (k : Sink A Event) : Sink (Pipeline A) Octet :=
  Rule.push Utf8.step (Rule.push Reader.step (Rule.push (Writer.step ts) k))

@[inline] def pack (p : Parser) (a : A) : Pipeline A := (p.utf, p.reader, p.writer, a)

@[inline] def unpack (p : Parser) (q : Pipeline A) : Parser × A :=
  ({ p with utf := q.1, reader := q.2.1, writer := q.2.2.1 }, q.2.2.2)

/-- Fold the new events straight into a caller-supplied sink. Do not keep a
reference to old accumulators if exclusive update of large strings is desired. -/
@[inline] def feedWith (p : Parser) (k : Sink A Event) (a : A) (ids : Array TokenId) : Parser × A :=
  p.unpack (ids.foldl (p.vocab.feedId (pipeline p.tools k)) (p.pack a))

/-- Pass an explicit end only once generation has stopped. If an EOS/EOT or
a syntax error has already terminated the turn this is observationally inert. -/
@[inline] def finishWith (p : Parser) (k : Sink A Event) (a : A) (reason : End := .eof) :
    Parser × A :=
  p.unpack (pipeline p.tools k (p.pack a) (.ctrl (.finish reason)))

/-- All deltas since the last feed. Empty input is valid. -/
def feed (p : Parser) (ids : Array TokenId) : Parser × Array Event :=
  let (q, b) := p.feedWith Batch.add {} ids
  (q, b.flush)

def finish (p : Parser) (reason : End := .eof) : Parser × Array Event :=
  let (q, b) := p.finishWith Batch.add {} reason
  (q, b.flush)

end Parser

/-- Batch API, using the same online core and no intermediate event log. -/
def parse (v : Vocab) (tools : Tools) (ids : Array TokenId) (reason : End := .eof) : Result :=
  let (p, o) := (Parser.new v tools).feedWith Output.add {} ids
  let (q, out) := p.finishWith Output.add o reason
  ⟨out, q.status⟩

end Glimmer
