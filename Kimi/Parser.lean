import Kimi.Reader
import Kimi.Writer
import Kimi.Batch
import Kimi.Result
import Kimi.Vocab
import Kimi.Tools

namespace Kimi
open Kaze
open Glimmer (Utf8)

/-- A turn shares the vocabulary. Pass the prompt's prefill mode when
known. The default is that of the official K3.1 Pro generation prompt. -/
structure Parser where
  vocab : Vocab
  tools : Tools
  utf : Utf8 := .ready
  reader : Reader
  writer : Writer := Writer.start

namespace Parser

def new (vocab : Vocab) (tools : Tools := []) (mode : Mode := .thinking) : Parser :=
  {vocab, tools, reader := .start mode}

def status (p : Parser) : Status :=
  let x := p.reader.position
  let n := if p.reader.terminal || x.zone == .messageClosed then x.heldBytes else p.utf.size
  {x with terminal := p.reader.terminal, heldBytes := n, closed := p.writer.closed,
          current := p.writer.current}

variable {A : Type}
abbrev Pipeline (A : Type) := Utf8 × Reader × Writer × A

@[inline] def consume (ts : Tools) (k : Sink A Event) : Sink (Reader × Writer × A) Part :=
  Kaze.Rule.push Reader.step (Kaze.Rule.push (Writer.step ts) k)

@[inline] def pack (p : Parser) (a : A) : Pipeline A := (p.utf, p.reader, p.writer, a)

@[inline] def unpack (p : Parser) (q : Pipeline A) : Parser × A :=
  ({p with utf := q.1, reader := q.2.1, writer := q.2.2.1}, q.2.2.2)

/-- Direct sink interface without an event array. A sink can observe
uncoalesced data runs within each token. -/
@[inline] def feedWith (p : Parser) (k : Sink A Event) (a : A) (ids : Array TokenId) :
    Parser × A :=
  p.unpack (ids.foldl (Decode.feedId p.vocab (consume p.tools k)) (p.pack a))

@[inline] def finishWith (p : Parser) (k : Sink A Event) (a : A) (reason : End := .eof) :
    Parser × A :=
  p.unpack (Decode.push (consume p.tools k) (p.pack a) (.ctrl (.finish reason)))

/-- All new events, ready to publish. Empty chunks are allowed. -/
def feed (p : Parser) (ids : Array TokenId) : Parser × Array Event :=
  let (q, b) := p.feedWith Batch.add {} ids
  (q, b.flush)

/-- Explicit end of generation. A prior in-band end or fault wins. -/
def finish (p : Parser) (reason : End := .eof) : Parser × Array Event :=
  let (q, b) := p.finishWith Batch.add {} reason
  (q, b.flush)

end Parser

/-- One shot, folding straight into a result with no intermediate event log. -/
def parse (v : Vocab) (tools : Tools) (ids : Array TokenId) (mode : Mode := .thinking)
    (reason : End := .eof) : Result :=
  let (p, out) := (Parser.new v tools mode).feedWith Output.add {} ids
  let (q, out) := p.finishWith Output.add out reason
  ⟨out, q.status⟩

end Kimi
