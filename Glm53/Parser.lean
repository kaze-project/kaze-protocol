import Glm53.Machine
import Glm53.Output

namespace Glm53
open Kaze
open Glimmer (Utf8)

/-- One turn. Keep the vocabulary shared and the tool registry fixed.
Pass only *new* ids following the generation prompt. -/
structure Parser where
  vocab : Vocab
  tools : Tools
  utf : Utf8 := .ready
  machine : Machine := {}

namespace Parser

def new (vocab : Vocab) (tools : Tools := []) : Parser := {vocab, tools}

def status (p : Parser) : Status :=
  p.machine.mode.status p.machine.closed p.machine.halt p.utf.size

variable {A : Type}
abbrev Pipeline (A : Type) := Utf8 × Machine × A

@[inline] def pack (p : Parser) (a : A) : Pipeline A := (p.utf, p.machine, a)

@[inline] def unpack (p : Parser) (q : Pipeline A) : Parser × A :=
  ({p with utf := q.1, machine := q.2.1}, q.2.2)

@[inline] def pipeline (ts : Tools) (k : Sink A Event) : Sink (Pipeline A) Octet :=
  Kaze.Rule.push decode (Kaze.Rule.push (Machine.step ts) k)

@[inline] def scalars (ts : Tools) (k : Sink A Event) (p : Machine × A) (s : String) :
    Machine × A :=
  s.foldl (fun acc x => Kaze.Rule.push (Machine.step ts) k acc (.char x)) p

/-- A whole, nonempty UTF-8 piece needs just one callback while its role
is fixed. At a JSON failure or a change of delivery mode replay this
piece scalar by scalar, preserving the exact position of that change. -/
@[specialize] def text (ts : Tools) (k : Sink A Event) (p : Machine × A) (s : String) :
    Machine × A :=
  if s.isEmpty then p
  else
    match p with
    | (⟨n,.body ch,none⟩,a) => (⟨n,.body ch,none⟩, k a (.text ch s))
    | (⟨n,.value c (.escaped key),none⟩,a) =>
      (⟨n,.value c (.escaped key),none⟩, k a (.data n .escaped s))
    | (⟨n,.value c (.json key prop q),none⟩,a) =>
      let next := q.run s
      if JsonPrefix.viable next then
        (⟨n,.value c (.json key prop next),none⟩, k a (.data n .json s))
      else scalars ts k p s
    | (⟨n,.value c (.infer key prop raw q),none⟩,a) =>
      let next := q.run s
      if next.forced prop.alternatives then scalars ts k p s
      else (⟨n,.value c (.infer key prop (raw ++ s) next),none⟩, k a (.data n .preview s))
    | (⟨n,.value c .skip,none⟩,a) => (⟨n,.value c .skip,none⟩,a)
    | (⟨n,.key c key,none⟩,a) => (⟨n,.key c (key ++ s),none⟩,a)
    | (⟨n,m,some h⟩,a) => (⟨n,m,some h⟩,a)
    | _ => scalars ts k p s

@[specialize] def bytes (ts : Tools) (k : Sink A Event) (p : Pipeline A) (b : ByteArray) :
    Pipeline A :=
  let slow := fun _ : Unit => b.data.foldl (fun q x => pipeline ts k q (.byte x)) p
  match p.1 with
  | .ready =>
    match String.fromUTF8? b with
    | some s => (.ready, text ts k p.2 s)
    | none => slow ()
  | _ => slow ()

@[inline] def token (v : Vocab) (ts : Tools) (k : Sink A Event) (p : Pipeline A) (id : TokenId) :
    Pipeline A :=
  if id < Vocab.count then
    let l := v.offset id
    let h := v.offset (id+1)
    if l < h ∧ h ≤ v.bytes.size then bytes ts k p (v.bytes.extract l h)
    else pipeline ts k p (.ctrl (.invalid id))
  else pipeline ts k p (.ctrl (control id))

/-- Direct fold for applications that do not need event arrays. Consume
adjacent text/data pieces by concatenation, independently of their size. -/
@[inline] def feedWith (p : Parser) (k : Sink A Event) (a : A) (ids : Array TokenId) : Parser × A :=
  p.unpack (ids.foldl (token p.vocab p.tools k) (p.pack a))

@[inline] def finishWith (p : Parser) (k : Sink A Event) (a : A) (reason : End := .eof) :
    Parser × A :=
  p.unpack (pipeline p.tools k (p.pack a) (.ctrl (.finish reason)))

def feed (p : Parser) (ids : Array TokenId) : Parser × Array Event :=
  let (q, b) := p.feedWith Batch.add {} ids
  (q, b.flush)

def finish (p : Parser) (reason : End := .eof) : Parser × Array Event :=
  let (q, b) := p.finishWith Batch.add {} reason
  (q, b.flush)

end Parser

/-- A single array, including the external end if no earlier boundary won. -/
def parse (v : Vocab) (tools : Tools) (ids : Array TokenId) (reason : End := .eof) : Result :=
  let (p, o) := (Parser.new v tools).feedWith Output.add {} ids
  let (q, out) := p.finishWith Output.add o reason
  ⟨out, q.status⟩

end Glm53
