import Glimmer.Event

namespace Glimmer

/-- All counters are per assistant turn. A terminal status does not by itself
mean that the last call is complete. -/
structure Status where
  zone : Zone
  terminal : Bool
  reason : Option End
  fault : Option Fault
  closed : Nat
  current : Option Nat
  heldChars : Nat
  heldBytes : Nat
  deriving Inhabited, BEq, Repr

/-- Diagnostics are independent of structural completion. -/
inductive Issue where
  | unknownTool
  | differentRecipient
  | duplicate (key : String)
  | unexpected (key : String)
  | typeMismatch (key : String)
  | recovered (key : String)
  | missing (key : String)
  deriving Inhabited, BEq, Repr

/-- Preview of the field still in progress. Its raw bytes are never used as
executable arguments. Discard the preview only when that field ends. -/
structure Preview where
  key : String
  raw : String := ""
  deriving Inhabited, BEq, Repr

structure Call where
  index : Nat
  info : CallInfo
  arguments : String := ""
  complete : Bool := false
  issues : Array Issue := #[]
  preview : Option Preview := none
  deriving Inhabited, BEq, Repr

def Call.beginCall (index : Nat) (info : CallInfo) : Call :=
  let unknown := if info.registered then #[] else #[Issue.unknownTool]
  let issues := if info.aligned then unknown else unknown.push .differentRecipient
  { index, info, issues }

def Call.record (c : Call) (e : Event) : Call :=
  if c.complete then c
  else
    let next := { c with arguments := c.arguments ++ e.arguments }
    match e with
    | .field _ key _ _ extra =>
      { next with preview := some {key}
                  issues := if extra then c.issues.push (.unexpected key) else c.issues }
    | .raw _ _ s =>
      { next with preview := c.preview.map (fun p => {p with raw := p.raw ++ s}) }
    | .endField _ key _ _ mismatch recovered =>
      let bad := if mismatch then c.issues.push (.typeMismatch key) else c.issues
      { next with preview := none, issues := if recovered then bad.push (.recovered key) else bad }
    | .duplicate _ key => { next with issues := c.issues.push (.duplicate key) }
    | .close _ _ missing =>
      { next with complete := true, issues := c.issues ++ (missing.map Issue.missing).toArray }
    | _ => next

/-- This accumulator is optional. A streaming service can instead consume
the emitted events and retain nothing except its parser. -/
structure Output where
  reasoning : String := ""
  content : String := ""
  commentary : String := ""
  answer : String := ""
  calls : Array Call := #[]
  sealedCount : Nat := 0
  deriving Inhabited, BEq, Repr

namespace Output

def blockClosed (o : Output) (i : Nat) : Bool := i < o.sealedCount

/-- Candidate for the caller's schema and authorization checks. -/
def clean (o : Output) (i : Nat) : Bool :=
  o.blockClosed i && o.calls[i]?.any (fun c => c.complete && c.issues.isEmpty)

def addText (o : Output) (channel : Channel) (s : String) : Output :=
  match channel with
  | .reasoning => { o with reasoning := o.reasoning ++ s }
  | .commentary => { o with content := o.content ++ s, commentary := o.commentary ++ s }
  | .user | .plain => { o with content := o.content ++ s, answer := o.answer ++ s }
  | .developer | .trailing => o

def add (o : Output) (e : Event) : Output :=
  match e with
  | .text ch s => o.addText ch s
  | .start i info => { o with calls := o.calls.push (Call.beginCall i info) }
  | .seal n => { o with sealedCount := max o.sealedCount n }
  | .field i .. | .commitString i .. | .raw i .. | .endField i .. | .duplicate i .. | .close i .. =>
    { o with calls := o.calls.modify i (fun c => c.record e) }

def consume (o : Output) (es : Array Event) : Output := es.foldl add o

end Output

structure Result where
  output : Output
  status : Status
  deriving Inhabited, BEq, Repr

end Glimmer
