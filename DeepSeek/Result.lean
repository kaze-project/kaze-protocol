import DeepSeek.Event

namespace DeepSeek

structure Status where
  zone : Zone
  terminal : Bool
  reason : Option End
  fault : Option Fault
  closed : Nat
  current : Option Nat
  heldAtoms : Nat
  heldBytes : Nat
  deriving Inhabited, Repr, BEq

def Status.blockClosed (s : Status) : Bool := s.zone == .afterBlock

/-- Distinguish a positive stop signal from an arbitrary end of available data. -/
def Status.normalEnd (s : Status) : Bool :=
  s.terminal && s.fault.isNone && (s.reason == some .eos || s.reason == some .stop)

structure Preview where
  key : String
  flag : Flag
  raw : String := ""
  deriving Inhabited, Repr, BEq

structure Call where
  index : Nat
  info : CallInfo
  arguments : String := ""
  closed : Bool := false
  valuesValid : Bool := false
  issues : Array Issue := #[]
  preview : Option Preview := none
  deriving Inhabited, Repr, BEq

/-- True for a closed invocation with a decodable object, even if unregistered. -/
def Call.complete (c : Call) : Bool := c.closed && c.valuesValid

/-- Opt in to materializing the JSON tree only after a complete close.
Even a prefix that happens to be decodable is withheld until then. -/
def Call.object? (c : Call) : Option Json :=
  if c.complete then
    match Glimmer.Json.parse c.arguments with
    | .ok (.obj fields) => some (.obj fields)
    | _ => none
  else none

def Call.clean (c : Call) : Bool := c.complete && c.info.registered && c.issues.isEmpty

def Call.beginCall (i : Nat) (info : CallInfo) : Call :=
  { index := i, info, arguments := "{", issues := (Event.start i info).issues.toArray }

def Call.record (c : Call) (e : Event) : Call :=
  if c.closed then c
  else
    let next := { c with arguments := c.arguments ++ e.arguments
                         issues := c.issues ++ e.issues.toArray }
    match e with
    | .field _ key flag .. => { next with preview := some {key, flag} }
    | .data _ _ s => { next with preview := c.preview.map (fun p => {p with raw := p.raw ++ s}) }
    | .endField .. => { next with preview := none }
    | .close _ valid _ => { next with closed := true, valuesValid := valid }
    | _ => next

/-- Optional materialized output. A deltas-only service does not retain this. -/
structure Output where
  reasoning : String := ""
  content : String := ""
  calls : Array Call := #[]
  sealedCount : Nat := 0
  deriving Inhabited, Repr, BEq

namespace Output

def blockClosed (o : Output) (i : Nat) : Bool := i < o.sealedCount

def add (o : Output) (e : Event) : Output :=
  match e with
  | .text .reasoning s => { o with reasoning := o.reasoning ++ s }
  | .text .content s => { o with content := o.content ++ s }
  | .start i info => { o with calls := o.calls.push (Call.beginCall i info) }
  | .seal n => { o with sealedCount := max o.sealedCount n }
  | .field i .. | .data i .. | .endField i .. | .duplicate i .. | .close i .. =>
    { o with calls := o.calls.modify i (fun c => c.record e) }

def consume (o : Output) (es : Array Event) : Output := es.foldl add o

end Output

structure Result where
  output : Output
  status : Status
  deriving Inhabited, Repr, BEq

/-- Conservative per-call candidate for downstream schema and permission
checks. Neither the parser nor its registry authorizes execution. -/
def Result.candidate (r : Result) (i : Nat) : Bool :=
  r.status.normalEnd && r.output.blockClosed i && r.output.calls[i]?.any Call.clean

/-- Retrieve a checked name and object for downstream validation. -/
def Result.candidate? (r : Result) (i : Nat) : Option (CallInfo × Json) :=
  if r.candidate i then
    r.output.calls[i]?.bind (fun c => c.object?.map (fun j => (c.info,j)))
  else none

end DeepSeek
