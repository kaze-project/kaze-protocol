import Glimmer.Grammar
import Glimmer.Schema

namespace Glimmer

/-- Stable, single-assignment metadata of an invoke. -/
structure CallInfo where
  name : String
  emitted : String
  recipient : String
  registered : Bool
  aligned : Bool
  deriving Inhabited, BEq, Repr

def Tools.describe (tools : Tools) (recipient emitted : String) : CallInfo :=
  let name := Tools.normalize tools emitted
  { name, emitted, recipient
    registered := (Tools.lookup tools name).isSome
    aligned := recipient == "tool" || Tools.normalize tools recipient == name }

/-- Events are private to a single assistant turn. `start` is emitted at the
end of the invoke *opening* tag, `close` at the invoke *closing* tag, and
`seal n` confirms a block boundary after the first n invocations. -/
inductive Event where
  | text (channel : Channel) (text : String)
  | start (index : Nat) (call : CallInfo)
  | field (index : Nat) (key : String) (first stream unexpected : Bool)
  /-- A previously ambiguous value must now be raw text. Open its quote
  and catch up on the previously previewed, uncommitted data. -/
  | commitString (index : Nat) (prior : String)
  | raw (index : Nat) (stream : Bool) (text : String)
  | endField (index : Nat) (key : String) (kind : Kind) (suffix : String)
      (mismatch recovered : Bool)
  | duplicate (index : Nat) (key : String)
  | close (index : Nat) (empty : Bool) (missing : List String)
  | seal (count : Nat)
  deriving BEq, Repr, Inhabited

namespace Event

def index? : Event → Option Nat
  | .start i _ | .field i .. | .commitString i .. | .raw i .. | .endField i .. | .duplicate i .. | .close i .. => some i
  | .text .. | .seal _ => none

def fieldPrefix (key : String) (first : Bool) : String :=
  (if first then "{" else ", ") ++ JsonText.quote key ++ ": "

/-- Concatenate these deltas per index. They are prefixes of a JSON object
and need not yet constitute a parseable value. -/
def arguments : Event → String
  | .field _ key first stream _ => fieldPrefix key first ++ (if stream then "\"" else "")
  | .commitString _ prior => "\"" ++ JsonText.escape prior
  | .raw _ true s => JsonText.escape s
  | .endField _ _ _ tail _ _ => tail
  | .close _ empty _ => if empty then "{}" else "}"
  | _ => ""

def argumentAt (i : Nat) (e : Event) : String :=
  if e.index? == some i then e.arguments else ""

end Event
end Glimmer
