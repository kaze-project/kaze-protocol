import Glm53.Input
import Glimmer.Schema

namespace Glm53

export Glimmer (Json Tool Tools Kind Hint Encoded)

def Tools.parse := Glimmer.Tools.parse
def Tools.fromJson := Glimmer.Tools.fromJson
def Json.parse := Glimmer.Json.parse

/-- Resolve exact tool names for this turn. GLM has no recipient routing
or alias normalization. -/
def schemaOf (ts : Tools) (name : String) : Json :=
  ((Glimmer.Tools.lookup ts name).map (·.parameters)).getD .null

def registered (ts : Tools) (name : String) : Bool := (Glimmer.Tools.lookup ts name).isSome

inductive Plan where
  | string | json | infer
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited, Repr

structure Property where
  hint : Hint
  unexpected : Bool
  deriving BEq, Inhabited, Repr

namespace Property

/-- The GLM template leaves the schema alone. Additional properties are
permitted by default. A missing hint is ambiguous, even for a quoted value. -/
def get (root : Json) (key : String) : Property :=
  let obj := Glimmer.Schema.resolve root Glimmer.Schema.depth root
  match (obj.getObjValD "properties").lookup key with
  | some p => ⟨Glimmer.Schema.inferTypes root p, false⟩
  | none =>
    match obj.getObjValD "additionalProperties" with
    | .obj a => ⟨Glimmer.Schema.inferTypes root (.obj a), false⟩
    | .bool false => ⟨none, true⟩
    | _ => ⟨none, false⟩

def plan (p : Property) : Plan :=
  if Glimmer.Hint.onlyString p.hint then .string
  else if p.hint.isSome && !Glimmer.Hint.hasString p.hint then .json
  else .infer

/-- The template *never* adds quotes around a string. Without a schema,
even a raw spelling like '"abc"' must retain the two quote characters. -/
def alternatives (p : Property) : Hint :=
  p.hint.or (some [.string, .integer, .number, .boolean, .array, .object, .null])

def mismatch (p : Property) (k : Kind) : Bool := !Glimmer.Hint.admits p.hint k

/-- A template integer is unpadded and zero has no sign. When a string
can also be sent, keep the only source spelling that could produce it.
Unrestricted JSON numbers have different rendering rules. -/
def disambiguate (p : Property) (raw : String) (v : Encoded) : Encoded :=
  if v.kind == .integer && p.mismatch .number && (v.json != raw || raw == "-0") then
    ⟨.string, Glimmer.JsonText.quote raw⟩
  else v

end Property

namespace JsonPrefix

open Glimmer.JsonText

/-- There are n + 1 hex digits left. An unpaired low surrogate
(DC00..DFFF) is impossible, and only that range can finish a pair.
Checking the interval now avoids committing a prefix like `\uDC`. -/
def hexPossible (n a : Nat) (low : Bool) : Bool :=
  match n with
  | 0 => (0xdc0 ≤ a && a < 0xe00) == low
  | 1 => (0xdc ≤ a && a < 0xe0) == low
  | 2 => !low || a == 0xd
  | _ => !low || a == 0

def viable (s : Cursor) : Bool :=
  match s.phase with
  | .error | .keyword [] => false
  | .str _ (.hex n a low) => hexPossible n a low
  | _ => true

end JsonPrefix

inductive Channel where
  | reasoning | content
  deriving BEq, DecidableEq, Inhabited, Repr

inductive Zone where
  | reasoning | content | name | arguments | key | beforeValue | value | afterCall
  deriving BEq, DecidableEq, Inhabited, Repr

structure Halt where
  reason : Option End := none
  fault : Option Fault := none
  heldBytes : Nat := 0
  deriving BEq, DecidableEq, Inhabited, Repr

structure Status where
  zone : Zone
  terminal : Bool
  reason : Option End
  fault : Option Fault
  closed : Nat
  current : Option Nat
  heldBytes : Nat
  /-- Name prefix or key pending its next delimiter. -/
  pending : String
  deriving BEq, DecidableEq, Inhabited, Repr

inductive Issue where
  | unknownTool
  | duplicate (key : String)
  | unexpected (key : String)
  | typeMismatch (key : String)
  | missing (key : String)
  deriving BEq, DecidableEq, Inhabited, Repr

/-- The three possible meanings of a data event. Each carries raw text.
The first two also contribute to the final JSON string. -/
inductive Delivery where
  | escaped | json | preview
  deriving BEq, DecidableEq, Inhabited, Repr

inductive Event where
  | text (channel : Channel) (text : String)
  | call (index : Nat) (name : String) (registered : Bool)
  | parameter (index : Nat) (key : String) (first : Bool) (plan : Plan) (unexpected : Bool)
  | commitString (index : Nat) (prior : String)
  | data (index : Nat) (delivery : Delivery) (raw : String)
  | endParameter (index : Nat) (key : String) (kind : Kind) (suffix : String) (mismatch : Bool)
  | duplicate (index : Nat) (key : String)
  | close (index : Nat) (missing : List String)
  deriving BEq, Inhabited, Repr

namespace Event

def index? : Event → Option Nat
  | .text .. => none
  | .call i .. | .parameter i .. | .commitString i .. | .data i ..
  | .endParameter i .. | .duplicate i .. | .close i .. => some i

def memberPrefix (key : String) (first : Bool) : String :=
  (if first then "" else ", ") ++ Glimmer.JsonText.quote key ++ ": "

/-- Concatenate for each call index. A data event never retracts any part
of either the argument object or the raw spelling. -/
def arguments : Event → String
  | .call .. => "{"
  | .parameter _ k first plan _ => memberPrefix k first ++ (if plan == .string then "\"" else "")
  | .commitString _ raw => "\"" ++ Glimmer.JsonText.escape raw
  | .data _ .escaped s => Glimmer.JsonText.escape s
  | .data _ .json s => s
  | .endParameter _ _ _ tail _ => tail
  | .close .. => "}"
  | _ => ""

end Event

structure Preview where
  key : String
  raw : String := ""
  deriving BEq, Inhabited, Repr

structure Call where
  index : Nat
  name : String
  registered : Bool
  arguments : String
  complete : Bool := false
  issues : Array Issue := #[]
  preview : Option Preview := none
  deriving BEq, Inhabited, Repr

/-- Local checks only. A service must still validate schema and permissions. -/
def Call.clean (c : Call) : Bool := c.complete && c.registered && c.issues.isEmpty

def Call.decoded? (c : Call) : Option Json :=
  if c.complete then (Glimmer.Json.parse c.arguments).toOption else none

structure Output where
  reasoning : String := ""
  content : String := ""
  calls : Array Call := #[]
  deriving BEq, Inhabited, Repr

structure Result where
  output : Output
  status : Status
  deriving BEq, Inhabited, Repr

end Glm53
