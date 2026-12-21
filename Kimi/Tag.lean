import Glimmer.Json
import Kimi.Input

/-! XTML header terminals. Control spelling never participates in this
grammar. These functions receive only the ordinary text between two IDs. -/
namespace Kimi

abbrev Tools := List String

inductive Ty where
  | string | number | boolean | object | array | null
  deriving BEq, Repr, DecidableEq, Inhabited

def Ty.name : Ty → String
  | .string => "string"
  | .number => "number"
  | .boolean => "boolean"
  | .object => "object"
  | .array => "array"
  | .null => "null"

def Ty.ofName? : String → Option Ty
  | "string" => some .string
  | "number" => some .number
  | "boolean" => some .boolean
  | "object" => some .object
  | "array" => some .array
  | "null" => some .null
  | _ => none

def Ty.accepts : Ty → Option Glimmer.Kind → Bool
  | .string, some .string | .number, some .number | .number, some .integer
  | .boolean, some .boolean | .object, some .object | .array, some .array
  | .null, some .null => true
  | _, _ => false

/-- Either a single typed member or the alternate whole-JSON call body. -/
inductive Source where
  | field (key : String) (ty : Ty)
  | json
  deriving BEq, Repr, DecidableEq, Inhabited

def Source.ty : Source → Ty
  | .field _ t => t
  | .json => .object

def Source.quoted (src : Source) : Bool := src.ty == .string

namespace Tag

/-- A pending entity begins with '&' and has at most five characters.
Unrecognized or incomplete entities stay literal. Never decode twice. -/
@[inline] def entity (state : String × String) (c : Char) : String × String :=
  let (s, p) := state
  if c == '&' then (s ++ p, "&")
  else if p.isEmpty then (s.push c, "")
  else if c == ';' && p == "&amp" then (s.push '&', "")
  else if c == ';' && p == "&quot" then (s.push '"', "")
  else if p.length < 5 then (s, p.push c)
  else ((s ++ p).push c, "")

def unescape (s : String) : String :=
  let (out, pending) := s.foldl entity ("", "")
  out ++ pending

/-- Build the quoted pieces backwards. Every accepted header has at
most four quotes. A fifth makes the result [] permanently. -/
@[inline] def splitPart (parts : List String) (c : Char) : List String :=
  match parts with
  | [] => []
  | s :: ss =>
    if c == '"' then
      if ss.length < 4 then "" :: s :: ss else []
    else s.push c :: ss

def parts (s : String) := (s.foldl splitPart [""]).reverse

/-- Index is wire metadata, never the slot into which an update is written.
A missing or nonconsecutive index is diagnosed on the call itself. -/
def call? (s : String) : Option (String × Option String) := do
  let (name, index) ← match parts s with
    | ["call tool=", n, ""] => some (n, none)
    | ["call tool=", n, " index=", i, ""] => some (n, some (unescape i))
    | _ => none
  guard (!name.isEmpty)
  return (unescape name, index)

def field? (s : String) : Option (String × Ty) := do
  let ["argument key=", key, " type=", ty, ""] := parts s | none
  return (unescape key, ← Ty.ofName? (unescape ty))

def assistant (s : String) : Bool :=
  s == "message role=\"assistant\"" ||
    match parts s with
    | ["message role=", "assistant", " name=", _, ""] => true
    | _ => false

end Tag
end Kimi
