import DeepSeek.Input

/-!
Terminals and productions for a single assistant continuation. In a
structural marker the middle atom must be token 128825. The '<', slash,
space, tag name and '>' may occur at any byte offset within a BPE piece.
-/
namespace DeepSeek

inductive Span where
  | content | value
  deriving Inhabited, Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

def callsStart : Word := .char '<' :: .marker .dsml :: letters " calls>"
def framedStart : Word := .char '\n' :: .char '\n' :: callsStart
def parameterEnd : Word := .char '<' :: .char '/' :: .marker .dsml :: letters " parameter>"

/-- The longer spelling consumes exactly two framing line feeds. -/
def Span.candidate (k : Span) (xs : Word) : Bool :=
  match k with
  | .content => xs.isPrefixOf framedStart || xs.isPrefixOf callsStart
  | .value => xs.isPrefixOf parameterEnd

def Span.matched (k : Span) (xs : Word) : Bool :=
  match k with
  | .content => xs == framedStart || xs == callsStart
  | .value => xs == parameterEnd

inductive Expect where
  | firstInvoke | nextInvoke | parameter
  deriving Inhabited, Repr, DecidableEq, BEq

inductive Zone where
  | thinking | content | tag (expected : Expect) | value | afterBlock
  deriving Inhabited, Repr, DecidableEq, BEq

def Span.zone : Span → Zone
  | .content => .content
  | .value => .value

inductive Fault where
  | invalidToken (id : TokenId)
  | invalidUtf8
  | unexpectedThinkingMarker
  | invalidTag
  | trailingContent
  | incompleteUtf8
  | incompleteReasoning
  | incompleteMarker
  | incompleteTool
  deriving Inhabited, Repr, DecidableEq, BEq

structure Exit where
  zone : Zone
  reason : Option End := none
  fault : Option Fault := none
  heldAtoms : Nat := 0
  heldBytes : Nat := 0
  deriving Inhabited, Repr, BEq

inductive Channel where
  | reasoning | content
  deriving Inhabited, Repr, DecidableEq, BEq

/-- `unspecified` is a compatibility extension. Canonical DSML is explicit. -/
inductive Flag where
  | string | json | unspecified
  deriving Inhabited, Repr, DecidableEq, BEq

/-- Structural word before tool lookup, type checking and JSON serialization. -/
inductive Item where
  | text (channel : Channel) (s : String)
  | invoke (name : String)
  | parameter (key : String) (flag : Flag)
  | data (s : String)
  | endParameter
  | endInvoke
  | endBlock
  deriving Inhabited, Repr, BEq

def Span.send (k : Span) (s : String) : List Item :=
  if s.isEmpty then [] else
    match k with
    | .content => [.text .content s]
    | .value => [.data s]

def Span.boundary : Span → Expect × List Item
  | .content => (.firstInvoke, [])
  | .value => (.parameter, [.endParameter])

namespace Grammar

@[inline] def ws (a : Char) : Bool := a == ' ' || a == '\t' || a == '\n' || a == '\r'

def invokePrefix := " invoke name=\""
def parameterPrefix := " parameter name=\""
def stringTail := "\" string=\"true\""
def jsonTail := "\" string=\"false\""

/-- Remove one literal prefix. Attributes in this dialect have no XML
entity decoding or backslash escaping. -/
def strip (head xs : List Char) : Option (List Char) :=
  if head.isPrefixOf xs then some (xs.drop head.length) else none

def named (s : String) : Option String := do
  let rest ← strip invokePrefix.toList s.toList
  let '"' :: rev := rest.reverse | none
  guard (!rev.isEmpty)
  return String.ofList rev.reverse

def field (s : String) : Option (String × Flag) := do
  let rest ← strip parameterPrefix.toList s.toList
  let rev := rest.reverse
  if let some key := strip stringTail.toList.reverse rev then
    return (String.ofList key.reverse, .string)
  if let some key := strip jsonTail.toList.reverse rev then
    return (String.ofList key.reverse, .json)
  let '"' :: key := rev | none
  let name := String.ofList key.reverse
  guard (!name.contains "\" string=")
  return (name, .unspecified)

/-- A tag is recognized at its final '>'. Whitespace is allowed between
tags. The name of the invocation, not the next parameter, starts its call. -/
inductive Tag where
  | gap | angle | slash
  | body (closing : Bool) (s : String)
  deriving Inhabited, Repr, BEq

def Tag.size : Tag → Nat
  | .gap => 0
  | .angle => 1
  | .slash => 2
  | .body b s => (if b then 3 else 2) + s.length

inductive Production where
  | more (t : Tag)
  | invoke (name : String)
  | parameter (key : String) (flag : Flag)
  | endInvoke
  | endBlock
  | invalid

def closeTag (e : Expect) (closing : Bool) (s : String) : Production :=
  match e, closing with
  | .firstInvoke, false | .nextInvoke, false =>
    match named s with
    | some n => .invoke n
    | none => .invalid
  | .nextInvoke, true => if s == " calls" then .endBlock else .invalid
  | .parameter, false =>
    match field s with
    | some (k, f) => .parameter k f
    | none => .invalid
  | .parameter, true => if s == " invoke" then .endInvoke else .invalid
  | .firstInvoke, true => .invalid

/-- A greater-than sign inside a name, without a preceding double quote,
is data. At an ambiguous quote followed by '>' the first terminator wins. -/
def interior (s : String) : Bool :=
  s.back != '"' && (s.startsWith invokePrefix || s.startsWith parameterPrefix)

def tag (e : Expect) : Tag → Atom → Production
  | .gap, .char c =>
    if ws c then .more .gap else if c == '<' then .more .angle else .invalid
  | .angle, .char '/' => .more .slash
  | .angle, .marker .dsml => .more (.body false "")
  | .slash, .marker .dsml => .more (.body true "")
  | .body b s, .char c =>
    if c == '>' && (b || !interior s) then closeTag e b s
    else .more (.body b (s.push c))
  | .body b s, .marker m => .more (.body b (s ++ m.text))
  | _, _ => .invalid

def error (z : Zone) (n : Nat) (f : Fault) : Exit :=
  { zone := z, heldAtoms := n, fault := some f }

/-- At a true end an ordinary possible prefix such as LF or '<' belongs
to content. A partial dedicated control or a partial value stays withheld. -/
def stop (z : Zone) (held : Word) (size : Nat) (r : End) (bytes : Nat) : Exit × List Item :=
  let finish := fun (n : Nat) (f : Option Fault) (out : List Item) =>
    (({ zone := z, reason := some r, heldAtoms := n, heldBytes := bytes
        fault := if bytes > 0 then some .incompleteUtf8 else f } : Exit), out)
  match z with
  | .thinking => finish 0 (some .incompleteReasoning) []
  | .content =>
    if held.contains (.marker .dsml) then finish size (some .incompleteMarker) []
    else finish 0 none (Span.content.send (spell held))
  | .tag _ | .value => finish size (some .incompleteTool) []
  | .afterBlock => finish 0 none []

end Grammar
end DeepSeek
