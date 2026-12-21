import Kaze.Text
import Glimmer.Input
import Glimmer.Spec.Delimiter

/-!
The common grammar terminals and semantic actions. Controls are out of band.
The ATEM notation in the template is *not* XML. Only names are escaped as
attributes. Bodies, including whitespace and ordinary angle brackets, are raw.
-/
namespace Glimmer

inductive Origin where
  | initial | between | explicitStart
  deriving BEq, Repr, DecidableEq, Inhabited

inductive Channel where
  | reasoning | commentary | user | developer | trailing | plain
  deriving BEq, Repr, DecidableEq, Inhabited

inductive Expect where
  | block | firstInvoke | nextInvoke | parameter
  deriving BEq, Repr, DecidableEq, Inhabited

inductive Zone where
  | header (origin : Origin)
  | body (channel : Channel)
  | tag (expect : Expect)
  | value
  deriving BEq, Repr, DecidableEq, Inhabited

inductive Fault where
  | invalidToken (id : TokenId)
  | invalidUtf8
  | invalidHeader
  | invalidTag
  | interruptedTool
  | incompleteHeader
  | incompleteTool
  | incompleteUtf8
  deriving BEq, Repr, DecidableEq, Inhabited

/-- First terminal condition. A closed invoke, a closed ATEM block and a
normal turn end are three separate facts. -/
structure Exit where
  zone : Zone
  reason : Option End := none
  fault : Option Fault := none
  heldChars : Nat := 0
  heldBytes : Nat := 0
  deriving BEq, Repr, DecidableEq, Inhabited

inductive Next where
  | enter (zone : Zone)
  | halt (info : Exit)
  deriving BEq, Repr, Inhabited

/-- The token stream after routing and ATEM recognition, before schema
interpretation. A recovered end parameter is always followed by endInvoke. -/
inductive Item where
  | text (channel : Channel) (s : String)
  | tool (recipient : String)
  | invoke (name : String)
  | param (key : String)
  | data (raw : String)
  | endParam (recovered : Bool)
  | endInvoke
  | endBlock
  deriving BEq, Repr, Inhabited

namespace Grammar

/-- Decode one attribute pass. A decoded '&' never starts a new entity. -/
def decodeAttr (acc : String) : Word → String
  | [] => acc
  | c :: xs =>
    if c = '&' then
      match xs with
      | 'a' :: 'm' :: 'p' :: ';' :: ys => decodeAttr (acc.push '&') ys
      | 'q' :: 'u' :: 'o' :: 't' :: ';' :: ys => decodeAttr (acc.push '"') ys
      | '#' :: '3' :: '9' :: ';' :: ys => decodeAttr (acc.push '\'') ys
      | 'a' :: 'p' :: 'o' :: 's' :: ';' :: ys => decodeAttr (acc.push '\'') ys
      | 'l' :: 't' :: ';' :: ys => decodeAttr (acc.push '<') ys
      | 'g' :: 't' :: ';' :: ys => decodeAttr (acc.push '>') ys
      | ys => decodeAttr (acc.push c) ys
    else decodeAttr (acc.push c) xs

def quoted (q : Char) (xs : Word) : Option String :=
  let body := xs.takeWhile (· != q)
  match xs.drop body.length with
  | _ :: rest => if rest.all Kaze.jsonWhitespace then some (decodeAttr "" body) else none
  | [] => none

def parseAttr (w : Word) : Option String :=
  match w with
  | '"' :: xs => quoted '"' xs
  | '\'' :: xs => quoted '\'' xs
  | _ =>
    let name := w.takeWhile nameChar
    if !name.isEmpty && (w.drop name.length).all Kaze.jsonWhitespace then some (String.ofList name) else none

/-- A named open tag, without the final '>'. Require a single name
attribute. Accept the two quoting styles and the bare ASCII variant. -/
def namedTag (head : String) (s : String) : Option String := do
  let h := head.toList
  let text := s.toList
  guard (h.isPrefixOf text)
  let c :: cs := text.drop h.length | none
  guard (Kaze.jsonWhitespace c)
  let 'n' :: 'a' :: 'm' :: 'e' :: more := cs.dropWhile Kaze.jsonWhitespace | none
  let '=' :: rest := more.dropWhile Kaze.jsonWhitespace | none
  parseAttr (rest.dropWhile Kaze.jsonWhitespace)

/-- Recognition of an entire ATEM tag in its grammatical context. -/
def tag (e : Expect) (s : String) : Option (Zone × List Item) := do
  match e with
  | .block =>
    guard (s == "<atem:function_calls")
    return (.tag .firstInvoke, [])
  | .firstInvoke | .nextInvoke =>
    if e == .nextInvoke && s == "</atem:function_calls" then
      return (.body .trailing, [.endBlock])
    let name ← namedTag "<atem:invoke" s
    guard (!name.isEmpty)
    return (.tag .parameter, [.invoke name])
  | .parameter =>
    if s == "</atem:invoke" then return (.tag .nextInvoke, [.endInvoke])
    let key ← namedTag "<atem:parameter" s
    return (.value, [.param key])

/-- Name-less MESSAGE is private. `developer` is a prompt role, not a tool. -/
def route (s : String) : Zone × List Item :=
  match s with
  | "" | "self" => (.body .reasoning, [])
  | "commentary" => (.body .commentary, [])
  | "user" => (.body .user, [])
  | "developer" => (.body .developer, [])
  | name => (.tag .block, [.tool name])

def routeWord (xs : Word) : Option String :=
  match xs.dropWhile Kaze.jsonWhitespace with
  | [] => some ""
  | 't' :: 'o' :: '=' :: cs =>
    let name := cs.takeWhile nameChar
    if !name.isEmpty && (cs.drop name.length).all Kaze.jsonWhitespace then some (String.ofList name) else none
  | _ => none

def recipient (o : Origin) (s : String) : Option String :=
  match o with
  | .explicitStart =>
    let pre := "assistant".toList
    if pre.isPrefixOf s.toList then routeWord (s.toList.drop pre.length) else none
  | .initial | .between => routeWord s.toList

/-- Suppress truncated routing syntax instead of showing it as an answer. -/
def looksLikeHeader (s : String) : Bool :=
  let t := s.trimAscii.copy
  !t.isEmpty && ("to=".startsWith t || t.startsWith "to=")

@[inline] def say (ch : Channel) (s : String) : List Item :=
  if s.isEmpty || ch == .developer || ch == .trailing then [] else [.text ch s]

@[inline] def write (s : String) : List Item :=
  if s.isEmpty then [] else [.data s]

def failAt (z : Zone) (f : Fault) (n : Nat := 0) : Next × List Item :=
  (.halt { zone := z, fault := some f, heldChars := n }, [])

def go (p : Zone × List Item) : Next × List Item := (.enter p.1, p.2)

def finish (z : Zone) (pending : String) (r : End) (bytes : Nat := 0) : Next × List Item :=
  let stop := fun (pos : Zone) (held : Nat) (fault : Option Fault) (out : List Item) =>
    (Next.halt { zone := pos, reason := some r, heldChars := held, heldBytes := bytes
                 fault := if bytes > 0 then some .incompleteUtf8 else fault }, out)
  match z with
  | .body ch => stop z 0 none (say ch pending)
  | .header o =>
    if o == .initial && !pending.isEmpty && !looksLikeHeader pending then
      stop (.body .plain) 0 none (say .plain pending)
    else if o == .explicitStart || !pending.isEmpty then
      stop z pending.length (some .incompleteHeader) []
    else stop z 0 none []
  | .tag _ | .value => stop z pending.length (some .incompleteTool) []

/-- Structural transitions. A non-terminal special inside a tool is an
error, never argument text. A bare inline to=NAME is held only until the
next control or the first character that excludes this interpretation. -/
def control (z : Zone) (pending : String) (c : Control) : Next × List Item :=
  match c with
  | .invalid id => failAt z (.invalidToken id) pending.length
  | .finish r => finish z pending r
  | .start =>
    match z with
    | .header o =>
      if o != .explicitStart && pending.trimAscii.isEmpty then
        (.enter (.header .explicitStart), [])
      else failAt z .invalidHeader pending.length
    | .body ch => (.enter (.header .explicitStart), say ch pending)
    | .tag _ | .value => failAt z .interruptedTool pending.length
  | .eom =>
    match z with
    | .body ch => (.enter (.header .between), say ch pending)
    | .header _ => failAt z .invalidHeader pending.length
    | .tag _ | .value => failAt z .interruptedTool pending.length
  | .message =>
    match z with
    | .header o =>
      match recipient o pending with
      | some name => go (route name)
      | none => failAt z .invalidHeader pending.length
    | .body ch =>
      if pending.length > 3 then go (route (pending.drop 3).copy)
      else (.enter (.body .reasoning), say ch pending)
    | .tag _ | .value => failAt z .interruptedTool pending.length

end Grammar
end Glimmer
