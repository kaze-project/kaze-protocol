import Kimi.Tag

/-!
Shared terminals and channel grammar for a single assistant generation.
A prompt usually supplies the first channel's opening tag. With no prompt
information, 'auto' defers classification of an ambiguous initial span.
-/
namespace Kimi

inductive Mode where
  | thinking | response | tagged | auto
  deriving BEq, Repr, DecidableEq, Inhabited

namespace Mode

def channel? (bs : ByteArray) : Option Mode :=
  if bs == "think".toByteArray then some .thinking
  else if bs == "response".toByteArray then some .response
  else none

/-- Scan back to OPEN, failing at any other control ID. -/
def probe (v : Vocab) : List TokenId → ByteArray → Option Mode
  | [], _ => none
  | i :: xs, bs =>
    if i == 163587 then channel? bs
    else do
      let e ← v.entry? i
      probe v xs (e.bytes ++ bs)

/-- Inspect only the final OPEN, ordinary tag name, SEP of a generation
prompt. Even a one-byte BPE subdivision fits in the last ten ranks. -/
def ofPrompt? (v : Vocab) (ids : Array TokenId) : Option Mode :=
  match (ids.extract (ids.size - 10) ids.size).toList.reverse with
  | 163589 :: xs => probe v xs ByteArray.empty
  | _ => none

end Mode

inductive Channel where
  | reasoning | response
  deriving BEq, Repr, Inhabited, DecidableEq

inductive Form where
  | empty | fields | json
  deriving BEq, Repr, Inhabited, DecidableEq

inductive Zone where
  | start (mode : Mode)
  | insideMessage
  | prefilledThink | think | afterThink
  | response | plain | afterResponse
  | tools (hasCall : Bool)
  | call (body : Form)
  | argument | json
  | afterTools | messageClosed
  deriving BEq, Repr, Inhabited, DecidableEq

inductive Fault where
  | invalidToken (id : TokenId)
  | invalidUtf8 | incompleteUtf8
  | unexpectedText | unexpectedControl | invalidTag
  | ambiguous | incompleteTag | incompleteChannel | incompleteTools | incompleteCall
  deriving BEq, Repr, Inhabited, DecidableEq

structure Exit where
  zone : Zone
  reason : Option End := none
  fault : Option Fault := none
  tag : Option Mark := none
  heldChars : Nat := 0
  heldBytes : Nat := 0
  unresolved : Nat := 0
  deriving BEq, Repr, Inhabited

/-- Structural items in the order they appear, omitting protocol syntax
and inter-tag whitespace. User text and argument values are never trimmed. -/
inductive Item where
  | text (channel : Channel) (s : String)
  | beginCall (name : String) (wireIndex : Option String)
  | beginValue (source : Source)
  | data (s : String)
  | endValue
  | endCall
  | endTools
  deriving BEq, Repr, Inhabited

inductive Route where
  | say (channel : Channel) (next : Zone)
  | value
  | hold
  | whitespace
  | ignore
  deriving Inhabited, Repr

namespace Grammar

def route : Zone → Route
  | .start .thinking | .prefilledThink => .say .reasoning .prefilledThink
  | .think => .say .reasoning .think
  | .start .response | .response => .say .response .response
  | .start .tagged | .plain => .say .response .plain
  | .start .auto => .hold
  | .argument | .json => .value
  | .messageClosed => .ignore
  | _ => .whitespace

/-- The output of a complete tag. The lookahead text is used only in
auto mode, and is never replayed into a second channel. -/
abbrev Target := Option (Zone × List Item)

def release (ch : Channel) (s : String) : List Item :=
  if s.isEmpty then [] else [.text ch s]

def first (mode : Mode) (held : String) (m : Mark) (s : String) : Target :=
  match m with
  | .opening =>
    if s == "response" then some (.response, release .reasoning held)
    else if !held.isEmpty then none
    else if s == "think" then some (.think, [])
    else if s == "tools" then some (.tools false, [])
    else if Tag.assistant s then some (.insideMessage, [])
    else none
  | .closing =>
    if s == "think" && (mode == .thinking || mode == .auto) then
      some (.afterThink, release .reasoning held)
    else if s == "response" && (mode == .response || mode == .auto) then
      some (.afterResponse, release .response held)
    else none

def nextField (s : String) : Target := do
  let (key, ty) ← Tag.field? s
  return (.argument, [.beginValue (.field key ty)])

/-- A tools section has at least one call. The raw JSON form replaces
the entire list of typed arguments, including the surrounding braces. -/
def tag (z : Zone) (held : String) (m : Mark) (s : String) : Target :=
  match z, m with
  | .start mode, _ => first mode held m s
  | .insideMessage, .opening =>
    if s == "think" then some (.think, [])
    else if s == "response" then some (.response, [])
    else if s == "tools" then some (.tools false, [])
    else none
  | .think, .closing | .prefilledThink, .closing =>
    if s == "think" then some (.afterThink, []) else none
  -- Only a prompt prefill can have a missing close before a response open.
  -- A model-emitted think must close before any text becomes public.
  | .prefilledThink, .opening => if s == "response" then some (.response, []) else none
  | .afterThink, .opening =>
    if s == "response" then some (.response, [])
    else if s == "tools" then some (.tools false, [])
    else none
  | .response, .closing | .plain, .closing =>
    if s == "response" then some (.afterResponse, [])
    else if s == "message" then some (.messageClosed, [])
    else none
  | .response, .opening | .plain, .opening | .afterResponse, .opening =>
    if s == "tools" then some (.tools false, []) else none
  | .tools _, .opening => do
    let (name, index) ← Tag.call? s
    return (.call .empty, [.beginCall name index])
  | .tools true, .closing =>
    if s == "tools" then some (.afterTools, [.endTools]) else none
  | .call .empty, .opening =>
    if s == "json type=\"object\"" then some (.json, [.beginValue .json])
    else nextField s
  | .call .fields, .opening => nextField s
  | .call _, .closing => if s == "call" then some (.tools true, [.endCall]) else none
  | .argument, .closing =>
    if s == "argument" then some (.call .fields, [.endValue]) else none
  | .json, .closing =>
    if s == "json" then some (.call .json, [.endValue]) else none
  | .afterResponse, .closing | .afterTools, .closing =>
    if s == "message" then some (.messageClosed, []) else none
  | _, _ => none

/-- External termination is not evidence for an unfinished delimiter. -/
def atEnd : Zone → Option Fault
  | .start .auto => some .ambiguous
  | .plain | .afterResponse | .afterTools | .messageClosed => none
  | .tools _ => some .incompleteTools
  | .call _ | .argument | .json => some .incompleteCall
  | _ => some .incompleteChannel

end Grammar
end Kimi
