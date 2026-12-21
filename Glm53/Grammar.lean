import Glm53.Types

namespace Glm53

/-- A continuation of the GLM grammar. C and F are the representations
of a call and the currently open field. In particular no closing tag can
complete a call while the scanner is still reading a value. -/
inductive Mode (C F : Type) where
  | body (channel : Channel)
  | name (soFar : String)
  | arguments (call : C)
  | key (call : C) (soFar : String)
  | beforeValue (call : C) (key : String)
  | value (call : C) (field : F)
  | afterCall
  deriving Inhabited, Repr

namespace Mode
variable {C F : Type}

def zone : Mode C F → Zone
  | .body .reasoning => .reasoning
  | .body .content => .content
  | .name _ => .name
  | .arguments _ => .arguments
  | .key .. => .key
  | .beforeValue .. => .beforeValue
  | .value .. => .value
  | .afterCall => .afterCall

def pending : Mode C F → String
  | .name s | .key _ s | .beforeValue _ s => s
  | _ => ""

def current (n : Nat) : Mode C F → Option Nat
  | .arguments .. | .key .. | .beforeValue .. | .value .. => some n
  | _ => none

def endFault (m : Mode C F) (bytes : Nat) : Option Fault :=
  if bytes > 0 then some .incompleteUtf8
  else
    match m with
    | .body .reasoning => some .incompleteReasoning
    | .body .content | .afterCall => none
    | _ => some .incompleteTool

def status (m : Mode C F) (n : Nat) (h : Option Halt) (bytes : Nat) : Status :=
  { zone := m.zone, terminal := h.isSome, reason := h.bind (·.reason), fault := h.bind (·.fault)
    closed := n, current := m.current n, heldBytes := (h.map (·.heldBytes)).getD bytes
    pending := m.pending }

end Mode

inductive Follow where
  | space | key | close
  deriving Inhabited, Repr

/-- Same four ASCII separators as the reference tool grammar. -/
@[inline] def ws (c : Char) := Kaze.jsonWhitespace c

end Glm53
