import Glimmer.Spec.Arguments
import Glimmer.Spec.Reader
import Glimmer.Result

/-!
An independent rendering specification for unambiguous messages. Text and
values are on-wire strings, after the prompt template's sanitization of
caller-supplied data. Byte-level renderings keep controls separate. This
subset is used for the positive round-trip laws. The semantics of arbitrary
inputs, including extensions and errors, is in `Spec.run`.
-/
namespace Glimmer

/-- The four text queries of the public accumulator. -/
inductive View where
  | reasoning | visible | commentary | answer
  deriving Inhabited, Repr

def View.accept : View → Channel → Bool
  | .reasoning, .reasoning => true
  | .visible, .commentary | .visible, .user | .visible, .plain => true
  | .commentary, .commentary => true
  | .answer, .user | .answer, .plain => true
  | _, _ => false

def View.select (v : View) (ch : Channel) (s : String) : String :=
  if v.accept ch then s else ""

def View.get (v : View) (o : Output) : String :=
  match v with
  | .reasoning => o.reasoning
  | .visible => o.content
  | .commentary => o.commentary
  | .answer => o.answer

def View.piece (v : View) : Item → String
  | .text ch s => v.select ch s
  | _ => ""

/-- Independent projection of the routed item word, without the writer,
the event packing, or the output accumulator. -/
def View.collect (v : View) (xs : List Item) : String := String.join (xs.map v.piece)

namespace Spec

def ordinary (s : String) : List Octet := s.toByteArray.data.toList.map Octet.byte

/-- A continuation following the generation prompt. No assumption that
token boundaries coincide with Unicode scalar boundaries. -/
def turn (head body : String) (r : End) : List Octet :=
  ordinary head ++ [.ctrl .message] ++ ordinary body ++ [.ctrl (.finish r)]

def spelled (head body : String) (r : End) : List Glyph :=
  head.toList.map .char ++ [.ctrl .message] ++ body.toList.map .char ++ [.ctrl (.finish r)]

inductive Recipient where
  | self | commentary | user | developer
  deriving Repr, Inhabited

def Recipient.name : Recipient → String
  | .self => "self"
  | .commentary => "commentary"
  | .user => "user"
  | .developer => "developer"

def Recipient.channel : Recipient → Channel
  | .self => .reasoning
  | .commentary => .commentary
  | .user => .user
  | .developer => .developer

/-- ATEM is unescaped in the body of a parameter. These two substrings
therefore cannot appear literally in an unambiguous complete value. -/
def SafeValue (xs : Word) : Prop := ¬paramEnd <:+: xs ∧ ¬invokeEnd <:+: xs

/-- A simple name needs no attribute escaping by the chat template. -/
def Simple (name : String) : Prop := name.toList.all nameChar = true

/-- Escaping in the template's esc_attr after the header sanitization. -/
def attributeChar : Char → Word
  | '&' => "&amp;".toList
  | '"' => "&quot;".toList
  | '\'' => "&#39;".toList
  | '<' => "&lt;".toList
  | '>' => "&gt;".toList
  | c => [c]

def escapeAttr (s : String) : String := String.ofList (s.toList.flatMap attributeChar)

def named (head name : String) : String := head ++ (" name=\"" ++ escapeAttr name ++ "\"")

def textWord (s : String) : List Glyph := s.toList.map .char

abbrev Fields := List (String × String)

def fieldsText : Fields → String
  | [] => ""
  | (k, v) :: rest =>
    (named "<atem:parameter" k ++ ">") ++ ((v ++ "</atem:parameter>") ++ ("\n" ++ fieldsText rest))

def blockText (name : String) (ps : Fields) : String :=
  "<atem:function_calls>" ++ ("\n" ++
    ((named "<atem:invoke" name ++ ">") ++ ("\n" ++
      (fieldsText ps ++ ("</atem:invoke>" ++ ("\n" ++ "</atem:function_calls>"))))))

def ValidFields (ps : Fields) : Prop :=
  ∀ p ∈ ps, SafeValue p.2.toList

def Routable (name : String) : Prop :=
  Simple name ∧ name ≠ "" ∧ name ≠ "self" ∧ name ≠ "user" ∧ name ≠ "commentary" ∧ name ≠ "developer"

def rawFields (ps : List Parameter) : Fields :=
  ps.map (fun p => (p.key, String.join p.pieces))

def rawObject (root : Json) (pairs : Fields) : String :=
  objectText root (pairs.map fun p => ⟨p.1,[p.2],false⟩)

/-- Ordered messages within a single generated assistant turn. -/
inductive Message where
  | text (recipient : Recipient) (body : String)
  | tool (name : String) (fields : Fields)
  deriving Repr

namespace Message

def valid : Message → Prop
  | .text .. => True
  | .tool n ps => Routable n ∧ ValidFields ps

def name : Message → String
  | .text r _ => r.name
  | .tool n _ => n

def body : Message → String
  | .text _ s => s
  | .tool n ps => blockText n ps

def view (k : View) : Message → String
  | .text r s => k.select r.channel s
  | .tool .. => ""

def call (ts : Tools) : Message → Option (CallInfo × String)
  | .text .. => none
  | .tool n ps =>
    let info := Tools.describe ts n n
    some (info, rawObject (schemaOf ts info.name) ps)

def header (first : Bool) (n : String) : List Octet :=
  let short := " to=" ++ n
  if first then ordinary short else .ctrl .start :: ordinary ("assistant" ++ short)

def boundary (last : Option End) : Control :=
  match last with
  | none => .eom
  | some r => .finish r

def frame (m : Message) (first : Bool) (last : Option End) : List Octet :=
  header first m.name ++ [.ctrl .message] ++ ordinary m.body ++ [.ctrl (boundary last)]

/-- Continue the initial prompt. Each later message gets a full assistant
header. One tool per message, with arbitrarily many such messages. -/
def render (r : End) : List Message → Bool → List Octet
  | [], _ => []
  | m :: ms, first =>
    m.frame first (if ms.isEmpty then some r else none) ++ render r ms false

/-- A prefix of finished messages, ending in EOM rather than a turn end.
This is also the complete rendering of a reasoning-only assistant message. -/
def renderPrefix : List Message → Bool → List Octet
  | [], _ => []
  | m :: ms, first => m.frame first none ++ renderPrefix ms false

end Message

/-- Directly check the observable result against the original message list.
Nothing in the statement depends on events, a scanner, or a writer. -/
structure Published (ts : Tools) (ms : List Message) (e : Option End) (y : Result) : Prop where
  text : ∀ k, k.get y.output = String.join (ms.map (Message.view k))
  size : y.output.calls.size = (ms.filterMap (Message.call ts)).length
  closed : y.status.closed = y.output.calls.size
  confirmed : y.output.sealedCount = y.output.calls.size
  call : ∀ i pair, (ms.filterMap (Message.call ts))[i]? = some pair →
    ∃ c, y.output.calls[i]? = some c ∧ c.index = i ∧ c.complete = true ∧
      y.output.blockClosed i = true ∧ (c.info, c.arguments) = pair
  current : y.status.current = none
  terminal : y.status.terminal = e.isSome
  reason : y.status.reason = e
  fault : y.status.fault = none
  heldChars : y.status.heldChars = 0
  heldBytes : y.status.heldBytes = 0

/-- Specialization to a terminated assistant turn. -/
abbrev RoundTrip (ts : Tools) (ms : List Message) (r : End) (y : Result) :=
  Published ts ms (some r) y

end Spec
end Glimmer
