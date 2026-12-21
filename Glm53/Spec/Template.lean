import Glm53.Spec.Document
import Glm53.Spec.Input

/-!
Canonical assistant continuation of the supplied chat_template.jinja.
The input is after the template has selected the reasoning and stripped
the visible text. The prompt consumed the opening <think>. Text may
contain other added tokens, including literal tags inside arguments.
-/
namespace Glm53.Template

inductive Atom where
  | char (c : Char)
  | tag (t : Tag)
  deriving Inhabited, Repr

def Atom.spelling : Atom → String
  | .char c => String.singleton c
  | .tag t => t.text

def Atom.glyph : Atom → Glyph
  | .char c => .char c
  | .tag t => .tag t

def Atom.wire : Atom → List Octet
  | .char c => Spec.bytes (String.singleton c)
  | .tag t => [.ctrl (.tag t)]

abbrev Text := List Atom

def plain (s : String) : Text := s.toList.map Atom.char

def spelling (xs : Text) : String := String.join (xs.map Atom.spelling)

def wire (xs : Text) : List Octet := xs.flatMap Atom.wire

def allows (ok : Tag → Prop) : Atom → Prop
  | .char _ => True
  | .tag t => ok t

def bodySafe (xs : Text) : Prop :=
  ∀ x ∈ xs, allows (fun t => t ≠ .think ∧ t ≠ .endThink ∧ t ≠ .call) x

def fieldSafe (t : Tag) (xs : Text) : Prop := ∀ x ∈ xs, allows (· ≠ t) x

/-- Key and raw value on the wire. The template writes strings verbatim
and uses JSON for every non-string value. -/
structure Field where
  key : Text
  raw : Text
  deriving Inhabited, Repr

def Field.argument (p : Field) : Spec.Argument := ⟨spelling p.key,spelling p.raw⟩

def Field.render (p : Field) : Text :=
  [.tag .key] ++ p.key ++ [.tag .endKey,.tag .value] ++ p.raw ++ [.tag .endValue]

def Field.Safe (root : Json) (p : Field) : Prop :=
  fieldSafe .endKey p.key ∧ fieldSafe .endValue p.raw ∧
    Spec.valid (Property.get root (spelling p.key)) (spelling p.raw) = true

structure Call where
  name : String
  fields : List Field
  deriving Inhabited, Repr

def Call.invocation (c : Call) : Spec.Invocation := ⟨c.name,c.fields.map Field.argument⟩

def Call.render (c : Call) : Text :=
  [.tag .call] ++ plain c.name ++ c.fields.flatMap Field.render ++ [.tag .endCall]

def nameChar (x : Char) : Prop := ¬ws x ∧ x ≠ '<'

structure Call.Safe (ts : Tools) (c : Call) : Prop where
  nonempty : c.name ≠ ""
  letters : ∀ x ∈ c.name.toList, nameChar x
  fields : ∀ p ∈ c.fields, p.Safe (schemaOf ts c.name)

structure Turn where
  reasoning : Text := []
  content : Text := []
  calls : List Call := []
  deriving Inhabited, Repr

namespace Turn

def render (t : Turn) : Text :=
  t.reasoning ++ [.tag .endThink] ++ t.content ++ t.calls.flatMap Call.render

/-- Compatibility with an implicit reasoning end at the first tool opener. -/
def implicitRender (t : Turn) : Text := t.reasoning ++ t.calls.flatMap Call.render

structure Safe (ts : Tools) (t : Turn) : Prop where
  privateText : bodySafe t.reasoning
  publicText : bodySafe t.content
  tools : ∀ c ∈ t.calls, c.Safe ts

def history (t : Turn) : Spec.History :=
  ⟨spelling t.reasoning, spelling t.content, t.calls.map Call.invocation⟩

def expected (ts : Tools) (t : Turn) (e : Option End) : Result :=
  { output := { reasoning := spelling t.reasoning, content := spelling t.content
                calls := (t.calls.mapIdx fun i c => c.invocation.closed ts i).toArray }
    status := { zone := if t.calls.isEmpty then .content else .afterCall
                terminal := e.isSome, reason := e, fault := none
                closed := t.calls.length, current := none, heldBytes := 0, pending := "" } }

end Turn
end Glm53.Template
