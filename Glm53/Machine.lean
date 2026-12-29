import Glm53.Grammar

/-!
The streaming machine retains neither emitted text nor completed invocations.
An undecided value is the one case in which a raw value may be needed later.
The strictly JSON case only needs the recognizer stack.
-/
namespace Glm53

structure Context where
  root : Json
  keys : Std.HashSet String := ∅
  deriving Inhabited

def Context.missing (c : Context) : List String :=
  (Glimmer.Schema.required c.root).filter fun k => !c.keys.contains k

inductive Field where
  | skip
  | escaped (key : String)
  | json (key : String) (prop : Property) (cursor : Glimmer.JsonText.Cursor)
  | infer (key : String) (prop : Property) (raw : String) (cursor : Glimmer.JsonText.Cursor)
  deriving Inhabited

structure Machine where
  closed : Nat := 0
  mode : Mode Context Field := .body .reasoning
  halt : Option Halt := none
  deriving Inhabited

namespace Machine

abbrev Packet := Machine × List Event

@[inline] def advance (n : Nat) (m : Mode Context Field) (es : List Event := []) : Packet :=
  (⟨n,m,none⟩, es)

def fail (n : Nat) (m : Mode Context Field) (fault : Fault) : Packet :=
  (⟨n,m,some { fault := some fault }⟩, [])

def beginCall (ts : Tools) (n : Nat) (name : String) (f : Follow) : Packet :=
  if name.isEmpty then fail n (.name name) .invalidName
  else
    let tool := Glimmer.Tools.lookup ts name
    let c : Context := { root := (tool.map (·.parameters)).getD .null }
    let start := Event.call n name tool.isSome
    match f with
    | .space => advance n (.arguments c) [start]
    | .key => advance n (.key c "") [start]
    | .close => advance (n+1) .afterCall [start, .close n c.missing]

def beginValue (n : Nat) (c : Context) (k : String) : Packet :=
  if c.keys.contains k then
    advance n (.value c .skip) [.duplicate n k]
  else
    let p := Property.get c.root k
    let f := match p.plan with
      | .string => Field.escaped k
      | .json => .json k p {}
      | .infer => .infer k p "" {}
    let e := Event.parameter n k c.keys.isEmpty p.plan p.unexpected
    advance n (.value { c with keys := c.keys.insert k } f) [e]

def data (n : Nat) (c : Context) (field : Field) (s : String) : Packet :=
  match field with
  | .skip => advance n (.value c .skip)
  | .escaped k => advance n (.value c (.escaped k)) [.data n .escaped s]
  | .json k p q =>
    let next := q.run s
    if JsonPrefix.viable next then
      advance n (.value c (.json k p next)) [.data n .json s]
    else fail n (.value c (.json k p q)) .invalidJson
  | .infer k p raw q =>
    let next := q.run s
    if next.forced p.alternatives then
      advance n (.value c (.escaped k)) [.commitString n raw, .data n .escaped s]
    else
      advance n (.value c (.infer k p (raw ++ s) next)) [.data n .preview s]

def endValue (n : Nat) (c : Context) : Field → Packet
  | .skip => advance n (.arguments c)
  | .escaped k => advance n (.arguments c) [.endParameter n k .string "\"" false]
  | .json k p q =>
    match q.finish with
    | none => fail n (.value c (.json k p q)) .invalidJson
    | some t => advance n (.arguments c) [.endParameter n k t "" (p.mismatch t)]
  | .infer k p s q =>
    let t := p.disambiguate s (Glimmer.encodeClassified p.alternatives s q.finish)
    advance n (.arguments c) [.endParameter n k t.kind t.json (p.mismatch t.kind)]

/-- A character from ordinary BPE bytes can never be a tag. -/
def char (n : Nat) (ts : Tools) (x : Char) : Mode Context Field → Packet
  | .body ch => advance n (.body ch) [.text ch (String.singleton x)]
  | .name s =>
    if ws x then
      if s.isEmpty then advance n (.name s)
      else beginCall ts n s .space
    else if x == '<' then fail n (.name s) .invalidName
    else advance n (.name (s.push x))
  | .arguments c =>
    if ws x then advance n (.arguments c) else fail n (.arguments c) .expectedKeyOrClose
  | .key c k => advance n (.key c (k.push x))
  | .beforeValue c k =>
    if ws x then advance n (.beforeValue c k) else fail n (.beforeValue c k) .expectedValue
  | .value c f => data n c f (String.singleton x)
  | .afterCall =>
    if ws x then advance n .afterCall else fail n .afterCall .trailingText

def marker (n : Nat) (ts : Tools) (t : Tag) : Mode Context Field → Packet
  | .body ch =>
    match t with
    | .call => advance n (.name "")
    | .think => advance n (.body .reasoning)
    | .endThink => advance n (.body .content)
    | _ => advance n (.body ch) [.text ch t.text]
  | .name s =>
    match t with
    | .key => beginCall ts n s .key
    | .endCall => beginCall ts n s .close
    | _ => fail n (.name s) .invalidName
  | .arguments c =>
    match t with
    | .key => advance n (.key c "")
    | .endCall => advance (n+1) .afterCall [.close n c.missing]
    | _ => fail n (.arguments c) .expectedKeyOrClose
  | .key c k =>
    match t with
    | .endKey => advance n (.beforeValue c k)
    | _ => advance n (.key c (k ++ t.text))
  | .beforeValue c k =>
    match t with
    | .value => beginValue n c k
    | _ => fail n (.beforeValue c k) .expectedValue
  | .value c f =>
    match t with
    | .endValue => endValue n c f
    | _ => data n c f t.text
  | .afterCall =>
    match t with
    | .call => advance n (.name "")
    | _ => fail n .afterCall .trailingText

def step (ts : Tools) : Kaze.Rule Machine Glyph Event
  | ⟨n,m,none⟩, .char x => char n ts x m
  | ⟨n,m,none⟩, .tag t => marker n ts t m
  | ⟨n,m,none⟩, .error e => fail n m e
  | ⟨n,m,none⟩, .finish r b =>
    (⟨n,m,some ⟨some r, m.endFault b, b⟩⟩, [])
  | ⟨n,m,some e⟩, _ => (⟨n,m,some e⟩, [])

end Machine
end Glm53
