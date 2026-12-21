import Glm53.Spec.Document

/-!
Finite-word semantics of GLM-5.3 assistant continuations. The grammar
constructs a document from left to right. Each production also labels
the deltas visible at this prefix. Only the document (never the labels)
is used to compute the final result.
-/
namespace Glm53.Spec

abbrev Production := Document × List Event

def next (h : History) (m : Stage) (events : List Event := []) : Production :=
  (⟨h,m,none⟩, events)

def reject (h : History) (m : Stage) (e : Fault) : Production :=
  (⟨h,m,some {fault := some e}⟩, [])

def say (h : History) (ch : Channel) (s : String) : Production :=
  next (h.append ch s) (.body ch) [.text ch s]

def close (ts : Tools) (h : History) (c : Invocation) : Production :=
  let absent := (c.summary ts).missing (schemaOf ts c.name)
  next (h.close c) .afterCall [.close h.calls.length absent]

def named (ts : Tools) (h : History) (s : String) (f : Follow) : Production :=
  if s.isEmpty then reject h (.name s) .invalidName
  else
    let c : Invocation := {name := s}
    let q := match f with
      | .space => next h (.arguments c)
      | .key => next h (.key c "")
      | .close => close ts h c
    (q.1, .call h.calls.length s (registered ts s) :: q.2)

def parameter (ts : Tools) (h : History) (c : Invocation) (k : String) : Production :=
  let fields := c.summary ts
  let p := Property.get (schemaOf ts c.name) k
  let label := if fields.keys.contains k then Event.duplicate h.calls.length k
    else .parameter h.calls.length k fields.keys.isEmpty p.plan p.unexpected
  next h (.value c {key := k}) [label]

def dataLabels (n : Nat) (p : Property) (raw s : String) : List Event :=
  match p.plan with
  | .string => [.data n .escaped s]
  | .json => [.data n .json s]
  | .infer =>
    if (cursor raw).forced p.alternatives then [.data n .escaped s]
    else if (cursor (raw ++ s)).forced p.alternatives then
      [.commitString n raw, .data n .escaped s]
    else [.data n .preview s]

def raw (ts : Tools) (h : History) (c : Invocation) (f : Argument) (s : String) : Production :=
  let m : Stage := .value c (f.push s)
  let p := Property.get (schemaOf ts c.name) f.key
  if (c.summary ts).keys.contains f.key then next h m
  else if p.plan == .json && !JsonPrefix.viable (cursor (f.raw ++ s)) then
    reject h (.value c f) .invalidJson
  else next h m (dataLabels h.calls.length p f.raw s)

def suffix (p : Property) (s : String) : String :=
  match p.plan with
  | .json => ""
  | .string => "\""
  | .infer => if (cursor s).forced p.alternatives then "\"" else (value p s).json

def endLabel (n : Nat) (p : Property) (f : Argument) : Event :=
  let k := (value p f.raw).kind
  .endParameter n f.key k (suffix p f.raw) (p.mismatch k)

def fieldEnd (ts : Tools) (h : History) (c : Invocation) (f : Argument) : Production :=
  let m : Stage := .arguments (c.add f)
  let p := Property.get (schemaOf ts c.name) f.key
  if (c.summary ts).keys.contains f.key then next h m
  else if valid p f.raw then next h m [endLabel h.calls.length p f]
  else reject h (.value c f) .invalidJson

def body (h : History) (ch : Channel) : Glyph → Production
  | .tag .endThink => next h (.body .content)
  | .tag .think => next h (.body .reasoning)
  | .tag .call => next h (.name "")
  | .tag t => say h ch t.text
  | .char x => say h ch (String.singleton x)
  | _ => next h (.body ch)

def name (ts : Tools) (h : History) (s : String) : Glyph → Production
  | .tag .key => named ts h s .key
  | .tag .endCall => named ts h s .close
  | .char x =>
    if ws x then
      if s.isEmpty then next h (.name s) else named ts h s .space
    else if x == '<' then reject h (.name s) .invalidName
    else next h (.name (s ++ String.singleton x))
  | _ => reject h (.name s) .invalidName

def arguments (ts : Tools) (h : History) (c : Invocation) : Glyph → Production
  | .tag .key => next h (.key c "")
  | .tag .endCall => close ts h c
  | .char x => if ws x then next h (.arguments c) else reject h (.arguments c) .expectedKeyOrClose
  | _ => reject h (.arguments c) .expectedKeyOrClose

def key (h : History) (c : Invocation) (k : String) : Glyph → Production
  | .tag .endKey => next h (.beforeValue c k)
  | .tag t => next h (.key c (k ++ t.text))
  | .char x => next h (.key c (k ++ String.singleton x))
  | _ => next h (.key c k)

def beforeValue (ts : Tools) (h : History) (c : Invocation) (k : String) : Glyph → Production
  | .tag .value => parameter ts h c k
  | .char x => if ws x then next h (.beforeValue c k) else reject h (.beforeValue c k) .expectedValue
  | _ => reject h (.beforeValue c k) .expectedValue

def inValue (ts : Tools) (h : History) (c : Invocation) (f : Argument) : Glyph → Production
  | .tag .endValue => fieldEnd ts h c f
  | .tag t => raw ts h c f t.text
  | .char x => raw ts h c f (String.singleton x)
  | _ => next h (.value c f)

def afterCall (h : History) : Glyph → Production
  | .tag .call => next h (.name "")
  | .char x => if ws x then next h .afterCall else reject h .afterCall .trailingText
  | _ => reject h .afterCall .trailingText

def production (ts : Tools) (h : History) (m : Stage) (x : Glyph) : Production :=
  match m with
  | .body ch => body h ch x
  | .name s => name ts h s x
  | .arguments c => arguments ts h c x
  | .key c k => key h c k x
  | .beforeValue c k => beforeValue ts h c k x
  | .value c f => inValue ts h c f x
  | .afterCall => afterCall h x

def read (ts : Tools) : Kaze.Rule Document Glyph Event
  | ⟨h,m,none⟩, .error e => reject h m e
  | ⟨h,m,none⟩, .finish r b => (⟨h,m,some ⟨some r,m.endFault b,b⟩⟩, [])
  | ⟨h,m,none⟩, x => production ts h m x
  | ⟨h,m,some e⟩, _ => (⟨h,m,some e⟩, [])

end Glm53.Spec
