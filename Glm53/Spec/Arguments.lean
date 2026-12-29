import Glm53.Grammar

/-!
Whole-field semantics. The input to this part of the specification is
the *unaltered list* of name/value pairs, including duplicate occurrences.
It knows nothing about the implementation, events, or incremental updates.
-/
namespace Glm53.Spec

structure Argument where
  key : String
  raw : String := ""
  deriving Inhabited, Repr

structure Invocation where
  name : String
  fields : List Argument := []
  deriving Inhabited, Repr

def Invocation.add (c : Invocation) (a : Argument) : Invocation :=
  {c with fields := c.fields ++ [a]}

def Argument.push (a : Argument) (s : String) : Argument := {a with raw := a.raw ++ s}

def cursor (raw : String) := Glimmer.JsonText.Cursor.run {} raw

def stringValue (s : String) : Encoded := ⟨.string, Glimmer.JsonText.quote s⟩

/-- Non-string-only fields must pass 'valid' before entering the list.
The fallback on that unreachable case makes the object semantics total. -/
def value (p : Property) (s : String) : Encoded :=
  match p.plan with
  | .string => stringValue s
  | .json =>
    match Glimmer.JsonText.classify s with
    | some k => ⟨k, s⟩
    | none => stringValue s
  | .infer => p.disambiguate s (Glimmer.encodeValue p.alternatives s)

def valid (p : Property) (s : String) : Bool :=
  p.plan != .json || (Glimmer.JsonText.classify s).isSome

/-- This much of the final value has been committed at an open field. -/
def committed (p : Property) (raw : String) : String :=
  let quoted := "\"" ++ Glimmer.JsonText.escape raw
  match p.plan with
  | .string => quoted
  | .json => raw
  | .infer => if (cursor raw).forced p.alternatives then quoted else ""

/-- Direct interpretation of a list of *finished* fields. -/
structure Summary where
  keys : List String := []
  body : String := "{"
  issues : List Issue := []
  deriving Inhabited, Repr

namespace Summary

def initial (known : Bool) : Summary :=
  {issues := if known then [] else [.unknownTool]}

def note (xs : List Issue) (b : Bool) (i : Issue) := if b then xs ++ [i] else xs

def duplicate (a : Summary) (k : String) : Summary :=
  { a with issues := a.issues ++ [.duplicate k] }

def member (a : Summary) (key : String) : String :=
  a.body ++ (if a.keys.isEmpty then "" else ", ") ++ Glimmer.JsonText.quote key ++ ": "

def add (root : Json) (a : Summary) (f : Argument) : Summary :=
  if a.keys.contains f.key then a.duplicate f.key
  else
    let p := Property.get root f.key
    let v := value p f.raw
    let extras := note a.issues p.unexpected (.unexpected f.key)
    { keys := a.keys ++ [f.key], body := a.member f.key ++ v.json
      issues := note extras (p.mismatch v.kind) (.typeMismatch f.key) }

def missing (a : Summary) (root : Json) : List String :=
  (Glimmer.Schema.required root).filter fun k => !a.keys.contains k

def call (a : Summary) (n : Nat) (name : String) (known : Bool) : Call :=
  {index := n, name, registered := known, arguments := a.body, issues := a.issues.toArray}

def closed (a : Summary) (n : Nat) (name : String) (known : Bool) (root : Json) : Call :=
  {a.call n name known with
    complete := true
    arguments := a.body ++ "}"
    issues := (a.issues ++ (a.missing root).map Issue.missing).toArray}

def partialValue (a : Summary) (n : Nat) (name : String) (known : Bool) (root : Json)
    (f : Argument) : Call :=
  if a.keys.contains f.key then (a.duplicate f.key).call n name known
  else
    let p := Property.get root f.key
    {a.call n name known with
      arguments := a.member f.key ++ committed p f.raw
      issues := (note a.issues p.unexpected (.unexpected f.key)).toArray
      preview := some ⟨f.key, f.raw⟩}

end Summary

namespace Invocation

def summary (c : Invocation) (ts : Tools) : Summary :=
  c.fields.foldl (Summary.add (schemaOf ts c.name)) (Summary.initial (registered ts c.name))

def snapshot (c : Invocation) (ts : Tools) (n : Nat) : Call :=
  (c.summary ts).call n c.name (registered ts c.name)

def closed (c : Invocation) (ts : Tools) (n : Nat) : Call :=
  (c.summary ts).closed n c.name (registered ts c.name) (schemaOf ts c.name)

def live (c : Invocation) (ts : Tools) (n : Nat) (f : Argument) : Call :=
  (c.summary ts).partialValue n c.name (registered ts c.name) (schemaOf ts c.name) f

end Invocation

end Glm53.Spec
