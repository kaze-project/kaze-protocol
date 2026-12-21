import DeepSeek.Result

/-!
A whole-document observation, independent of packet boundaries, events,
output accumulators, the JSON cursor used in flight, and the writer.
Keep every original parameter (even duplicates) and every unfinished
value. Interpret fields **from their entire spelling** at observation time.
-/
namespace DeepSeek.Spec
open Glimmer (Hint)

structure Parameter where
  key : String
  flag : Flag
  raw : String := ""
  deriving Repr, Inhabited

structure Invocation where
  name : String
  parameters : List Parameter := []
  deriving Repr, Inhabited

def Invocation.add (inv : Invocation) (p : Parameter) : Invocation :=
  { inv with parameters := inv.parameters ++ [p] }

structure Member where
  key : String
  value : String
  kind : Option Kind
  deriving Repr, Inhabited

def Member.text (x : Member) : String := Glimmer.JsonText.quote x.key ++ ": " ++ x.value

def Parameter.member (p : Parameter) (hint : Hint) : Member :=
  match p.flag.encoding hint with
  | .quoted => ⟨p.key, Glimmer.JsonText.quote p.raw, some .string⟩
  | .verbatim => ⟨p.key, p.raw, Glimmer.JsonText.classify p.raw⟩
  | .infer =>
    let e := Glimmer.encodeValue hint p.raw
    ⟨p.key, e.json, some e.kind⟩

def Parameter.partialValue (p : Parameter) (hint : Hint) : String :=
  match p.flag.encoding hint with
  | .quoted => "\"" ++ Glimmer.JsonText.escape p.raw
  | .verbatim => p.raw
  | .infer => ""

/-- First occurrence wins. Every repetition is still reported in wire order. -/
structure Summary where
  members : List Member := []
  issues : List Issue := []
  deriving Repr, Inhabited

namespace Summary

def initial (info : CallInfo) : Summary :=
  { issues := if !info.validName then [.invalidName] else if !info.registered then [.unknownTool] else [] }

def keys (s : Summary) : List String := s.members.map Member.key

def valid (s : Summary) : Bool := s.members.all (·.kind.isSome)

def missing (root : Json) (s : Summary) : List String :=
  (Glimmer.Schema.required root).filter (fun k => !s.keys.contains k)

def body (s : Summary) : String := "{" ++ String.intercalate ", " (s.members.map Member.text)

def fieldIssues (s : Summary) (p : Parameter) (extra : Bool) : List Issue :=
  s.issues ++ ((if p.flag == .unspecified then [.missingFlag p.key] else []) ++
    (if extra then [.unexpected p.key] else []))

def add (root : Json) (s : Summary) (p : Parameter) : Summary :=
  if s.keys.contains p.key then { s with issues := s.issues ++ [Issue.duplicate p.key] }
  else
    let prop := Glimmer.Schema.property root p.key
    let m := p.member prop.hint
    let notes := s.fieldIssues p prop.unexpected
    let last := if m.kind.isNone then [.invalidJson p.key]
      else if m.kind.any (fun t => !Hint.admits prop.hint t) then [.typeMismatch p.key] else []
    ⟨s.members ++ [m], notes ++ last⟩

def waiting (s : Summary) (i : Nat) (info : CallInfo) : Call :=
  { index := i, info, arguments := s.body, issues := s.issues.toArray }

def inValue (s : Summary) (i : Nat) (info : CallInfo) (root : Json) (p : Parameter) : Call :=
  if s.keys.contains p.key then
    { s.waiting i info with issues := (s.issues ++ [Issue.duplicate p.key]).toArray }
  else
    let prop := Glimmer.Schema.property root p.key
    let text := s.body ++ (if s.keys.isEmpty then "" else ", ") ++
      Glimmer.JsonText.quote p.key ++ ": " ++ p.partialValue prop.hint
    { index := i, info, arguments := text, issues := (s.fieldIssues p prop.unexpected).toArray
      preview := some ⟨p.key, p.flag, p.raw⟩ }

def closed (s : Summary) (i : Nat) (info : CallInfo) (root : Json) : Call :=
  { index := i, info, arguments := s.body ++ "}", closed := true, valuesValid := s.valid
    issues := (s.issues ++ (s.missing root).map Issue.missing).toArray }

end Summary

namespace Invocation

def root (inv : Invocation) (ts : Tools) := Tools.schema ts inv.name
def info (inv : Invocation) (ts : Tools) := Tools.describe ts inv.name

def summary (inv : Invocation) (ts : Tools) : Summary :=
  inv.parameters.foldl (Summary.add (inv.root ts)) (Summary.initial (inv.info ts))

def snapshot (ts : Tools) (i : Nat) (inv : Invocation) : Call :=
  (inv.summary ts).closed i (inv.info ts) (inv.root ts)

end Invocation

inductive Current where
  | gap
  | call (inv : Invocation)
  | value (inv : Invocation) (field : Parameter)
  deriving Repr, Inhabited

/-- Canonical residual document of a possibly truncated continuation. -/
structure Document where
  reasoning : String := ""
  content : String := ""
  archive : List Invocation := []
  current : Current := .gap
  sealedCount : Nat := 0
  deriving Repr, Inhabited

namespace Document

def index (d : Document) := d.archive.length

def currentIndex (d : Document) : Option Nat :=
  match d.current with
  | .gap => none
  | _ => some d.index

def finished (d : Document) (ts : Tools) : Array Call :=
  (d.archive.mapIdx (Invocation.snapshot ts)).toArray

def calls (d : Document) (ts : Tools) : Array Call :=
  match d.current with
  | .gap => d.finished ts
  | .call inv => (d.finished ts).push ((inv.summary ts).waiting d.index (inv.info ts))
  | .value inv p =>
    (d.finished ts).push ((inv.summary ts).inValue d.index (inv.info ts) (inv.root ts) p)

def view (d : Document) (ts : Tools) : Output :=
  ⟨d.reasoning, d.content, d.calls ts, d.sealedCount⟩

end Document
end DeepSeek.Spec
