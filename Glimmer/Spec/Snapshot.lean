import Glimmer.Spec.Shape
import Glimmer.Result

/-!
A direct specification of one call at any cutoff. Interpret each *whole*
parameter once, then examine the single possible unfinished parameter.
This definition uses no events and no writer or output transitions.
-/
namespace Glimmer.Spec

/-- Position relative to the end of an invoke, after zero or more fields. -/
inductive Tail where
  | closed
  | pending
  | raw (key : String) (pieces : List String)
  deriving Repr

def Tail.items : Tail → List Item
  | .closed => [.endInvoke]
  | .pending => []
  | .raw k xs => openValue k xs

def Tail.complete : Tail → Bool
  | .closed => true
  | _ => false

/-- Keys, JSON prefix, and diagnostics after the complete parameters. -/
structure Summary where
  keys : List String := []
  body : String := ""
  notes : List Issue := []

namespace Summary

def note (xs : List Issue) (b : Bool) (i : Issue) := if b then xs ++ [i] else xs

def initial (info : CallInfo) : Summary :=
  { notes := note (note [] (!info.registered) .unknownTool) (!info.aligned) .differentRecipient }

def prefixFor (a : Summary) (k : String) : String :=
  a.body ++ (if a.keys.isEmpty then "{" else ", ") ++ JsonText.quote k ++ ": "

def duplicate (a : Summary) (k : String) : Summary :=
  { a with notes := a.notes ++ [.duplicate k] }

def add (root : Json) (a : Summary) (p : Parameter) : Summary :=
  if a.keys.contains p.key then a.duplicate p.key
  else
    let prop := Schema.property root p.key
    let value := encodeValue prop.hint (String.join p.pieces)
    let extras := note a.notes prop.unexpected (.unexpected p.key)
    let issues := note extras (!Hint.admits prop.hint value.kind) (.typeMismatch p.key)
    { keys := a.keys ++ [p.key]
      body := a.prefixFor p.key ++ value.json
      notes := note issues p.recovered (.recovered p.key) }

def asCall (a : Summary) (i : Nat) (info : CallInfo) : Call :=
  { index := i, info, arguments := a.body, issues := a.notes.toArray }

def view (a : Summary) (i : Nat) (info : CallInfo) (root : Json) : Tail → Call
  | .pending => a.asCall i info
  | .closed =>
    let absent := (Schema.required root).filter (fun k => !a.keys.contains k)
    { a.asCall i info with
      complete := true
      arguments := a.body ++ (if a.keys.isEmpty then "{}" else "}")
      issues := (a.notes ++ absent.map Issue.missing).toArray }
  | .raw k parts =>
    if a.keys.contains k then (a.duplicate k).asCall i info
    else
      let raw := String.join parts
      let p := Schema.property root k
      let certain := Hint.onlyString p.hint || (JsonText.Cursor.run {} raw).forced p.hint
      { a.asCall i info with
        arguments := a.prefixFor k ++ (if certain then "\"" ++ JsonText.escape raw else "")
        issues := (note a.notes p.unexpected (.unexpected k)).toArray
        preview := some ⟨k, raw⟩ }

end Summary

def snapshot (tools : Tools) (i : Nat) (recipient name : String) (ps : List Parameter)
    (last : Tail) : Call :=
  let info := Tools.describe tools recipient name
  let root := schemaOf tools info.name
  let a := ps.foldl (Summary.add root) (Summary.initial info)
  a.view i info root last

@[simp] theorem snapshot_complete (tools : Tools) (i : Nat) (recipient name : String)
    (ps : List Parameter) (last : Tail) :
    (snapshot tools i recipient name ps last).complete = last.complete := by
  cases last <;> simp only [snapshot, Summary.view, Tail.complete, Summary.asCall]
  split <;> rfl

end Glimmer.Spec
