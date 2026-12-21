import Glimmer.Event

/-!
Logical interpretation of ATEM items. Keep parameters in occurrence order,
with full raw character lists even for strings. All types are decided using
the entire original spelling. The implementation drops these histories for
strings, and indexes the seen keys.
-/
namespace Glimmer.Spec
open Kaze

structure Field where
  key : String
  hint : Hint
  whole : Word := []

def Field.spelling (f : Field) : String := String.ofList f.whole

def Field.push (f : Field) (s : String) : Field := { f with whole := f.whole ++ s.toList }

def Field.cursor (f : Field) : JsonText.Cursor := JsonText.Cursor.run {} f.spelling

/-- We may commit to a string exactly when forced by its schema or when
the JSON prefix rules out every other admitted interpretation. -/
def Field.stream (f : Field) : Bool := Hint.onlyString f.hint || f.cursor.forced f.hint

def Field.events (f : Field) (i : Nat) (s : String) : List Event :=
  if f.stream then [.raw i true s]
  else if (f.push s).stream then [.commitString i f.spelling, .raw i true s]
  else [.raw i false s]

inductive Writer where
  | between (index : Nat) (recipient : String)
  | call (index : Nat) (recipient : String) (schema : Json)
      (keys : List String) (field : Option Field)

def writerStart : Writer := .between 0 ""

def schemaOf (tools : Tools) (name : String) : Json :=
  ((Tools.lookup tools name).map (·.parameters)).getD .null

def endField (i : Nat) (f : Field) (recovered : Bool) : Event :=
  let value := encodeValue f.hint f.spelling
  .endField i f.key value.kind (if f.stream then "\"" else value.json)
    (!Hint.admits f.hint value.kind) recovered

def emit (tools : Tools) : Rule Writer Item Event
  | s, .text ch text => (s, [.text ch text])
  | .between i _, .tool r => (.between i r, [])
  | .between i r, .invoke emitted =>
    let info := Tools.describe tools r emitted
    (.call i r (schemaOf tools info.name) [] none, [.start i info])
  | .between i r, .endBlock => (.between i r, [.seal i])
  | .call i r root keys _, .param k =>
    if keys.contains k then (.call i r root keys none, [.duplicate i k])
    else
      let p := Schema.property root k
      (.call i r root (keys ++ [k]) (some {key := k, hint := p.hint}),
        [.field i k keys.isEmpty (Hint.onlyString p.hint) p.unexpected])
  | .call i r root keys (some f), .data raw =>
    (.call i r root keys (some (f.push raw)), f.events i raw)
  | .call i r root keys (some f), .endParam recovered =>
    (.call i r root keys none, [endField i f recovered])
  | .call i r root keys _, .endInvoke =>
    let missing := (Schema.required root).filter (fun key => !keys.contains key)
    (.between (i+1) r, [.close i keys.isEmpty missing])
  | s, _ => (s, [])

end Glimmer.Spec
