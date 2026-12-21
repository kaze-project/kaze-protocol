import Glimmer.Event

namespace Glimmer
open Kaze

/-- The raw string of a string-only parameter is never accumulated here. -/
inductive Field where
  | idle
  | string (key : String) (mismatch : Bool)
  | buffered (key : String) (hint : Hint) (raw : String) (cursor : JsonText.Cursor)
  deriving Inhabited

inductive Writer where
  | between (index : Nat) (recipient : String)
  | call (index : Nat) (recipient : String) (schema : Json)
      (keys : Std.HashSet String) (field : Field)
  deriving Inhabited

namespace Writer

def start : Writer := .between 0 ""

def closed : Writer → Nat
  | .between i _ | .call i .. => i

def current : Writer → Option Nat
  | .between .. => none
  | .call i .. => some i

def openField (i : Nat) (r : String) (root : Json) (keys : Std.HashSet String) (k : String) :
    Writer × List Event :=
  if keys.contains k then (.call i r root keys .idle, [.duplicate i k])
  else
    let p := Schema.property root k
    let stream := Hint.onlyString p.hint
    let next := if stream then Field.string k false else .buffered k p.hint "" {}
    (.call i r root (keys.insert k) next, [.field i k keys.isEmpty stream p.unexpected])

def closeField (i : Nat) (k : String) (h : Hint) (raw : String) (cursor : JsonText.Cursor)
    (recovered : Bool) : Event :=
  let value := encodeClassified h raw cursor.finish
  .endField i k value.kind value.json (!Hint.admits h value.kind) recovered

def step (tools : Tools) : Rule Writer Item Event
  | w, .text ch text => (w, [.text ch text])
  | .between i _, .tool r => (.between i r, [])
  | .between i r, .invoke emitted =>
    let info := Tools.describe tools r emitted
    let root := ((Tools.lookup tools info.name).map (·.parameters)).getD .null
    (.call i r root ∅ .idle, [.start i info])
  | .between i r, .endBlock => (.between i r, [.seal i])
  | .call i r root keys _, .param k => openField i r root keys k
  | .call i r root keys (.string k b), .data raw =>
    (.call i r root keys (.string k b), [.raw i true raw])
  | .call i r root keys (.buffered k h s cursor), .data raw =>
    let next := cursor.run raw
    if next.forced h then
      (.call i r root keys (.string k (!Hint.admits h .string)),
        [.commitString i s, .raw i true raw])
    else
      (.call i r root keys (.buffered k h (s ++ raw) next), [.raw i false raw])
  | .call i r root keys (.string k b), .endParam recovered =>
    (.call i r root keys .idle, [.endField i k .string "\"" b recovered])
  | .call i r root keys (.buffered k h s cursor), .endParam recovered =>
    (.call i r root keys .idle, [closeField i k h s cursor recovered])
  | .call i r root keys _, .endInvoke =>
    let missing := (Schema.required root).filter fun k => !keys.contains k
    (.between (i+1) r, [.close i keys.isEmpty missing])
  | s, _ => (s, [])

end Writer
end Glimmer
