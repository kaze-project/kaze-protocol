import DeepSeek.Event

namespace DeepSeek
open Kaze
open Glimmer (Hint)
open Glimmer.JsonText (Cursor)

/-- The ordinary DSML path does not store any of the argument body. Only
the compatibility path for a missing type flag can need a full spelling. -/
inductive Value where
  | quoted
  | json (check : Cursor)
  | infer (raw : String)
  deriving Inhabited, Repr

def Value.init : Encoding → Value
  | .quoted => .quoted
  | .verbatim => .json {}
  | .infer => .infer ""

@[inline] def Value.append (v : Value) (s : String) : Value :=
  match v with
  | .quoted => .quoted
  | .json c => .json (c.run s)
  | .infer raw => .infer (raw ++ s)

def Value.encoding : Value → Encoding
  | .quoted => .quoted
  | .json .. => .verbatim
  | .infer .. => .infer

def Value.finish (h : Hint) : Value → Option Kind × String
  | .quoted => (some .string, "\"")
  | .json c => (c.finish, "")
  | .infer raw =>
    let e := Glimmer.encodeValue h raw
    (some e.kind, e.json)

inductive Field where
  | idle
  | duplicate
  | active (key : String) (hint : Hint) (value : Value)
  deriving Inhabited, Repr

inductive Writer where
  | between (next : Nat)
  | call (index : Nat) (root : Json) (seen : Std.HashSet String) (valid : Bool) (field : Field)

namespace Writer

def start : Writer := .between 0

def closed : Writer → Nat
  | .between i | .call i .. => i

def current : Writer → Option Nat
  | .between _ => none
  | .call i .. => some i

def beginField (i : Nat) (root : Json) (seen : Std.HashSet String) (valid : Bool)
    (k : String) (f : Flag) : Writer × List Event :=
  if seen.contains k then (.call i root seen valid .duplicate, [.duplicate i k])
  else
    let p := Glimmer.Schema.property root k
    let enc := f.encoding p.hint
    (.call i root (seen.insert k) valid (.active k p.hint (.init enc)),
      [.field i k f enc seen.isEmpty p.unexpected])

def endField (i : Nat) (k : String) (h : Hint) (kind : Option Kind) (tail : String) : Event :=
  .endField i k kind tail (kind.any (fun ty => !Hint.admits h ty))

@[inline] def step (ts : Tools) : Rule Writer Item Event
  | w, .text ch s => (w, [.text ch s])
  | .between i, .invoke n =>
    (.call i (Tools.schema ts n) {} true .idle, [.start i (Tools.describe ts n)])
  | .between i, .endBlock => (.between i, [.seal i])
  | .call i root ks ok .idle, .parameter key flag => beginField i root ks ok key flag
  | .call i root ks ok (.active k h v), .data s =>
    (.call i root ks ok (.active k h (v.append s)), [.data i v.encoding s])
  | .call i root ks ok (.active k h v), .endParameter =>
    let (kind, tail) := v.finish h
    (.call i root ks (ok && kind.isSome) .idle, [endField i k h kind tail])
  | .call i root ks ok .duplicate, .endParameter => (.call i root ks ok .idle, [])
  | .call i root ks ok .idle, .endInvoke =>
    let missing := (Glimmer.Schema.required root).filter (fun k => !ks.contains k)
    (.between (i+1), [.close i ok missing])
  | w, _ => (w, [])

end Writer
end DeepSeek
