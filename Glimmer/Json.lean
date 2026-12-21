import Glimmer.JsonText

/-!
A small configuration and transport value. The shared JSON recognizer checks
syntax. A separate observer builds the tree, preserving numeric lexemes.
Streaming argument parsing never needs to build such a tree. Keeping this
module in Init avoids initializing Lean's elaborator in the native service.
-/
namespace Glimmer

inductive Json where
  | null
  | bool (b : Bool)
  | num (lexeme : String)
  | str (s : String)
  | arr (xs : Array Json)
  | obj (xs : Array (String × Json))
  deriving Inhabited

namespace Json

instance : Coe String Json := ⟨.str⟩
instance : Coe Bool Json := ⟨.bool⟩
instance : Coe Nat Json := ⟨fun n => .num (toString n)⟩

def mkObj (xs : List (String × Json)) := Json.obj xs.toArray

def isNull : Json → Bool
  | .null => true
  | _ => false

def getStr? : Json → Except String String
  | .str s => .ok s
  | _ => .error "expected a string"

def getBool? : Json → Except String Bool
  | .bool b => .ok b
  | _ => .error "expected a boolean"

def getArr? : Json → Except String (Array Json)
  | .arr xs => .ok xs
  | _ => .error "expected an array"

def getNat? (j : Json) : Except String Nat := do
  let .num s := j | throw "expected a natural number"
  let some n := s.toNat? | throw "expected a natural number"
  return n

def lookup (j : Json) (key : String) : Option Json := do
  let .obj xs := j | none
  return (← xs.findRev? (·.1 == key)).2

def getObjVal? (j : Json) (key : String) : Except String Json :=
  match j.lookup key with
  | some x => .ok x
  | none => .error s!"expected object with field '{key}'"

def getObjValD (j : Json) (key : String) : Json := (j.lookup key).getD .null

open JsonText

namespace Internal

inductive Frame where
  | array (xs : Array Json)
  | object (ps : Array (String × Json)) (key : String)

structure Builder where
  stack : List Frame := []
  result : Json := .null
  text : String := ""
  high : Nat := 0
  keyword : Json := .null

namespace Builder

def emit (b : Builder) (v : Json) : Builder :=
  match b.stack with
  | [] => { b with result := v }
  | .array xs :: rest => { b with stack := .array (xs.push v) :: rest }
  | .object ps key :: rest => { b with stack := .object (ps.push (key, v)) "" :: rest }

def close (b : Builder) : Builder :=
  match b.stack with
  | [] => b
  | .array xs :: rest => emit { b with stack := rest } (.arr xs)
  | .object ps _ :: rest => emit { b with stack := rest } (.obj ps)

def endString (b : Builder) (key : Bool) : Builder :=
  match key, b.stack with
  | true, .object ps _ :: rest =>
    { b with text := "", stack := .object ps b.text :: rest }
  | _, _ => emit { b with text := "" } (.str b.text)

def push (b : Builder) (c : Char) : Builder := { b with text := b.text.push c }

def unescape : Char → Char
  | 'n' => '\n'
  | 'r' => '\r'
  | 't' => '\t'
  | 'b' => '\x08'
  | 'f' => '\x0c'
  | c => c

def char (b : Builder) (key : Bool) (esc : Escape) (c : Char) : Builder :=
  match esc with
  | .normal =>
    if c == '"' then endString b key else if c == '\\' then b else push b c
  | .slash => if c == 'u' then b else push b (unescape c)
  | .hex 0 acc low =>
    let n := 16 * acc + (hexValue? c).getD 0
    if low then push b (Char.ofNat (65536 + (b.high - 0xd800) * 1024 + (n - 0xdc00)))
    else if n < 0xd800 || n ≥ 0xe000 then push b (Char.ofNat n)
    else { b with high := n }
  | _ => b

def number (b : Builder) : Builder := emit { b with text := "" } (.num b.text)

def step (b : Builder) (p q : Phase) (c : Char) : Builder :=
  match p with
  | .str key esc => char b key esc c
  | .num _ =>
    if let .num _ := q then push b c
    else if c == ']' || c == '}' then close (number b) else number b
  | .keyword [_] => emit b b.keyword
  | .keyword _ => b
  | _ =>
    match c with
    | '[' => { b with stack := .array #[] :: b.stack }
    | '{' => { b with stack := .object #[] "" :: b.stack }
    | ']' | '}' => close b
    | 'n' => { b with keyword := .null }
    | 't' => { b with keyword := .bool true }
    | 'f' => { b with keyword := .bool false }
    | _ => if let .num _ := q then push b c else b

end Builder
end Internal

open Internal

/-- Only the same language accepted by `JsonText.classify` is decoded here. -/
def parse (s : String) : Except String Json := do
  let mut cur : Cursor := {}
  let mut b : Builder := {}
  let mut i := 0
  for c in s do
    let next := cur.step c
    if let .error := next.phase then throw s!"invalid JSON at character {i}"
    b := b.step cur.phase next.phase c
    cur := next
    i := i + 1
  if cur.finish.isNone then throw "unfinished JSON"
  if let .num _ := cur.phase then b := b.number
  return b.result

/-- Compact transport serialization. Argument JSON is carried as a string. -/
def print (s : String) (v : Json) : String :=
  match v with
  | .null => s ++ "null"
  | .bool b => s ++ (if b then "true" else "false")
  | .num x => s ++ x
  | .str x => (x.foldl escChar (s.push '"')).push '"'
  | .arr xs =>
    let init := s.push '['
    let len := init.utf8ByteSize
    let out := xs.attach.foldl (fun a x =>
      print (if a.utf8ByteSize == len then a else a.push ',') x.val) init
    out.push ']'
  | .obj xs =>
    let init := s.push '{'
    let len := init.utf8ByteSize
    let out := xs.attach.foldl (fun a x =>
      let a := if a.utf8ByteSize == len then a else a.push ','
      let a := (x.val.1.foldl escChar (a.push '"')) ++ "\":"
      print a x.val.2) init
    out.push '}'
termination_by sizeOf v
decreasing_by
  all_goals
    have h := Array.sizeOf_lt_of_mem x.property
    simp_all only [Json.arr.sizeOf_spec, Json.obj.sizeOf_spec]
    first | omega | cases x with | mk p hp => cases p; simp_all; omega

def compress (j : Json) := print "" j

end Json
end Glimmer
