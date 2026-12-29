import Glimmer.Json
import Std.Data.HashSet
import Std.Data.TreeMap

/-!
Tool registry and type hints. This is type-directed *decoding* of untagged
ATEM data, not a JSON Schema validator. Tool authorization and full argument
validation stay with the caller.
-/
namespace Glimmer

structure Tool where
  name : String
  parameters : Json := .null
  deriving Inhabited

abbrev Tools := List Tool

namespace Tools

def lookup (tools : Tools) (name : String) : Option Tool :=
  tools.find? (fun t => t.name == name)

/-- Exact lookup wins. Never search by trailing component alone. -/
def normalize (tools : Tools) (emitted : String) : String :=
  if (lookup tools emitted).isSome then emitted
  else
    let head := (emitted.takeWhile (· != '.')).copy
    if head.isEmpty || head == emitted || (lookup tools head).isNone then emitted
    else if emitted == head ++ "." ++ head ||
        !tools.any (fun t => t.name.startsWith (head ++ ".")) then head
    else emitted

def parseFunction (j : Json) (ns : String := "") : Except String Tool := do
  let f := (j.getObjVal? "function").toOption.getD j
  let name ← (← f.getObjVal? "name").getStr?
  if name.isEmpty then throw "empty tool name"
  return { name := ns ++ name, parameters := f.getObjValD "parameters" }

/-- Accept OpenAI tools, the plain functions, and the namespace form in
chat_template.jinja. A registry must be unambiguous. -/
def fromJson (j : Json) : Except String Tools := do
  let ts ← j.getArr?
  let mut tools := #[]
  let mut seen : Std.HashSet String := {}
  for t in ts do
    let mut members := #[t]
    let mut ns := ""
    if let .str "namespace" := t.getObjValD "type" then
      let name ← (← t.getObjVal? "name").getStr?
      if name.isEmpty then throw "empty namespace"
      ns := name ++ "."
      members ← (← t.getObjVal? "tools").getArr?
    for m in members do
      let tool ← parseFunction m ns
      if seen.contains tool.name then throw s!"duplicate tool name {tool.name}"
      seen := seen.insert tool.name
      tools := tools.push tool
  return tools.toList

/-- Decode the JSON tool array once when creating a request. -/
def parse (s : String) : Except String Tools := (Json.parse s).bind fromJson

end Tools

/-- No hint means to try JSON first. Number includes the integer lexemes. -/
abbrev Hint := Option (List Kind)

namespace Hint

def admits (h : Hint) (k : Kind) : Bool :=
  match h with
  | none => true
  | some ks => ks.contains k

def hasString (h : Hint) : Bool := h.any (·.contains .string)

def onlyString (h : Hint) : Bool :=
  h.any fun ks => !ks.isEmpty && ks.all (· == .string)

def union (x y : Hint) : Hint := do
  return ((← x) ++ (← y)).eraseDups

def inter : Hint → Hint → Hint
  | none, k | k, none => k
  | some x, some y => some (x.filter (y.contains ·))

/-- A JSON value of this kind would be interpreted as raw text. -/
def keepsRaw (h : Hint) (k : Kind) :=
  hasString h && (k == .string || !admits h k)

end Hint

namespace JsonText.Cursor

/-- The outer kind of an open container is fixed. At top level an integer
lexeme may still acquire a fraction or exponent. Top-level member keys and
separator states cannot occur, but we conservatively wait even there. -/
def fixedFor (s : Cursor) (h : Hint) : Bool :=
  if !s.stack.isEmpty then true
  else match s.phase with
    | .after | .keyword _ | .str false _ => true
    | .num _ => !Hint.admits h .number
    | _ => false

/-- Sufficient online condition for a raw string even with a union schema.
The proof in Proof.Forced shows it is closed under arbitrary extensions. -/
def forced (s : Cursor) (h : Hint) : Bool :=
  s.dead || (Hint.keepsRaw h s.root && s.fixedFor h)

end JsonText.Cursor

namespace Schema

def types (s : String) : Hint :=
  match s.trimAscii.copy.toLower with
  | "string" | "str" | "char" | "text" | "varchar" => some [.string]
  | "integer" | "int" => some [.integer]
  | "number" | "float" | "double" => some [.number, .integer]
  | "boolean" | "bool" | "binary" => some [.boolean]
  | "null" => some [.null]
  | "array" | "list" | "arr" | "sequence" => some [.array]
  | "object" | "dict" | "map" => some [.object]
  | _ => none

def literal : Json → Kind
  | .str _ => .string
  | .num n => if n.contains '.' || n.contains 'e' || n.contains 'E' then .number else .integer
  | .null => .null
  | .bool _ => .boolean
  | .arr _ => .array
  | .obj _ => .object

def pointer (root : Json) (path : String) : Option Json := do
  if path == "#" then return root
  guard (path.startsWith "#/")
  let mut cur := root
  for part in (path.drop 2).copy.splitOn "/" do
    let key := (part.replace "~1" "/").replace "~0" "~"
    match cur with
    | .arr a => cur ← a[← key.toNat?]?
    | _ => cur ← (cur.getObjVal? key).toOption
  return cur

def depth : Nat := 32

/-- Resolve the object at the root of a tool's parameters. -/
def resolve (root : Json) : Nat → Json → Json
  | 0, _ => .null
  | n+1, j =>
    match j.getObjValD "$ref", j.getObjValD "allOf" with
    | .str path, _ => resolve root n ((pointer root path).getD .null)
    -- The empty conjunct adds no constraints. Keep the siblings on the parent.
    | _, .arr #[.obj #[]] => j
    | _, .arr #[a] => resolve root n a
    | _, _ => j

/-- Cache repeated references, and break cycles using an unknown hint. -/
abbrev Memo := Std.TreeMap String Hint

def inferCore (root : Json) : Nat → Json → StateM Memo Hint
  | 0, _ => pure none
  | n+1, j => do
    if let .bool false := j then return some []
    if let .str path := j.getObjValD "$ref" then
      if let some cached := (← get).get? path then return cached
      let some target := pointer root path | return none
      modify (·.insert path none)
      let h ← inferCore root n target
      modify (·.insert path h)
      return h
    let mut h : Hint := none
    if let .str t := j.getObjValD "type" then
      h := types t
    else if let .ok lit := j.getObjVal? "const" then
      h := some [literal lit]
    else if let .arr a := j.getObjValD "enum" then
      h := some (a.toList.map literal).eraseDups
    else if let .arr a := (j.getObjVal? "anyOf").toOption.getD (j.getObjValD "oneOf") then
      h := some []
      for part in a do
        h := Hint.union h (← inferCore root n part)
    else if let .arr a := j.getObjValD "allOf" then
      for part in a do
        h := Hint.inter h (← inferCore root n part)
    else if let .arr ts := j.getObjValD "type" then
      h := some []
      for t in ts do
        h := Hint.union h ((t.getStr?).toOption.bind types)
    else if (j.getObjVal? "properties").isOk || (j.getObjVal? "additionalProperties").isOk then
      h := some [.object]
    else if (j.getObjVal? "items").isOk then
      h := some [.array]
    if let .bool true := j.getObjValD "nullable" then
      h := Hint.union h (some [.null])
    return h

def inferTypes (root j : Json) : Hint := ((inferCore root depth j).run {}).1

structure Property where
  hint : Hint := none
  unexpected : Bool := false
  deriving Inhabited, Repr, BEq

def property (root : Json) (key : String) : Property :=
  let obj := resolve root depth root
  let props := obj.getObjValD "properties"
  match props.getObjVal? key with
  | .ok sch => { hint := inferTypes root sch }
  | .error _ =>
    match obj.getObjValD "additionalProperties" with
    | .obj m => { hint := inferTypes root (.obj m) }
    | .bool b => { unexpected := !b }
    | _ => { unexpected := !props.isNull }

def required (root : Json) : List String :=
  match (resolve root depth root).getObjValD "required" with
  | .arr a => a.toList.filterMap (·.getStr?.toOption)
  | _ => []

end Schema

/-- Decoding result, expressed as an already encoded JSON value. -/
structure Encoded where
  kind : Kind
  json : String
  deriving Repr, BEq, Inhabited

/-- Trimming an already tight JSON value can reuse even a large input. -/
def wholeOrCopy (t : String.Slice) : String :=
  if t.startInclusive.offset.byteIdx = 0 ∧ t.endExclusive.offset.byteIdx = t.str.utf8ByteSize
  then t.str else t.copy

@[simp] theorem wholeOrCopy_eq (t : String.Slice) : wholeOrCopy t = t.copy := by
  unfold wholeOrCopy
  split
  · next h =>
    apply String.toByteArray_inj.mp
    rw [String.Slice.toByteArray_copy, h.1, h.2, ← String.size_toByteArray, ByteArray.extract_zero_size]
  · rfl

/-- If strings are explicitly admitted, preserve the exact raw spelling
unless a *different* admitted kind parses. Without string hints accept any
JSON value, even if it needs a type-mismatch diagnostic. -/
def encodeClassified (h : Hint) (raw : String) (kind : Option Kind) : Encoded :=
  let asString := fun _ : Unit => Encoded.mk .string (JsonText.quote raw)
  if Hint.onlyString h then asString ()
  else
    match kind with
    | none => asString ()
    | some k =>
      if Hint.keepsRaw h k then asString ()
      else ⟨k, wholeOrCopy raw.trimAscii⟩

/-- Whole-field semantics, independent of incremental classification. -/
def encodeValue (h : Hint) (raw : String) : Encoded :=
  encodeClassified h raw (JsonText.classify raw.trimAscii.copy)

end Glimmer
