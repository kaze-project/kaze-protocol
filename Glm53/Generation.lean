import Glm53.Spec.Input
import Glm53.Grammar

/-! A single required GLM call, starting at the tool opener. Both the
reference matcher and the XGrammar export use the same instruction stream.
Only the reference matcher expands ordinary tokens into individual bytes. -/
namespace Glm53.Generation
open Glimmer (Utf8)

structure Shape where
  name : String
  keys : List String

/-- These checks also apply to shapes built directly by Lean clients. -/
def Shape.compatible (s : Shape) (ts : Tools) : Bool :=
  let root := schemaOf ts s.name
  registered ts s.name && !s.name.isEmpty &&
  s.name.toList.all (fun c => !ws c && c != '<') &&
  decide s.keys.Nodup && decide (Glimmer.Schema.required root = s.keys) &&
  s.keys.all fun k =>
    let p := Property.get root k
    !p.unexpected && p.plan == .string && !p.mismatch .string

abbrev Choice (ts : Tools) := { s : Shape // s.compatible ts = true }

private def checkKeys (j : Json) (allowed : List String) : Except String Unit := do
  let .obj fields := j | throw "expected a schema object"
  for (k, _) in fields do
    unless k ∈ allowed do throw s!"unsupported schema keyword '{k}'"

/-- Reject unsupported schemas instead of silently dropping constraints. -/
def choices (ts : Tools) : Except String (List (Choice ts)) := do
  if ts.isEmpty then throw "generation needs at least one tool"
  ts.mapM fun tool => do
    let root := tool.parameters
    checkKeys root ["type", "properties", "required", "additionalProperties", "description", "title", "allOf"]
    let .str "object" := root.getObjValD "type" | throw "expected object parameters"
    if let .ok j := root.getObjVal? "additionalProperties" then
      let _ ← j.getBool?
    if let .ok j := root.getObjVal? "allOf" then
      let .arr #[.obj #[]] := j | throw "only the empty allOf conjunct is supported"
    let .obj fields := root.getObjValD "properties" | throw "expected properties"
    let required ← ((root.getObjVal? "required").toOption.getD (.arr #[])).getArr?
    let keys ← required.toList.mapM Glimmer.Json.getStr?
    unless fields.size == keys.length do throw "all properties must be required"
    for (k, p) in fields do
      unless k ∈ keys do throw s!"optional property '{k}'"
      checkKeys p ["type", "title", "description"]
      let .str "string" := p.getObjValD "type" | throw s!"expected string property '{k}'"
    let s : Shape := ⟨tool.name, keys⟩
    if h : s.compatible ts then return ⟨s, h⟩
    throw s!"incompatible tool '{tool.name}'"

inductive Mark where
  | call | key | endKey | value | endCall
  deriving Inhabited

def Mark.id : Mark → TokenId
  | .call => 154843
  | .key => 154847
  | .endKey => 154848
  | .value => 154849
  | .endCall => 154844

/-- A capture includes its dedicated end-of-value token. -/
inductive Part where
  | mark (m : Mark)
  | literal (s : String)
  | capture

def field (key : String) : List Part :=
  [.mark .key, .literal key, .mark .endKey, .mark .value, .capture]

def program (s : Shape) : List Part :=
  [.mark .call, .literal s.name] ++ s.keys.flatMap field ++ [.mark .endCall]

def Part.ebnf : Part → String
  | .mark m => s!"Token({m.id})"
  | .literal s => Glimmer.JsonText.quote s
  | .capture => "payload"

def ebnf {ts : Tools} (cs : List (Choice ts)) : String :=
  let branches := cs.map fun c => String.intercalate " " ((program c.val).map Part.ebnf)
  "root ::= " ++ String.intercalate " | " branches ++ "\n" ++
    "payload ::= [\\x00-\\uD7FF\\uE000-\\U0010FFFF]* Token(154850)\n"

inductive Atom where
  | mark (m : Mark)
  | byte (b : UInt8)
  | capture (u : Utf8)

abbrev State := List Atom

def Part.atoms : Part → State
  | .mark m => [.mark m]
  | .literal s => s.toByteArray.data.toList.map Atom.byte
  | .capture => [.capture .ready]

def initial (s : Shape) : State := (program s).flatMap Part.atoms

def step : State → Octet → Option State
  | .mark m :: rest, .ctrl c => if c = control m.id then some rest else none
  | .byte b :: rest, .byte x => if b == x then some rest else none
  | .capture u :: rest, .byte b =>
    match decode u (.byte b) with
    | (u', []) | (u', [.char _]) => some (.capture u' :: rest)
    | _ => none
  | .capture .ready :: rest, .ctrl (.tag .endValue) => some rest
  | _, _ => none

def run (q : State) : List Octet → Option State
  | [] => some q
  | x :: xs => (step q x).bind fun r => run r xs

def accepts (s : Shape) (v : Vocab) (ids : List TokenId) : Bool :=
  (run (initial s) (Spec.expand v ids)).any List.isEmpty

/-- Stop tokens are considered separately. A stop is legal exactly when
the current word already matches. No stop is consumed by the program. -/
def allowed (v : Vocab) (q : State) (id : TokenId) : Bool :=
  match control id with
  | .finish _ => q.isEmpty
  | _ => (run q (Spec.piece v id)).isSome

/-- Keep all alternatives that share the observed prefix. -/
def residuals {ts : Tools} (cs : List (Choice ts)) (v : Vocab) (ids : List TokenId) :
    List State :=
  let xs := Spec.expand v ids
  cs.filterMap fun c => run (initial c.val) xs

def permits (v : Vocab) (qs : List State) (id : TokenId) : Bool :=
  qs.any fun q => allowed v q id

end Glm53.Generation
