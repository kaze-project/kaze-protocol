import Glimmer.Schema

/-!
A V4.1 registry uses exactly one optional namespace component. The public
wire name is kept even for an unknown or ill-formed tool. No alias search.
-/
namespace DeepSeek

abbrev Json := Glimmer.Json
abbrev Kind := Glimmer.Kind
abbrev Tool := Glimmer.Tool
abbrev Tools := List Tool

structure CallInfo where
  qualifiedName : String
  name : String
  ns : Option String
  validName : Bool
  registered : Bool
  deriving Inhabited, Repr, BEq

namespace Tools

def splitName (s : String) : Option (Option String × String) :=
  match s.splitOn "::" with
  | [name] => if name.isEmpty then none else some (none, name)
  | [ns, name] => if ns.isEmpty || name.isEmpty then none else some (some ns, name)
  | _ => none

def lookup (ts : Tools) (n : String) : Option Tool :=
  ts.find? (fun t => t.name == n)

def schema (ts : Tools) (n : String) : Json :=
  ((lookup ts n).map (·.parameters)).getD .null

def describe (ts : Tools) (wire : String) : CallInfo :=
  match splitName wire with
  | some (ns, name) => ⟨wire, name, ns, true, (lookup ts wire).isSome⟩
  | none => ⟨wire, wire, none, false, false⟩

private def namespaceOf (obj : Json) : Except String (Option String) := do
  let value := obj.getObjValD "namespace"
  if value.isNull then return none
  let s ← match value with
    | .str s => pure s
    | j => do (← j.getObjVal? "name").getStr?
  if s.isEmpty || s.contains "::" then throw s!"invalid namespace '{s}'"
  return some s

def parseTool (j : Json) : Except String Tool := do
  let f := (j.lookup "function").getD j
  let s ← match f with
    | .str s => pure s
    | x => do (← x.getObjVal? "name").getStr?
  let some (ns, name) := splitName s | throw s!"invalid tool name '{s}'"
  let mut space := ns
  for obj in [j, f] do
    if let some n ← namespaceOf obj then
      if space.any (· != n) then throw s!"conflicting namespaces for '{s}'"
      space := some n
  let qualified := match space with
    | none => name
    | some n => n ++ "::" ++ name
  if splitName qualified != some (space, name) then throw s!"ambiguous tool name '{qualified}'"
  return { name := qualified, parameters := f.getObjValD "parameters" }

def fromJson (j : Json) : Except String Tools := do
  let mut seen : Std.HashSet String := {}
  let mut result := #[]
  for entry in (← j.getArr?) do
    let t ← parseTool entry
    if seen.contains t.name then throw s!"duplicate tool '{t.name}'"
    seen := seen.insert t.name
    result := result.push t
  return result.toList

def parse (s : String) : Except String Tools := (Glimmer.Json.parse s).bind fromJson

end Tools
end DeepSeek
