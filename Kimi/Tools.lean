import Kimi.Tag
import Std.Data.HashSet

/-! Configuration at the request boundary. Only exact names affect XTML
parsing. The grammar carries explicit value types irrespective of schema. -/
namespace Kimi.Tools
open Glimmer (Json)

def fromJson (j : Json) : Except String Tools := do
  let mut names := #[]
  let mut seen : Std.HashSet String := {}
  for t in ← j.getArr? do
    let name ← match t with
      | .str s => pure s
      | _ => do
        let f := (t.lookup "function").getD t
        (← f.getObjVal? "name").getStr?
    if name.isEmpty then throw "empty tool name"
    if seen.contains name then throw s!"duplicate tool name {name}"
    seen := seen.insert name
    names := names.push name
  return names.toList

def parse (s : String) : Except String Tools := (Json.parse s).bind fromJson

end Kimi.Tools
