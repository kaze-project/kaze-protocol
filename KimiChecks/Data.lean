import Kimi.Parser

namespace KimiChecks
open Kimi
open Glimmer (Json)

structure Case where
  label : String
  mode : Mode
  prompt : Array TokenId
  ids : Array TokenId
  expected : Json

structure Corpus where
  tools : Tools
  cases : Array Case

def load (name : String) : IO Corpus := do
  let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile s!"tests/kimi/{name}.json")
  IO.ofExcept do
    let tools ← Tools.fromJson (← j.getObjVal? "tools")
    let rows ← (← j.getObjVal? "cases").getArr?
    let cases ← rows.mapM fun x => do
      let label ← (← x.getObjVal? "label").getStr?
      let thinking ← (← x.getObjVal? "thinking").getBool?
      let m := if thinking then Mode.thinking else Mode.response
      let prompt ← (← (← x.getObjVal? "prompt_tail").getArr?).mapM Json.getNat?
      let ids ← (← (← x.getObjVal? "tokens").getArr?).mapM Json.getNat?
      return Case.mk label m prompt ids (← x.getObjVal? "expected")
    return ⟨tools, cases⟩

def chunks (xs : Array TokenId) (width : Nat) : Array (Array TokenId) := Id.run do
  let w := max width 1
  let mut parts := #[]
  for j in [:(xs.size+w-1) / w] do
    let i := j*w
    parts := parts.push (xs.extract i (i+w))
  return parts

end KimiChecks
