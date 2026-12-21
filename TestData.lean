import Glimmer.Parser

/-! Shared input to the native tests and benchmarks. No model directory needed. -/

namespace TestData
open Glimmer

structure Case where
  ids : Array TokenId
  wire : String
  expected : Json
  deriving Inhabited

structure Corpus where
  tools : Tools
  cases : Array Case

def load (path : String := "tests/turns.json") : IO Corpus := do
  let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  IO.ofExcept do
    let tools ← Tools.fromJson (← j.getObjVal? "tools")
    let rows ← (← j.getObjVal? "cases").getArr?
    let cases ← rows.mapM fun r => do
      let ids ← (← (← r.getObjVal? "tokens").getArr?).mapM Json.getNat?
      let wire ← (← r.getObjVal? "wire").getStr?
      return Case.mk ids wire (← r.getObjVal? "expected")
    return ⟨tools, cases⟩

def chunks (xs : Array TokenId) (width : Nat) : Array (Array TokenId) := Id.run do
  let w := max 1 width
  let mut parts := #[]
  for j in [:(xs.size+w-1) / w] do
    let i := j*w
    parts := parts.push (xs.extract i (i+w))
  return parts

end TestData
