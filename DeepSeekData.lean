import DeepSeek.Parser

/-! Offline golden data shared by native tests and benchmarks. -/
namespace DeepSeekData
open DeepSeek

structure Case where
  ids : Array TokenId
  mode : Mode
  expected : Json
  deriving Inhabited

structure Corpus where
  tools : Tools
  cases : Array Case

def load (path : String := "tests/deepseek/turns.json") : IO Corpus := do
  let j ← IO.ofExcept <| Glimmer.Json.parse (← IO.FS.readFile path)
  IO.ofExcept do
    let tools ← Tools.fromJson (← j.getObjVal? "tools")
    let rows ← (← j.getObjVal? "cases").getArr?
    let cases ← rows.mapM fun r => do
      let ids ← (← (← r.getObjVal? "tokens").getArr?).mapM Glimmer.Json.getNat?
      let mode ← match r.getObjValD "mode" with
        | .str "chat" => pure Mode.chat
        | .str "thinking" => pure Mode.thinking
        | _ => throw "unknown fixture mode"
      let last ← (r.getObjValD "promptLast").getNat?
      unless Mode.fromPrompt? #[last] == some mode do throw "wrong prompt boundary"
      return Case.mk ids mode (← r.getObjVal? "expected")
    return ⟨tools, cases⟩

def chunks (xs : Array TokenId) (width : Nat) : Array (Array TokenId) := Id.run do
  let w := max 1 width
  let mut parts := #[]
  for j in [:(xs.size+w-1) / w] do
    let i := j*w
    parts := parts.push (xs.extract i (i+w))
  return parts

end DeepSeekData
