import Kimi.Parser

/-! Run from the repository root with lake env lean --run examples/KimiUse.lean.
The input consists of two independent calls to read_file. -/
open Kimi

def showDelta (e : Event) : IO Unit := do
  match e with
  | .text .response s => IO.println s!"Visible text {repr s}"
  | .text .reasoning _ => pure ()  -- keep reasoning off the public channel
  | .start i info => IO.println s!"Call {i} {info.name}"
  | .seal n => IO.println s!"Tools section closed with {n} calls"
  | _ =>
    if let some i := e.index? then
      if !e.arguments.isEmpty then IO.println s!"  append [{i}] {repr e.arguments}"
    if let .close i _ err := e then IO.println s!"  [{i}] complete = {err.isNone}"

def main : IO Unit := do
  let v ← Vocab.load (← Vocab.defaultPath)
  let j ← IO.ofExcept <| Glimmer.Json.parse (← IO.FS.readFile "examples/kimi-batch.jsonl")
  let tools ← IO.ofExcept <| Tools.fromJson (j.getObjValD "tools")
  let ids ← IO.ofExcept <| (j.getObjValD "tokens").getArr?.bind (·.mapM Glimmer.Json.getNat?)
  let mut p := Parser.new v tools .thinking
  let mut out : Output := {}
  for id in ids do
    let (next, events) := p.feed #[id]
    for e in events do showDelta e
    out := out.consume events
    p := next
  let (last, events) := p.finish .eof
  let session := Result.mk (out.consume events) last.status
  let batch := parse v tools ids .thinking .eof
  unless session == batch do throw (IO.userError "different streaming and batch results")
  for c in session.output.calls do
    IO.println s!"[{c.index}] {c.info.name} {c.arguments} candidate = {c.candidate}"
  IO.println s!"Finished {repr session.status.reason}, fault = {repr session.status.fault}"
