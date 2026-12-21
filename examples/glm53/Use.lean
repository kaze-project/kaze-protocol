import Glm53.Parser

open Glm53

def registry := r#"[
  {"type":"function","function":{"name":"read","parameters":{"type":"object",
   "properties":{"path":{"type":"string"},"lines":{"type":"array","items":{"type":"integer"}}},
   "required":["path"],"additionalProperties":false}}}
]"#

-- The prompt already ends with <|assistant|><think>. Feed the new IDs only.
def chunks : Array (Array TokenId) := #[
  #[98667,118924,100638,1773,154842,123823,99868],
  #[105371,100638,1773,154843,878,154847,2343,154848,154849,3548],
  #[8193,7197,154850,154847,7968,154848,154849,58,16,11],
  #[220,98360,60,154850,154844,154843,878,154847,2343,154848,154849,23774,12691],
  #[11022,7197,154850,154844,154829]
]

def observe (es : Array Event) : IO Unit := do
  for e in es do
    match e with
    | .text .reasoning _ => pure ()   -- Keep separate from the visible reply.
    | .text .content s => IO.print s
    | .call i name _ => IO.println s!"\n#{i} {name}"
    | .parameter _ key _ _ _ => IO.print s!" {key} = "
    | .data _ _ raw => IO.print raw
    | .endParameter .. => IO.println ""
    | .close i _ => IO.println s!"#{i} closed"
    | _ => pure ()

def main : IO Unit := do
  let vocab ← Vocab.load
  let tools ← IO.ofExcept <| Tools.parse registry
  let mut p := Parser.new vocab tools
  let mut out : Output := {}
  for ids in chunks do
    let (q, events) := p.feed ids
    p := q
    observe events
    out := out.consume events
  let (q, events) := p.finish .stop
  out := out.consume events
  unless Result.mk out q.status == parse vocab tools chunks.flatten .stop do
    throw (IO.userError "stream and batch differ")
  for c in out.calls do
    if c.clean then
      let some args := c.decoded? | throw (IO.userError "invalid JSON")
      IO.println s!"#{c.index} {c.name} {args.compress}"
      -- The host validates the full schema and permissions before execution.
  let cut := parse vocab tools (chunks.extract 0 4).flatten .length
  IO.println s!"cutoff closed={cut.status.closed} current={cut.status.current} fault={repr cut.status.fault}"
  unless cut.status.closed == 1 && cut.status.current == some 1 &&
      cut.status.fault == some .incompleteTool do
    throw (IO.userError "wrong partial call")
