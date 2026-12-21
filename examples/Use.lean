import Glimmer.Parser

open Glimmer

-- A template continuation. The first call is shell(command, timeout).
-- The second call is probe(). Neither the prompt nor tool results are inputs.
def chunks : Array (Array TokenId) := #[
  #[328,19669,200023,10026,290,20039,22175,26,200007],
  #[200022,140680,328,34564,9426,200023,40,33255,50337,123688,460,40,33255,38,68137,1327,508,39791,1153],
  #[40,33255,38,16691,1327,508,9830,1110,14343],
  #[430,89,64929,430,93,695,33255],
  #[38,16691,460,40,33255,38,16691,1327,508,41186,1110,1642],
  #[695,33255,38,16691,460,695,33255,38,68137,460,695,33255,50337,123688,42,200007],
  #[200022,140680,328,41,79394,200023,40,33255,50337,123688,460,40,33255,38,68137,1327,508,79394,1153],
  #[695,33255,38,68137,460,695,33255,50337,123688,42,200008]
]

def registry := r#"[
  {"name":"shell","parameters":{"properties":{"command":{"type":"string"},"timeout":{"type":"integer"}},"required":["command"]}},
  {"name":"probe","parameters":{"properties":{}}}
]"#

def inspectEvents (es : Array Event) : IO Unit := do
  for e in es do
    match e with
    | .text .reasoning s => IO.println s!"private reasoning ({s.length} characters)"
    | .text _ s => IO.print s
    | .start i info => IO.println s!"call {i}   {info.name}"
    | .raw i _ s => IO.println s!"raw  {i}   {repr s}"
    | .seal n => IO.println s!"block closed through {n} calls"
    | _ => pure ()
    if let some i := e.index? then
      unless e.arguments.isEmpty do IO.println s!"JSON {i} + {e.arguments}"

def main : IO Unit := do
  let v ← Vocab.load
  let tools ← IO.ofExcept (Tools.parse registry)
  let mut p := Parser.new v tools
  let mut out : Output := {}
  for part in chunks do
    let (next, es) := p.feed part
    p := next
    inspectEvents es
    out := out.consume es
  let (final, es) := p.finish .eof
  inspectEvents es
  out := out.consume es
  for c in out.calls do
    IO.println s!"{c.index} {c.info.name} {c.arguments} complete={c.complete} clean={out.clean c.index}"
  unless (Result.mk out final.status) == parse v tools chunks.flatten do
    throw (IO.userError "stream and batch differ")
  -- Fork the input at an earlier cutoff. A real client finishes only once.
  let shortened := parse v tools (chunks.extract 0 7).flatten .length
  IO.println s!"cutoff: {shortened.status.closed} closed, current={shortened.status.current}, fault={repr shortened.status.fault}"
