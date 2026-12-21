import DeepSeek.Parser

open DeepSeek

-- These IDs are the assistant continuation in stream.jsonl.
def chunks : Array (Array TokenId) := #[
  #[15205,270,10451,1752,16,128822,18912,5640],
  #[13849,26114,478,30],
  #[128825,10699,1018,30,128825,34756,2329,1281,85360,2366,1795,3816],
  #[30,128825,10767,2329,1281,9860,4,3418,1281,11476,3320,24483],
  #[52002,16,78291,1718],
  #[128825,10767,1018,30,128825,10767,2329,1281,12678,4,3418,1281,19836,3320,61,19],
  #[14,223,1484,63],
  #[1718,128825,10767,1018,1718,128825,34756,1018],
  #[30,128825,34756,2329,1281,14346,3816],
  #[30,128825,10767,2329,1281,12066,4,3418,1281,11476,3320,3465,27438],
  #[343,86,58878,1313,14060],
  #[1718,128825,10767,1018,1718,128825,34756,1018],
  #[1718,128825,10699,32,1]
]

def toolsJson := r#"[
  {"type":"function","namespace":"repo","function":{"name":"read","parameters":{"type":"object","properties":{"path":{"type":"string"},"lines":{"type":"array"}},"required":["path"]}}},
  {"name":"search","parameters":{"type":"object","properties":{"query":{"type":"string"}},"required":["query"]}}
]"#

def showPacket (es : Array Event) : IO Unit := do
  for e in es do
    match e with
    | .text .reasoning _ => continue  -- keep private
    | .text .content s => IO.println s!"Reply + {s}"
    | .start i info => IO.println s!"Call {i}  {info.qualifiedName}"
    | .data i _ raw => IO.println s!"Preview {i} + {repr raw}"
    | .close i ok _ => IO.println s!"Call {i} closed  complete={ok}"
    | .seal n => IO.println s!"Block closed  {n} calls"
    | _ => pure ()
    if let some i := e.index? then
      unless e.arguments.isEmpty do IO.println s!"JSON {i} + {repr e.arguments}"

def main (args : List String) : IO Unit := do
  let v ← Vocab.load
  let tools ← IO.ofExcept (Tools.parse toolsJson)
  let cut := args.contains "--cut"
  let parts := if cut then chunks.extract 0 10 else chunks
  let reason := if cut then End.length else End.eof
  let mut p := Parser.new v tools .thinking
  let mut out : Output := {}
  for part in parts do
    let (next, es) := p.feed part
    showPacket es
    out := out.consume es
    p := next
  let (done, es) := p.finish reason
  showPacket es
  let result : Result := ⟨out.consume es, done.status⟩
  unless result == parse v tools parts.flatten .thinking reason do
    throw (IO.userError "batch and stream disagree")
  IO.println s!"End {repr done.status.reason}  fault={repr done.status.fault}"
  for c in result.output.calls do
    IO.println s!"{c.index}  {c.info.qualifiedName}  {c.arguments}"
    IO.println s!"closed={c.closed} complete={c.complete} candidate={result.candidate c.index}"
    if let some (info, obj) := result.candidate? c.index then
      if let some path := obj.lookup "path" then
        IO.println s!"Check {info.qualifiedName} path {path.compress}"
  -- A candidate still needs full schema checks and permission to execute.
