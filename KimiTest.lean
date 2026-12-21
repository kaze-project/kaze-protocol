import KimiChecks

/-- A length-prefixed byte dump for independent tokenizer verification. -/
def dump (v : Kimi.Vocab) : IO Unit := do
  let mut out := ByteArray.empty
  for e in v.entries do
    let b := e.bytes
    out := (out.push b.size.toUInt8).push (b.size / 256).toUInt8
    out := b.data.foldl ByteArray.push out
  (← IO.getStdout).write out

def main (args : List String) : IO Unit := do
  let v ← Kimi.Vocab.load (← Kimi.Vocab.defaultPath)
  match args with
  | ["--dump"] => dump v
  | [] => KimiChecks.synthetic; KimiChecks.official v
  | _ => throw (IO.userError "kimi_test [--dump]")
