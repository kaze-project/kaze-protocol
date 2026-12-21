import DeepSeekData
/-! Native benchmarks. Token arrays and tools are prepared before timing. -/

open DeepSeek

namespace Bench

inductive Strategy where
  | batch | stream | collect | sink
  deriving BEq

def asStrategy : String → IO Strategy
  | "batch" => pure .batch
  | "stream" => pure .stream
  | "collect" => pure .collect
  | "sink" => pure .sink
  | s => throw <| IO.userError s!"unknown mode {s}"

def bytes (n : Nat) (e : Event) : Nat :=
  match e with
  | .text _ s => n + s.utf8ByteSize
  | _ => n + e.arguments.utf8ByteSize

def total (o : Output) : Nat :=
  o.calls.foldl (fun n c => n + c.arguments.utf8ByteSize)
    (o.reasoning.utf8ByteSize + o.content.utf8ByteSize)

structure Consumer where
  p : Parser
  o : Output := {}
  seen : Nat := 0

@[inline] def feed (mode : Strategy) (s : Consumer) (xs : Array TokenId) : Consumer :=
  let ⟨p, o, n⟩ := s
  match mode with
  | .stream =>
    let (q, es) := p.feed xs
    ⟨q, o, es.foldl bytes n⟩
  | .collect =>
    let (q, es) := p.feed xs
    ⟨q, o.consume es, n⟩
  | .sink =>
    let (q, k) := p.feedWith bytes n xs
    ⟨q, o, k⟩
  | .batch =>
    let (q, out) := p.feedWith Output.add o xs
    ⟨q, out, n⟩

def finish (s : Consumer) : Nat :=
  let ⟨p, o, n⟩ := s
  let (q, es) := p.finish
  if q.status.fault.isSome then 0 else es.foldl bytes (n + total o)

structure Work where
  m : Mode
  xs : Array TokenId
  parts : Array (Array TokenId)

@[noinline] def turn (v : Vocab) (ts : Tools) (mode : Strategy) (w : Work) : Nat := Id.run do
  if mode == .batch then
    return total (parse v ts w.xs w.m).output
  let mut s : Consumer := {p := Parser.new v ts w.m}
  for x in w.parts do s := feed mode s x
  return finish s

def percent (a : Array Nat) (p : Nat) : Nat :=
  a[(a.size*p + 99) / 100 - 1]?.getD 0

/-- Clock each feed separately, outside the throughput run. No serialization. -/
def timings (v : Vocab) (ts : Tools) (mode : Strategy) (work : Array Work) (rounds : Nat) :
    IO (Array Nat) := do
  let mut times := #[]
  let mut chk := 0
  for _ in [:rounds] do
    for w in work do
      if mode == .batch then
        let start ← IO.monoNanosNow
        chk := chk + turn v ts mode w
        let stop ← IO.monoNanosNow
        times := times.push (stop - start)
      else
        let mut s : Consumer := {p := Parser.new v ts w.m}
        for xs in w.parts do
          let start ← IO.monoNanosNow
          s := feed mode s xs
          let stop ← IO.monoNanosNow
          times := times.push (stop - start)
        chk := chk + finish s
  if chk == 0 then throw <| IO.userError "empty output"
  return times.qsort

/-- Linux peak resident set in KiB, including startup, the vocabulary and the
driver. Keep timing and resident set measurements explicitly separate. -/
def peakKiB : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    for line in s.splitOn "\n" do
      if line.startsWith "VmHWM:" then
        let word := ((line.drop 6).trimAscii.copy.takeWhile Char.isDigit).copy
        return word.toNat?.getD 0
    return 0
  catch _ => return 0

def report (tokens delta checksum : Nat) (times : Array Nat := #[]) (tailNs : Nat := 0) : IO Unit := do
  let peak ← peakKiB
  IO.println <| Glimmer.Json.compress <| .mkObj [
    ("tokens", tokens), ("elapsedNs", delta), ("peakKiB", peak),
    ("tokensPerSecond", tokens * 1000000000 / max 1 delta),
    ("outputBytes", checksum), ("timedOperations", times.size),
    ("p50ns", percent times 50), ("p95ns", percent times 95), ("p99ns", percent times 99),
    ("maxNs", times.back?.getD 0), ("tailNs", tailNs)]

def corpus (v : Vocab) (data : DeepSeekData.Corpus) (mode : Strategy) (width rounds : Nat) : IO Unit := do
  let work := data.cases.map (fun c => Work.mk c.mode c.ids (DeepSeekData.chunks c.ids width))
  let tokens : Nat := work.foldl (fun a w => a + w.xs.size) 0
  let mut wanted := 0
  for w in work do
    let n := turn v data.tools .batch w
    unless n > 0 && turn v data.tools mode w == n do throw <| IO.userError "output mismatch"
    wanted := wanted + n
  let start ← IO.monoNanosNow
  let mut checksum := 0
  for _ in [:rounds] do
    for w in work do checksum := checksum + turn v data.tools mode w
  let delta := (← IO.monoNanosNow) - start
  unless checksum == wanted * rounds do throw <| IO.userError "checksum mismatch"
  let sampleCount := if tokens > 2000 then 12 else 80
  let samples ← timings v data.tools mode work (min rounds sampleCount)
  report (tokens * rounds) delta checksum samples

/-- Use constant auxiliary input space for the streaming memory tests. -/
def large (v : Vocab) (data : DeepSeekData.Corpus) (scenario : String) (mode : Strategy)
    (width n : Nat) : IO Unit := do
  let unicode := scenario == "cjk"
  let text := scenario == "text" || unicode
  let json := scenario == "json"
  let header : Array Nat := if text then #[128822] else
    #[128822, 271, 30, 128825, 10699, 1018, 30, 128825, 34756, 2329, 1281, 49897, 3816,
      30, 128825, 10767, 2329, 1281, 28381, 4, 3418, 1281, if json then 19836 else 11476, 3320]
  let ending := if text then #[1] else
    #[1718, 128825, 10767, 1018, 1718, 128825, 34756, 1018, 1718, 128825, 10699, 32, 1]
  let header := if json then header ++ #[10931] else header  -- ["
  let ending := if json then #[13747] ++ ending else ending  -- "]
  let ts := if json then [] else data.tools
  let size := header.size + n + ending.size
  let token := if unicode then 30594 else 19923  -- 你好 / Hello
  let block := Array.replicate width token
  let input := if mode == .batch then header ++ Array.replicate n token ++ ending else #[]
  let start ← IO.monoNanosNow
  let mut out := 0
  let mut tailNs := 0
  if mode == .batch then
    out := total (parse v ts input).output
  else
    let mut s := feed mode { p := Parser.new v ts } header
    for _ in [:n / width] do s := feed mode s block
    s := feed mode s (block.extract 0 (n % width))
    let t ← IO.monoNanosNow
    out := finish (feed mode s ending)
    tailNs := (← IO.monoNanosNow) - t
  let delta := (← IO.monoNanosNow) - start
  let expected := n * (if unicode then 6 else 5) + (if json then 2 else 0) + (if text then 0 else "{\"command\": \"\"}".utf8ByteSize)
  unless out == expected do throw <| IO.userError s!"wrong byte count {out}, expected {expected}"
  report size delta out #[] tailNs

end Bench

def main (args : List String) : IO Unit := do
  let [scenario, how, w, n] := args |
    throw <| IO.userError "deepseek_bench corpus|coding|text|cjk|string|json batch|stream|collect|sink width rounds_or_body_tokens"
  let width := w.toNat?.getD 0
  let count := n.toNat?.getD 0
  if width == 0 || count == 0 then throw <| IO.userError "expected positive width and count"
  let mode ← Bench.asStrategy how
  let v ← Vocab.load
  let data ← DeepSeekData.load (if scenario == "coding" then "tests/deepseek/coding.json" else "tests/deepseek/turns.json")
  match scenario with
  | "corpus" | "coding" => Bench.corpus v data mode width count
  | "text" | "cjk" | "string" | "json" => Bench.large v data scenario mode width count
  | _ => throw <| IO.userError "unknown scenario"
