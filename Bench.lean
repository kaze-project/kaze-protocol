import TestData
/-! Native benchmarks. Token arrays and tools are prepared before timing. -/

open Glimmer

namespace Bench

inductive Mode where
  | batch | stream | collect | sink
  deriving BEq

def asMode : String → IO Mode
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

@[inline] def feed (mode : Mode) (s : Consumer) (xs : Array TokenId) : Consumer :=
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
  xs : Array TokenId
  parts : Array (Array TokenId)

@[noinline] def turn (v : Vocab) (ts : Tools) (mode : Mode) (w : Work) : Nat := Id.run do
  if mode == .batch then
    return total (parse v ts w.xs).output
  let mut s : Consumer := {p := Parser.new v ts}
  for x in w.parts do s := feed mode s x
  return finish s

def percent (a : Array Nat) (p : Nat) : Nat :=
  a[(a.size*p + 99) / 100 - 1]?.getD 0

/-- Clock each feed separately, outside the throughput run. No serialization. -/
def timings (v : Vocab) (ts : Tools) (mode : Mode) (work : Array Work) (rounds : Nat) :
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
        let mut s : Consumer := {p := Parser.new v ts}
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
  IO.println <| Json.compress <| .mkObj [
    ("tokens", tokens), ("elapsedNs", delta), ("peakKiB", peak),
    ("tokensPerSecond", tokens * 1000000000 / max 1 delta),
    ("outputBytes", checksum), ("timedOperations", times.size),
    ("p50ns", percent times 50), ("p95ns", percent times 95), ("p99ns", percent times 99),
    ("maxNs", times.back?.getD 0), ("tailNs", tailNs)]

def corpus (v : Vocab) (data : TestData.Corpus) (mode : Mode) (width rounds : Nat) : IO Unit := do
  let work := data.cases.map (fun c => Work.mk c.ids (TestData.chunks c.ids width))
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
def large (v : Vocab) (data : TestData.Corpus) (scenario : String) (mode : Mode)
    (width n : Nat) : IO Unit := do
  let text := scenario == "text"
  let header := if text then #[328, 76976, 200023] else
    #[328, 34564, 9426, 200023, 40, 33255, 50337, 123688, 460, 40, 33255, 38, 68137,
      1327, 508, 39791, 1153, 40, 33255, 38, 16691, 1327, 508, 9830, 1110]
  let ending := if text then #[200008] else
    #[695, 33255, 38, 16691, 460, 695, 33255, 38, 68137, 460, 695, 33255, 50337, 123688, 42, 200008]
  -- An anonymous field containing a valid JSON array must stay undecided
  -- until the field ends. The brackets and quotes use single-byte BPE IDs.
  let nullable := scenario == "nullable"
  let json := scenario == "json" || nullable
  let header := if json then header ++ #[71, 14] else header
  let ending := if json then #[14, 73] ++ ending else ending
  let ts ← if nullable then
      IO.ofExcept <| Tools.parse
        r#"[{"name":"shell","parameters":{"properties":{"command":{"type":["string","null"]}}}}]"#
    else pure (if scenario == "unknown" || json then [] else data.tools)
  let size := header.size + n + ending.size
  let block := Array.replicate width 19873  -- Hello
  let input := if mode == .batch then header ++ Array.replicate n 19873 ++ ending else #[]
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
  let expected := n*5 + (if nullable then 6 else if json then 2 else 0) + (if text then 0 else "{\"command\": \"\"}".utf8ByteSize)
  unless out == expected do throw <| IO.userError s!"wrong byte count {out}, expected {expected}"
  report size delta out #[] tailNs

end Bench

def main (args : List String) : IO Unit := do
  let [scenario, how, w, n] := args |
    throw <| IO.userError "glimmer_bench corpus|coding|text|string|unknown|json|nullable batch|stream|collect|sink width rounds_or_body_tokens"
  let width := w.toNat?.getD 0
  let count := n.toNat?.getD 0
  if width == 0 || count == 0 then throw <| IO.userError "expected positive width and count"
  let mode ← Bench.asMode how
  let v ← Vocab.load
  let data ← TestData.load (if scenario == "coding" then "tests/coding.json" else "tests/turns.json")
  match scenario with
  | "corpus" | "coding" => Bench.corpus v data mode width count
  | "text" | "string" | "unknown" | "json" | "nullable" => Bench.large v data scenario mode width count
  | _ => throw <| IO.userError "unknown scenario"
