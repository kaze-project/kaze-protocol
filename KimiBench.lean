import KimiChecks.Data
/-! Native benchmarks. Token arrays and tools are prepared before timing. -/

open Kimi
open Glimmer (Json)

namespace KimiBench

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
  mode : Kimi.Mode
  xs : Array TokenId
  parts : Array (Array TokenId)

@[noinline] def turn (v : Vocab) (ts : Tools) (mode : Mode) (w : Work) : Nat := Id.run do
  if mode == .batch then
    return total (parse v ts w.xs w.mode).output
  let mut s : Consumer := {p := Parser.new v ts w.mode}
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
        let mut s : Consumer := {p := Parser.new v ts w.mode}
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

def report (tokens delta checksum : Nat) (times : Array Nat := #[]) (peak tailNs : Nat := 0) : IO Unit := do
  IO.println <| Json.compress <| .mkObj [
    ("tokens", tokens), ("elapsedNs", delta), ("peakKiB", peak),
    ("tokensPerSecond", tokens * 1000000000 / max 1 delta),
    ("outputBytes", checksum), ("timedOperations", times.size),
    ("p50ns", percent times 50), ("p95ns", percent times 95), ("p99ns", percent times 99),
    ("maxNs", times.back?.getD 0), ("tailNs", tailNs)]

def corpus (v : Vocab) (data : KimiChecks.Corpus) (mode : Mode) (width rounds : Nat) : IO Unit := do
  let work := data.cases.map (fun c => Work.mk c.mode c.ids (if mode == .batch then #[] else KimiChecks.chunks c.ids width))
  let tokens : Nat := work.foldl (fun a w => a + w.xs.size) 0
  let mut wanted := 0
  for w in work do
    let n := turn v data.tools .batch w
    unless turn v data.tools mode w == n do throw <| IO.userError "output mismatch"
    wanted := wanted + n
  let start ← IO.monoNanosNow
  let mut checksum := 0
  for _ in [:rounds] do
    for w in work do checksum := checksum + turn v data.tools mode w
  let delta := (← IO.monoNanosNow) - start
  unless checksum == wanted * rounds do throw <| IO.userError "checksum mismatch"
  let peak ← peakKiB
  let sampleCount := if tokens > 2000 then 20 else 100
  let samples ← timings v data.tools mode work (min rounds sampleCount)
  report (tokens * rounds) delta checksum samples peak

private def ascii (v : Vocab) (s : String) : Array Nat :=
  let table := v.entries.extract 0 256
  s.toByteArray.data.map fun b => table.findIdx (·.bytes == ⟨#[b]⟩)

/-- Hold only one constant input block during streamed runs. Each ordinary
body rank contributes exactly five bytes. The timed suffix includes all
remaining controls, validation and collection of the final status. -/
@[noinline] def large (v : @& Vocab) (scenario : String) (mode : Mode) (width n : Nat) : IO Unit := do
  let op := fun s => #[163587] ++ ascii v s ++ #[163589]
  let cl := fun s => #[163588] ++ ascii v s ++ #[163589]
  let prefixIds := op "tools" ++ op "call tool=\"f\" index=\"1\""
  let stopIds := cl "message" ++ #[163586]
  let suffixIds := cl "call" ++ cl "tools" ++ stopIds
  let (initial, header, ending, extra) ← match scenario with
    | "text" | "auto" =>
      pure (if scenario == "auto" then Kimi.Mode.auto else .response, #[],
        cl "response" ++ stopIds, "")
    | "string" => pure (Kimi.Mode.tagged,
        prefixIds ++ op "argument key=\"k\" type=\"string\"",
        cl "argument" ++ suffixIds, "{\"k\":\"\"}")
    | "json" => pure (Kimi.Mode.tagged,
        prefixIds ++ op "argument key=\"k\" type=\"array\"" ++ ascii v "[\"",
        ascii v "\"]" ++ cl "argument" ++ suffixIds, "{\"k\":[\"\"]}")
    | "raw" => pure (Kimi.Mode.tagged,
        prefixIds ++ op "json type=\"object\"" ++ ascii v "{\"k\":\"",
        ascii v "\"}" ++ cl "json" ++ suffixIds, "{\"k\":\"\"}")
    | "header" => pure (Kimi.Mode.tagged,
        prefixIds ++ #[163587] ++ ascii v "argument key=\"",
        ascii v "\" type=\"string\"" ++ #[163589] ++ cl "argument" ++ suffixIds, "{\"\":\"\"}")
    | _ => throw (IO.userError "unknown workload")
  let size := header.size + n + ending.size
  let block := Array.replicate width 22931
  let input := if mode == .batch then header ++ Array.replicate n 22931 ++ ending else #[]
  let start ← IO.monoNanosNow
  let mut out := 0
  let mut tailNs := 0
  if mode == .batch then
    let r := parse v ["f"] input initial
    if r.status.fault.isSome then throw (IO.userError "invalid benchmark")
    out := total r.output
  else
    let mut s := feed mode {p := Parser.new v ["f"] initial} header
    for _ in [:n / width] do s := feed mode s block
    s := feed mode s (block.extract 0 (n % width))
    let t ← IO.monoNanosNow
    out := finish (feed mode s ending)
    tailNs := (← IO.monoNanosNow) - t
  let delta := (← IO.monoNanosNow) - start
  let expected := n*5 + extra.utf8ByteSize
  unless out == expected do throw (IO.userError s!"got {out} bytes, expected {expected}")
  report size delta out #[] (← peakKiB) tailNs

end KimiBench

def main (args : List String) : IO Unit := do
  let [scenario, how, w, n] := args |
    throw (IO.userError "kimi_bench turns|coding|text|string|json|raw|auto|header batch|stream|collect|sink width rounds_or_body_tokens")
  let width := w.toNat?.getD 0
  let count := n.toNat?.getD 0
  if width == 0 || count == 0 then throw (IO.userError "expected positive width and count")
  let mode ← KimiBench.asMode how
  let v ← Vocab.load (← Vocab.defaultPath)
  match scenario with
  | "turns" | "coding" => KimiBench.corpus v (← KimiChecks.load scenario) mode width count
  | _ => KimiBench.large v scenario mode width count
