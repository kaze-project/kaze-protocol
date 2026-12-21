import KimiChecks.Data
import Kimi.Spec.Template

/-! Native regression checks using the executable finite-word semantics. -/
namespace KimiChecks
open Kimi
open Glimmer (Json)

def check (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError s!"Kimi check failed: {message}")

def stream (v : Vocab) (ts : Tools) (mode : Mode) (parts : Array (Array TokenId))
    (r : End) : Result := Id.run do
  let mut p := Parser.new v ts mode
  let mut o : Output := {}
  for xs in parts do
    let (q, es) := p.feed xs
    p := q
    o := o.consume es
  let (q, es) := p.finish r
  return ⟨o.consume es, q.status⟩

def byteVocab : Vocab :=
  ⟨(Array.range 256).map fun i => Entry.ofBytes ⟨#[i.toUInt8]⟩⟩

def rank : Octet → Nat
  | .byte b => b.toNat
  | .ctrl (.tag .opening) => 163587
  | .ctrl (.tag .closing) => 163588
  | .ctrl .sep => 163589
  | .ctrl (.finish .eom) => 163586
  | .ctrl (.finish _) => 163585
  | .ctrl (.invalid n) => n

def testMessage : Spec.Assistant := {
  reasoning := some "试🙂 <|close|>think<|sep|>"
  content := "x\n🌙"
  calls := [
    ⟨"f\"&", .fields [⟨"a\"&", .string, "\n\"\\\x00<|sep|>"⟩,
                     ⟨"", .number, "1.00E+20"⟩]⟩,
    ⟨"f\"&", .raw " \n{\"data\":[null,true,{\"k\":\"v\"}]} "⟩,
    ⟨"z", .fields []⟩]}

/-- Exercise all boundary conditions with a synthetic byte vocabulary.
This set runs even when no checkpoint is present. -/
def synthetic : IO Unit := do
  let ts := ["f\"&", "z"]
  for reasoning in [none, some "", testMessage.reasoning] do
    let a := {testMessage with reasoning}
    for style in [Spec.Style.completion, .unknownPrefill, .channels, .message none,
        .message (some "named\"&🌧")] do
      let xs := ((a.render style).map rank).toArray
      let r := parse byteVocab ts xs (a.mode style)
      let label := s!"{repr style} {repr reasoning}"
      check (r.output == a.expected ts && r.status == a.expectedStatus (some .eom)) label
      check (stream byteVocab ts (a.mode style) (chunks xs 1) .length == r) label
      check (r == (Spec.run byteVocab ts (a.mode style) xs.toList (some .eof)).result ts) label
  let p := Parser.new byteVocab [] .response
  let (q, es) := p.feed #[0xf0,0x9f,0x8c]
  check (es.isEmpty && q.status.heldBytes == 3) "three pending bytes"
  let (done, es) := q.finish .cancelled
  check (es.isEmpty && done.status.fault == some .incompleteUtf8) "unfinished scalar"
  let (late, es) := done.feed #[0x99,163586]
  check (es.isEmpty && late.status == done.status) "late bytes"
  let (q, es) := q.feed #[0x99]
  check (es == #[.text .response "🌙"] && q.status.heldBytes == 0) "UTF-8 completion"
  for (xs, f) in [(#[256], Fault.invalidToken 256), (#[163589], .unexpectedControl),
      (#[0xc2,163587], .invalidUtf8), (#[0xed,0xa0], .invalidUtf8),
      (#[0xf4,0x90], .invalidUtf8), (#[0xc0], .invalidUtf8), (#[163587], .incompleteTag)] do
    check ((parse byteVocab [] xs).status.fault == some f) s!"{repr f}"
  IO.println "OK • Kimi • 15 byte-split templates, UTF-8 and terminal boundaries"

def golden (v : Vocab) (ts : Tools) (c : Case) (short : Bool) : IO Unit := do
  let r := parse v ts c.ids c.mode
  let want := c.expected
  let o := r.output
  check (Mode.ofPrompt? v c.prompt == some c.mode) s!"{c.label} prompt"
  check (r.status.fault == none && r.status.reason == some .eom &&
      r.status.zone == .messageClosed && r.status.terminal) c.label
  check ((want.getObjValD "reasoning").getStr?.toOption == some o.reasoning &&
    (want.getObjValD "content").getStr?.toOption == some o.content) s!"{c.label} text"
  let calls ← IO.ofExcept <| (want.getObjValD "calls").getArr?
  check (calls.size == o.calls.size && calls.size == r.status.closed &&
         calls.size == o.sealedCount && r.status.current == none) s!"{c.label} count"
  for call in o.calls, expected in calls, i in [:calls.size] do
    check (call.index == i && call.candidate && call.closed &&
      some call.arguments == (expected.getObjValD "arguments").getStr?.toOption &&
      some call.info.name == (expected.getObjValD "name").getStr?.toOption) s!"{c.label} call {i}"
    let .ok (.obj _) := Json.parse call.arguments | throw (IO.userError "invalid arguments")
  for w in [1, 2, 7, 16, 1024] do
    check (stream v ts c.mode (chunks c.ids w) .cancelled == r) s!"{c.label} width {w}"
  check (parse v ts c.ids .auto == r) s!"{c.label} infer"
  if !short then return
  let mut p := Parser.new v ts c.mode
  let mut out : Output := {}
  for k in [:c.ids.size+1] do
    let prefixIds := c.ids.extract 0 k
    let label := s!"{c.label} cutoff {k}"
    let (t, tail) := p.finish .length
    let cut := Result.mk (out.consume tail) t.status
    check (tail.isEmpty && cut == parse v ts prefixIds c.mode .length) label
    check (cut == (Spec.run v ts c.mode prefixIds.toList (some .length)).result ts)
      s!"{label} spec"
    check (o.reasoning.startsWith out.reasoning && o.content.startsWith out.content) label
    for slot in out.calls do
      let some full := o.calls[slot.index]? | throw (IO.userError label)
      check (full.info == slot.info && full.arguments.startsWith slot.arguments &&
        (!slot.closed || slot == full)) label
    if let some id := c.ids[k]? then
      let (q, es) := p.feed #[id]
      p := q
      out := out.consume es
  let (later, es) := p.feed #[163587,22931,163589,163585,999999]
  check (later.status == p.status && es.isEmpty && out == o) s!"{c.label} suffix"

def official (v : Vocab) : IO Unit := do
  for label in ["turns", "coding"] do
    let corpus ← load label
    for c in corpus.cases do golden v corpus.tools c (label == "turns")
    let n := corpus.cases.foldl (fun a c => a + c.ids.size) 0
    IO.println s!"OK • Kimi {label} • {corpus.cases.size} continuations • {n} tokens"

end KimiChecks
