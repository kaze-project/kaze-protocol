import Glm53
import TestData

/-! Native cross-checks of the independent, executable history semantics.
Only the short turns are expanded into complete lists of individual glyphs. -/
open Glm53

namespace Glm53.Tests

def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError s!"GLM-5.3 check failed for {msg}")

def agreement (v : Vocab) (ts : Tools) (ids : Array TokenId) (w : Nat) (end? : Option End)
    (whereAt : String) : IO Unit := do
  let d := Spec.run v ts ids.toList end?
  let (p, es) := (Parser.new v ts).deliver (TestData.chunks ids w).toList end?
  let x : Result := ⟨Output.consume {} es, p.status⟩
  check (d.document.result ts d.pending.length == x) s!"{whereAt} document"
  check (d.events.flatMap Event.atoms == es.toList.flatMap Event.atoms) s!"{whereAt} events"
  check (p.status.heldBytes ≤ 3) s!"{whereAt} UTF-8 residual"
  if let some r := end? then check (x == parse v ts ids r) s!"{whereAt} one-shot"
  if p.status.terminal then
    let (q, late) := p.feed #[154842, 154843, 455, 154844, 999999]
    check (late.isEmpty && q.status == p.status && (q.finish .stop).1.status == p.status)
      s!"{whereAt} terminal"

def streamed (v : Vocab) (ts : Tools) (ids : Array TokenId) (w : Nat) : Result := Id.run do
  let mut p := Parser.new v ts
  let mut o : Output := {}
  for b in TestData.chunks ids w do
    let (q, es) := p.feed b
    p := q
    o := o.consume es
  let (q, es) := p.finish
  return ⟨o.consume es, q.status⟩

def fixture (v : Vocab) (ts : Tools) (row : TestData.Case) (msg : String) : IO Nat := do
  let result := parse v ts row.ids
  let o := result.output
  check (result.status.reason == some .eof && result.status.fault.isNone) s!"{msg} termination"
  check ((row.expected.getObjValD "content").getStr?.toOption == some o.content) s!"{msg} text"
  check ((row.expected.getObjValD "reasoning").getStr?.toOption == some o.reasoning)
    s!"{msg} reasoning"
  let cs ← IO.ofExcept <| (row.expected.getObjValD "calls").getArr?
  check (cs.size == o.calls.size && cs.size == result.status.closed) s!"{msg} count"
  for c in o.calls, expected in cs, i in [:cs.size] do
    check (c.index == i && c.clean && c.complete && c.preview.isNone) s!"{msg} #{i}"
    check ((expected.getObjValD "name").getStr?.toOption == some c.name) s!"{msg} #{i} name"
    let some args := c.decoded? | throw (IO.userError s!"{msg} #{i} invalid arguments")
    check (args.compress == (expected.getObjValD "arguments").compress) s!"{msg} #{i} arguments"
  for w in [1, 2, 7, 32, 257] do
    check (streamed v ts row.ids w == result) s!"{msg} width {w}"
  if row.ids.size > 180 then return 0
  for k in [:row.ids.size+1] do
    let sub := row.ids.extract 0 k
    agreement v ts sub (k%7+1) none s!"{msg} live cut {k}"
    agreement v ts sub (k%11+1) (some .length) s!"{msg} final cut {k}"
  return row.ids.size+1

def unusual (v : Vocab) (ts : Tools) : IO Unit := do
  let bad : Vocab := ⟨.empty⟩
  check (!bad.wellFormed && (parse bad ts #[0]).status.fault == some (.invalidToken 0))
    "invalid vocabulary"
  let mut seed := 531022
  let pool := #[0,10,16,28,58,60,64,97,132,187,198,220,255,455,14978,
    154820,154827,154828,154829,154838,154841,154842,154843,154844,154847,154848,
    154849,154850,154855,154856,999999]
  let ends : Array (Option End) :=
    #[none, some .eof, some .stop, some .cancelled, some .user, some .length]
  let start := #[154842,154843,455,154847,64,154848,154849]
  for i in [:1000] do
    let mut ids := start.extract 0 (i%8)
    for _ in [:i%24] do
      seed := (1664525 * seed + 1013904223) % 4294967296
      ids := ids.push (if seed%5 == 0 then seed%154880 else pool[seed%pool.size]!)
    agreement v ts ids (i%9+1) ends[i%ends.size]! s!"random {i}"

-- Terminal number lexemes and two different UTF-16 surrogate pairs, in
-- consecutive members of the same object. Check the actual decoded tree.
def nested (v : Vocab) : IO Unit := do
  let ids := #[154843,455,154847,64,154848,154849,58,16,54363,87,788,1866,1335,88,8897,2921,
    42276,71323,104127,35,3770,1150,98503,497,17,13980,60,154850,154847,65,154848,154849,4913,
    77,51711,22,13,15,68,10,100590,92,154850,154847,66,154848,154849,58,11928,71323,23,101135,
    3770,4103,16,36,1,60,154850,154844]
  let ts ← IO.ofExcept <| Tools.parse
    r#"[{"name":"get","parameters":{"properties":{"a":{"type":"array"},"b":{"type":"object"},"c":{"type":"array"}}}}]"#
  let r := streamed v ts ids 1
  let some c := r.output.calls[0]? | throw (IO.userError "missing nested call")
  let some a := c.decoded? | throw (IO.userError "incomplete nested call")
  check (c.clean && a.compress ==
    r#"{"a":[1,{"x":true,"y":[null,"😀",2]}],"b":{"n":-7.0e+04},"c":["𝄞"]}"#)
    s!"nested argument decoding {a.compress}"

-- zai-org/GLM-4.7 at 602d01e renders both "12" and 12 as this same call.
-- These are original 4.7 IDs, including the single BPE token for 12.
def glm47 (v : Vocab) : IO Unit := do
  let ts ← IO.ofExcept <| Tools.parse
    r#"[{"name":"read","parameters":{"type":"object","properties":{"path":{"type":"string"}},"required":["path"],"allOf":[{}]}}]"#
  let ids := #[151352, 878, 151356, 2343, 151357, 151358, 98886, 151359, 151353]
  let r := streamed v ts (ids.map Glm47.reindex) 1
  let some c := r.output.calls[0]? | throw (IO.userError "missing GLM-4.7 read call")
  check (c.clean && c.name == "read" && c.decoded?.map (·.compress) == some r#"{"path":"12"}"#)
    "GLM-4.7 required string"
  let empty := parse v ts (#[151352, 878, 151353].map Glm47.reindex)
  check (empty.output.calls[0]?.map (·.issues) == some #[.missing "path"])
    "GLM-4.7 missing path"

end Glm53.Tests

def Glm53.Tests.run : IO Unit := do
  let v ← Vocab.load
  let mut cuts := 0
  let mut count := 0
  for name in ["turns", "coding"] do
    let corpus ← TestData.load s!"tests/glm53/{name}.json"
    for row in corpus.cases, i in [:corpus.cases.size] do
      cuts := cuts + (← Tests.fixture v corpus.tools row s!"{name} turn {i}")
      count := count+1
  Tests.check (count == 20) "fixture count"
  Tests.nested v
  Tests.glm47 v
  Tests.unusual v (← IO.ofExcept <| Tools.parse "[{\"name\":\"get\"}]")
  IO.println s!"GLM-5.3 OK • {count} turns • {cuts} live & final cuts • 1000 mixed streams"
