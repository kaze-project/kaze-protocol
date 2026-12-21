import DeepSeekData
import DeepSeek.Spec

open DeepSeek

namespace DeepSeekTests

def check (b : Bool) (label : String) : IO Unit := do
  unless b do throw <| IO.userError s!"failed {label}"

def stream (p : Parser) (parts : Array (Array TokenId)) (r : End) : Result := Id.run do
  let mut parser := p
  let mut o : Output := {}
  for xs in parts do
    let (q, es) := parser.feed xs
    parser := q
    o := o.consume es
  let (q, es) := parser.finish r
  return ⟨o.consume es, q.status⟩

def checkTurn (v : Vocab) (tools : Tools) (row : DeepSeekData.Case) (i : Nat)
    (allCuts spec : Bool) : IO Unit := do
  let label := s!"turn {i}, {repr row.mode}"
  let start := Parser.new v tools row.mode
  let y := parse v tools row.ids row.mode
  let t := y.status
  let o := y.output
  let want := row.expected
  let calls ← IO.ofExcept <| (want.getObjValD "calls").getArr?
  check (t.normalEnd && t.reason == some .eos && t.fault.isNone && t.current.isNone &&
    t.heldAtoms == 0 && t.heldBytes == 0 && o.sealedCount == calls.size &&
    t.closed == calls.size && o.calls.size == calls.size) s!"{label} terminal"
  check ((want.getObjValD "reasoning").getStr?.toOption == some o.reasoning &&
    (want.getObjValD "content").getStr?.toOption == some o.content) s!"{label} text"
  for c in o.calls, j in [:o.calls.size] do
    let msg := s!"{label} call {j}"
    let some ref := calls[j]? | throw <| IO.userError msg
    check (y.candidate j && c.closed && c.complete && c.preview.isNone && c.index == j &&
      c.info.ns == (ref.getObjValD "namespace").getStr?.toOption &&
      (ref.getObjValD "name").getStr?.toOption == some c.info.name) msg
    let some value := c.object? | throw <| IO.userError s!"{msg} missing object"
    let some (info, obj) := y.candidate? j | throw <| IO.userError s!"{msg} missing candidate"
    check (info == c.info && obj.compress == value.compress) s!"{msg} candidate contents"
    check (value.compress == (ref.getObjValD "arguments").compress) s!"{msg} arguments"
    let .obj fields := ref.getObjValD "arguments" | throw <| IO.userError s!"{msg} expected object"
    for (key, v) in fields do
      check ((obj.lookup key).map Glimmer.Json.compress == some v.compress) s!"{msg} key {repr key}"
  for w in [1, 2, 3, 8, 16, 64, 513] do
    let parts := #[#[]] ++ DeepSeekData.chunks row.ids w ++ #[#[]]
    check (stream start parts .cancelled == y) s!"{label} width {w}"
  if spec then
    let d := Spec.run v tools row.mode row.ids.toList (some .eof)
    check (d.result tools == y) s!"{label} vs finite-word semantics"
  if !allCuts then return
  let mut p := start
  let mut out : Output := {}
  let mut deltas := Array.replicate o.calls.size ""
  for k in [:row.ids.size+1] do
    if k > 0 then
      let (q, es) := p.feed #[row.ids[k-1]!]
      p := q
      out := out.consume es
      for event in es do
        if let some idx := event.index? then
          deltas := deltas.modify idx (· ++ event.arguments)
    let ids := row.ids.extract 0 k
    let tag := s!"{label} cutoff {k}"
    check (observe v tools ids row.mode == ⟨out,p.status⟩) s!"{tag} live"
    let (q, more) := p.finish .length
    let ended : Result := ⟨out.consume more, q.status⟩
    check (ended == parse v tools ids row.mode .length && q.status.terminal) s!"{tag} ended"
    check (o.reasoning.startsWith out.reasoning && o.content.startsWith out.content) s!"{tag} text"
    check (p.status.heldBytes ≤ 3) s!"{tag} UTF-8 delay"
    if p.status.zone == .content then check (p.status.heldAtoms ≤ 10) s!"{tag} frame"
    if p.status.zone == .value then check (p.status.heldAtoms ≤ 13) s!"{tag} value"
    for c in out.calls do
      let some final := o.calls[c.index]? | throw <| IO.userError tag
      check (final.info == c.info && final.arguments.startsWith c.arguments &&
        deltas[c.index]? == some c.arguments && (!c.closed || final == c)) s!"{tag} stability"
      check (c.object?.isSome == c.complete && (ended.candidate? c.index).isSome == ended.candidate c.index)
        s!"{tag} materialization"
    let (after, es) := q.feed #[1, 0, 128825, 33310]
    check (es.isEmpty && after.status == q.status && (after.finish).2.isEmpty) s!"{tag} stopped"

/-- Use the tokenizer's single-byte IDs to put a boundary everywhere,
including inside a key, an escaped value and a surrogate pair. -/
def objectLookup (v : Vocab) : IO Unit := do
  let mut lut := Array.replicate 256 0
  for id in [3:259] do
    let lo := v.offset id
    check (lo + 1 == v.offset (id+1)) "single-byte vocabulary"
    lut := lut.set! (v.atByte lo).toNat id
  check (lut.all (· != 0)) "all bytes have IDs"
  let key := "\x00a\n\"\\𝄞"
  let val := "   \t\n<\"&\\\x07🌏"
  let arg := fun (k f raw : String) =>
    "<｜DSML｜ parameter name=\"" ++ k ++ "\" string=\"" ++ f ++ "\">" ++
    raw ++ "</｜DSML｜ parameter>\n"
  let text := "\n\n<｜DSML｜ calls>\n<｜DSML｜ invoke name=\"test\">\n" ++
    arg key "true" val ++
    arg "nested" "false" r#"{"x":[true,null,"\uD834\uDD1E",{"n":-0.00E-01}]}"# ++
    arg "exponent" "false" "1.2300e+567" ++ arg key "false" "false" ++
    arg "" "false" "-42" ++ "</｜DSML｜ invoke>\n</｜DSML｜ calls>"
  let pieces := (text.splitOn "｜DSML｜").map fun s =>
    s.toUTF8.data.toList.map (fun b => lut[b.toNat]!)
  let ids := (List.intercalate [128825] pieces).toArray.push 1
  let tools ← IO.ofExcept (Tools.parse r#"["test"]"#)
  let y := stream (Parser.new v tools .chat) (DeepSeekData.chunks ids 1) .eof
  let some c := y.output.calls[0]? | throw <| IO.userError "lookup: no call"
  check (c.complete && !c.clean && c.issues == #[.duplicate key] && (y.candidate? 0).isNone)
    "duplicate with an encoded key"
  let some j := c.object? | throw <| IO.userError "lookup: no object"
  let .obj fields := j | throw <| IO.userError "lookup: not an object"
  check (fields.map Prod.fst == #[key,"nested","exponent",""]) "field order"
  check ((j.lookup key).bind (·.getStr?.toOption) == some val) "first value, exact text"
  check ((j.getObjValD "nested").compress == r#"{"x":[true,null,"𝄞",{"n":-0.00E-01}]}"#)
    "nested object with escaped surrogate pair"
  check ((j.getObjValD "exponent").compress == "1.2300e+567" &&
    (j.getObjValD "").compress == "-42" && (j.lookup "absent").isNone) "numeric lexemes"

def edges (v : Vocab) : IO Unit := do
  objectLookup v
  let (p, piece) := (Parser.new v [] .chat).feed #[23166, 21716]
  check (piece == #[.text .content "Hi"] && p.status.heldBytes == 3) "split scalar"
  check ((p.finish .length).1.status.fault == some .incompleteUtf8) "partial scalar"
  let (q, piece) := p.feed #[240, 271, 30]
  check (piece == #[.text .content "🌏"] && q.status.heldAtoms == 3) "framing held"
  check ((q.finish .stop).2 == #[.text .content "\n\n<"]) "plain suffix"
  let (s, _) := q.feed #[128825, 10699]
  check ((s.finish).1.status.fault == some .incompleteMarker) "partial marked opener"
  let (s, _) := s.feed #[32]
  check ((s.finish).1.status.fault == some .incompleteTool) "block missing invokes"
  let (s, es) := (Parser.new v).feed #[33310, 128822, 30594, 1, 0, 129280]
  check (s.status.normalEnd && es == #[.text .reasoning "hello", .text .content "你好"]) "routing"
  for (ids, f) in [(#[129280], Fault.invalidToken 129280), (#[0], .invalidToken 0),
       (#[240], .invalidUtf8), (#[21716,128825], .invalidUtf8), (#[21716,1], .incompleteUtf8),
       (#[1], .incompleteReasoning), (#[128822,128821], .unexpectedThinkingMarker),
       (#[128822,30,128825,10699,32,67], .invalidTag)] do
    let y := parse v [] ids
    check (y.status.fault == some f && y.status.terminal) s!"diagnostic {repr f}"
    check (y == (Spec.run v [] .thinking ids.toList (some .eof)).result []) "invalid word semantics"
  let bad : Vocab := ⟨.empty⟩
  check (!bad.wellFormed && (parse bad [] #[67]).status.fault == some (.invalidToken 67))
    "bounds check"
  check ((Tools.parse r#"["a::x",{"name":"x","namespace":"a"}]"#).isOk == false) "duplicate"
  check ((Tools.parse r#"[{"name":"a::x","namespace":"b"}]"#).isOk == false) "namespace"
  check ((Tools.parse r#"["a::x::y"]"#).isOk == false) "ambiguous qualification"

def run (longCuts : Bool) : IO Unit := do
  let v ← Vocab.load
  edges v
  let mut cuts := 0
  let mut turns := 0
  for (path, short) in [("turns", true), ("coding", false)] do
    let allCuts := short || longCuts
    let corpus ← DeepSeekData.load s!"tests/deepseek/{path}.json"
    check (!corpus.cases.isEmpty) "fixture coverage"
    for row in corpus.cases do
      checkTurn v corpus.tools row turns allCuts short
      turns := turns + 1
      if allCuts then cuts := cuts + row.ids.size + 1
  IO.println s!"DeepSeek V4.1 OK • {turns} template turns • {cuts} cutoffs • streaming, batch and grammar checks"

end DeepSeekTests
