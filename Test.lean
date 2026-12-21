import TestData
import Glimmer.Spec
import KimiChecks
import DeepSeekChecks
import Glm53Checks

open Glimmer

namespace Tests

def check (b : Bool) (what : String) : IO Unit := do
  unless b do throw <| IO.userError s!"Check failed for {what}"

def stream (v : Vocab) (ts : Tools) (parts : Array (Array TokenId)) (r : End) : Result := Id.run do
  let mut p := Parser.new v ts
  let mut o : Output := {}
  for xs in parts do
    let (q, es) := p.feed xs
    p := q
    o := o.consume es
  let (q, es) := p.finish r
  return ⟨o.consume es, q.status⟩

def golden (v : Vocab) (ts : Tools) (i : Nat) (row : TestData.Case) : IO Unit := do
  let r := parse v ts row.ids
  let whereAt := s!"turn {i}"
  let o := r.output
  check (r.status.fault == none && r.status.reason == some .eot) whereAt
  check ((row.expected.getObjValD "content").getStr?.toOption == some o.content &&
    (row.expected.getObjValD "reasoning").getStr?.toOption == some o.reasoning) s!"{whereAt} channels"
  let calls ← IO.ofExcept <| (row.expected.getObjValD "calls").getArr?
  check (calls.size == o.calls.size && calls.size == r.status.closed) s!"{whereAt} call count"
  for c in o.calls, j in [:o.calls.size] do
    let msg := s!"{whereAt}, call {j}"
    let some want := calls[j]? | throw <| IO.userError msg
    check (o.clean j && c.index == j && c.complete && c.preview.isNone) msg
    check ((want.getObjValD "name").getStr?.toOption == some c.info.name) s!"{msg} name"
    let args ← IO.ofExcept <| Json.parse c.arguments
    check (args.compress == (want.getObjValD "arguments").compress) s!"{msg} arguments"
  -- Evaluate the list semantics separately, including full field histories.
  let d := Spec.run v ts row.ids.toList (some .eof)
  check (d.result == r) s!"{whereAt} vs specification"
  for w in [1, 2, 7, 16, 256] do
    check (stream v ts (TestData.chunks row.ids w) .eof == r) s!"{whereAt} width {w}"
  let mut p := Parser.new v ts
  let mut acc : Output := {}
  for k in [:row.ids.size+1] do
    if let some id := row.ids[k-1]? then
      if k > 0 then
        let (q, es) := p.feed #[id]
        p := q
        acc := acc.consume es
    let (t, es) := p.finish .length
    let part : Result := ⟨acc.consume es, t.status⟩
    let batch := parse v ts (row.ids.extract 0 k) .length
    check (part == batch) s!"{whereAt} cut {k}"
    check (o.reasoning.startsWith acc.reasoning && o.content.startsWith acc.content)
      s!"{whereAt} stable text at {k}"
    for c in acc.calls do
      let some final := o.calls[c.index]? | throw <| IO.userError whereAt
      check (final.info == c.info && final.arguments.startsWith c.arguments &&
        (!c.complete || c == final)) s!"{whereAt} stable call at {k}"
  let (late, es) := p.feed #[200007, 200023, 19873]
  check (es.isEmpty && late.status == p.status && acc == o) s!"{whereAt} after EOT"

def boundaries (v : Vocab) : IO Unit := do
  let (p, es) := (Parser.new v).feed #[328, 76976, 200023, 19873, 96]
  check (es == #[.text .user "Hello"] && p.status.heldChars == 1) "inline candidate"
  check ((p.finish .stop).2 == #[.text .user "t"]) "pending text eventually released"
  let (p, es) := p.feed #[91, 41, 95, 81, 88, 82, 200023, 183, 253, 234]
  check (es.isEmpty && p.status.heldBytes == 3) "partial Unicode scalar"
  check ((p.finish .length).1.status.fault == some .incompleteUtf8) "incomplete UTF-8"
  let (p, es) := p.feed #[234, 200001, 202048]
  check (es == #[.text .reasoning "🌌"] && p.status.reason == some .eos) "inline routing / EOS"
  let prefixIds := #[328, 76976, 200023]
  for (ids, fault) in [(#[202048], Fault.invalidToken 202048), (#[234], .invalidUtf8),
      (#[183, 200023], .invalidUtf8), (#[200022], .incompleteHeader)] do
    let x := prefixIds ++ ids
    let r := parse v [] x
    check (r.status.fault == some fault && r.output.content.isEmpty) s!"fault {repr fault}"
    check (r == (Spec.run v [] x.toList (some .eof)).result) "error vs specification"
  let fake := prefixIds ++ #[40, 104, 89, 81, 95, 95, 77, 83, 81, 104, 42]
  check ((parse v [] fake).output.content == "<|message|>") "literal control spelling"
  check ((parse v [] #[]).status.terminal) "empty sequence"
  let bad : Vocab := ⟨.empty⟩
  check (!bad.wellFormed && (parse bad [] #[0]).status.fault == some (.invalidToken 0))
    "total reads"

end Tests

def main : IO Unit := do
  let v ← Vocab.load
  let corpus ← TestData.load
  Tests.check (corpus.cases.size == 6) "fixture count"
  let mut n := 0
  for c in corpus.cases, i in [:corpus.cases.size] do
    Tests.golden v corpus.tools i c
    n := n + c.ids.size + 1
  Tests.boundaries v
  IO.println s!"OK • {corpus.cases.size} template turns • {n} cutoffs • specification & boundary checks"
  KimiChecks.synthetic
  DeepSeekTests.run false
  Glm53.Tests.run
