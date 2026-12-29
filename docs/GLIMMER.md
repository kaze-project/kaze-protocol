# Muse Glimmer 1.5 streaming parser

[ATEM protocol](PROTOCOL.md) · [Proofs](VERIFICATION.md) · [Benchmarks](PERFORMANCE.md)

Give the parser the tools for one turn and the assistant's newly generated token IDs.
It separates private reasoning, visible messages and ATEM invocations. Append each argument
fragment to the call with the matching index. The parser never revises committed text.

## Run

From the repository root, use the [pinned Lean toolchain](../lean-toolchain).
The build has no external Lean packages. The [byte vocabulary](../data/glimmer.bpe)
is included. No model weights, Python or Rust are needed for the native tests.

```sh
lake build
lake test
lake env lean --run examples/Use.lean

.lake/build/bin/glimmer < examples/batch.jsonl
.lake/build/bin/glimmer < examples/stream.jsonl
.lake/build/bin/glimmer < examples/cutoff.jsonl
```

To build just the CLI, run `lake build glimmer`. In an extracted native package,
run `./bin/glimmer` from the package root. The Linux x86-64 build uses glibc.
For a standalone installation, copy the executable and `data/` together.
Vocabulary lookup checks `--vocab FILE`, then `GLIMMER_VOCAB`, then `data/glimmer.bpe`
under the working directory, executable directory, its parent and the project root.

### Minimal request

```sh
printf '%s\n' '{"tokens":[328,76976,200023,19873,200008]}' | .lake/build/bin/glimmer
```

These tokens encode ` to=user<|message|>Hello<|eot|>`. Both `output.content`
and `output.answer` are `Hello`, `output.calls` is empty and `status.reason` is `eot`.

The generation prompt already ends in `<|start|>assistant`. The parser also accepts
a complete first assistant header. Preserve control IDs. Start a fresh parser for each
turn and leave history, tool results and the next prompt out of the stream.

## JSON Lines

The [CLI](../Main.lean) flushes one UTF-8 response per request. Send these lines to one process.

```jsonl
{"op":"start","tools":[],"collect":true}
{"op":"feed","tokens":[328,76976,200023,19873]}
{"op":"feed","tokens":[200008]}
{"op":"finish","end":"eof"}
```

The first `feed` emits `{"type":"text","channel":"user","text":"Hello"}`.
The last line returns the summary. Empty chunks, arbitrary splits and early stops are supported.

| Operation | Fields | Effect |
| --- | --- | --- |
| `parse` or omitted | `tokens`, optional `tools` and `end` | Return `output` and `status` without changing the live session. |
| `start` | Optional `tools` and `collect` | Replace the process's one session. Set `collect:false` for deltas only. |
| `feed` | `tokens` | Append new IDs and return `events` and `status`. |
| `finish` | Optional `end` | Consume any final `events`. Read `status` and, if collecting, `output`. |

Choose `eof` (default), `length`, `cancelled`, `stop`, `eot` or `eos` for `end`.
Use the last two when the engine removes the corresponding stop token.
The first terminal condition wins. Later `feed` or `finish` requests have no further effect.
Use an empty chunk for a pause and call `finish` only when generation ends.

`tools` defaults to an empty array. Entries may be direct definitions such as
`{"name":"shell","parameters":{}}`, OpenAI function wrappers or template namespaces.
A malformed request returns `{"error":"..."}` and preserves the session.
The last occurrence of a repeated request key wins. Generation errors appear in
`status.fault` or in the individual call's `issues`.

### Consume events

- Show `commentary`, `user` and `plain` text. Keep `reasoning` private.
  `content` combines all visible text in order. `commentary` and `answer` expose separate views.
- On `call`, allocate a slot at its zero-based `index`. Append `arguments` from every
  indexed event. Two calls can have the same name.
- `parameter` gives the key. `data.raw` carries an unescaped preview. Never append
  the preview to the JSON. When `commitString` resolves a type, its JSON delta
  includes any earlier material shown only as a preview.
- `close` ends one invocation. `blockClosed.count` seals all calls with smaller
  indices. The order of individual characters and structural events is independent of chunking.

The [Python client](../examples/consume.py) uses only the standard library.
Replace the `chunks` argument of `turn` with an iterator of fresh token arrays.

```sh
uv run python examples/consume.py
uv run python examples/consume.py --cut
```

### Check completion

| Signal | What it establishes |
| --- | --- |
| `status.current = i` | Call `i` is open. Its preview and JSON prefix are provisional. |
| `calls[i].complete` or `i < status.closed` | The invocation closed with a decodable JSON object. Its name, arguments and diagnostics are fixed. |
| `calls[i].blockClosed` or `i < output.sealedCount` | The outer ATEM block has closed. |
| `calls[i].clean` | Both closures hold, the tool is registered, the recipient matches and there are no parser diagnostics. |
| `status.terminal` | No more events will arrive. Inspect `reason`, `fault` and each call. |

The [cutoff example](../examples/cutoff.jsonl) ends just after `probe` starts.
The first call, `shell`, has closed its block with
`{"command": "python -m pytest -q", "timeout": 60}`. The second still has an empty
argument prefix. The status has `closed=1`, `current=1`, `reason="length"` and
`fault="incompleteTool"`. In the [full example](../examples/stream.jsonl), `probe` ends with `{}`.

The application must check the full schema, permissions and stop policy before execution.
Check the entire turn's status if a later error invalidates earlier calls.
Compatibility mappings can change the tool name. Inspect `emitted` and `recipient` for the original values.
See [`complete_decodes` and `clean_iff`](../Glimmer/Proof/Clean.lean) for the exact guarantees.

## Lean API

Load the immutable vocabulary once and share it across requests.
The [parser](../Glimmer/Parser.lean) exposes a batch function and an incremental API.

```lean
import Glimmer.Parser
open Glimmer

def main : IO Unit := do
  let v ← Vocab.load
  let ts ← IO.ofExcept (Tools.parse "[]")
  let (p, a) := (Parser.new v ts).feed #[328, 76976, 200023, 19873]
  let (q, b) := p.finish .stop
  let o := (Output.consume {} a).consume b
  IO.println o.content
  IO.println (repr q.status)
  let one := parse v ts #[328, 76976, 200023, 19873] .stop
  unless one == Result.mk o q.status do throw (IO.userError "mismatch")
```

Thread the returned state through `feed` and `finish`. `Output.consume` collects an
optional summary. Use `Json.parse c.arguments` on complete calls. For a custom
accumulator, `feedWith` and `finishWith` take `A → Event → A` and avoid allocating
an event array. Release old snapshots to let Lean update uniquely owned buffers in place.
See the [complete example](../examples/Use.lean).

## Verify and package

The [verification script](../scripts/verify.sh) builds the project, audits axioms,
replays proofs and runs examples and protocol tests.

```sh
uv run --no-project scripts/verify.sh
```

To compare the vocabulary and fixtures with the original tokenizer and template,
set `MODEL_DIR` to their directory and run

```sh
uv run --no-project --with-requirements tests/requirements.txt scripts/verify.sh "$MODEL_DIR"
```

See the vocabulary [notice](../data/NOTICE) and [license](../data/LICENSE).
On Linux with GNU tar, run [`scripts/package.sh`](../scripts/package.sh) to create
source and native archives, then `(cd dist && sha256sum -c SHA256SUMS)`.
The native archive includes Lean's licenses under `licenses/lean/`.
