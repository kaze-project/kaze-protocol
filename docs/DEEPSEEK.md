# DeepSeek V4.1 Flash streaming parser

[DSML protocol and proofs](DEEPSEEK-VERIFICATION.md) · [Benchmarks](DEEPSEEK-PERFORMANCE.md)

Pass the tools available for this turn and the assistant's newly generated IDs.
Kaze separates private reasoning, visible text and calls in generation order.
Streaming returns deltas. Batch returns the summary under the same stop rules.

## Run

Use the [pinned toolchain](../lean-toolchain) from the repository root. Native builds
and tests need no weights, Python or Rust. The Python client uses the standard library.

```sh
lake build DeepSeek deepseek
lake exe deepseek_test
.lake/build/bin/deepseek < examples/deepseek/batch.jsonl
.lake/build/bin/deepseek < examples/deepseek/stream.jsonl
.lake/build/bin/deepseek < examples/deepseek/cutoff.jsonl
lake env lean --run examples/deepseek/Use.lean
uv run python examples/deepseek/consume.py --cut
```

For just the executable run `lake build deepseek`. Copy it with
[`data/deepseek-v41.bpe`](../data/deepseek-v41.bpe) or use `./bin/deepseek` in the native
package. Lookup checks `--vocab FILE` and `DEEPSEEK_VOCAB`, then the relative data file
under the working directory, executable directory and its first and third ancestors.
The process loads the table once.

### Minimal batch request

```sh
printf '%s\n' '{"tokens":[30594,128822,23166,1]}' | .lake/build/bin/deepseek
```

The first token supplies private reasoning. Only `output.content="Hi"` goes to the user.
`output.calls` is empty and `status.reason="eos"`.

## Serving a turn

1. Choose the starting mode for each generation. Reuse vocabulary and tools across requests.
   Keep the same parser for all calls in a turn. Create a fresh one after adding tool
   results to the next prompt.
2. Feed only new IDs in order. Empty chunks are legal. Leave the prompt, history, tool
   results and previously sent IDs out. Preserve ID 1 and the thinking and DSML controls.
3. Consume events as they arrive. Append `reasoning` and `content` separately. Store names
   and arguments by `index`. Disable collection if forwarding only deltas.
4. Stop when `status.terminal` becomes true. Pass the actual reason for a stripped EOS,
   length limit or cancellation. **Consume events from `finish`**, which can release
   a pending `<` as ordinary text.
5. Apply the checks below before any tool execution.

### Starting mode

| Prompt suffix | Lean | JSON Lines | Generated continuation |
| --- | --- | --- | --- |
| `<think>`, ID 128821 | `.thinking` | `"thinking"` (default) | Private reasoning, ID 128822, visible text and optional calls |
| `</think>`, ID 128822 | `.chat` | `"chat"` | Visible text and optional calls |
| `action`, `query`, `authority`, `domain`, `title` or `read_url` task marker | `.chat` | `"chat"` | Task result without a reasoning channel |

Only the final ID of `prompt_tokens` is inspected. `Mode.fromPrompt?` and
`Parser.fromPrompt?` return `none` for unrecognized suffixes. The CLI reports an error.
If provided together, `mode`, `thinking_mode` and the prompt suffix must agree.
For a task prompt, supplying the final ID alone is sufficient.

Ordinary text can start either channel. Defaulting to thinking keeps it private until
`</think>` when no context is supplied.

### Call readiness

Each `output.calls[i]` has a zero-based index. Repeated names occupy separate slots.

| Flag | Meaning |
| --- | --- |
| `closed` | The invocation close has arrived. Name, arguments and diagnostics are fixed. |
| `complete` | Closed with independently decodable selected values that form a JSON object. Local issues may remain. |
| `clean` | Complete with a valid, exactly registered name and no local issues. |
| `blockClosed` | The enclosing `</｜DSML｜ calls>` has confirmed this index. |
| `candidate` | `clean && blockClosed && status.normalEnd`. Ready for application checks. |

Candidate selection is per call. One bad argument need not disqualify sibling calls.
For atomic dispatch, require a nonempty block and all calls to qualify. Enforce the full
schema, permissions, idempotency and call dependencies before executing. A parseable JSON
prefix alone cannot establish completion.

The [cutoff fixture](../examples/deepseek/cutoff.jsonl) ends during the second value with
`reason="length"`, `closed=1`, `current=1` and `fault="incompleteTool"`.

| Call | Arguments received | closed | complete | candidate |
| --- | --- | --- | --- | --- |
| 0 · `repo::read` | `{"path": "src/main.lean", "lines": [1, 40]}` | true | true | false |
| 1 · `search` | `{"query": "def parse` | false | false | false |

The first object is available for validation. The second has `preview.raw="def parse"`.
The block remains open and the turn did not end normally. In the [full stream](../examples/deepseek/stream.jsonl)
the block close and EOS make both calls candidates.

## Lean API

Import `DeepSeek.Parser` in a service and `DeepSeek` to inspect proofs.
See the [runnable example](../examples/deepseek/Use.lean).

```lean
import DeepSeek.Parser
open DeepSeek

def collectTurn (v : Vocab) (tools : Tools) (mode : Mode)
    (chunks : Array (Array TokenId)) (why : End) : Result := Id.run do
  let mut p := Parser.new v tools mode
  let mut out : Output := {}
  for ids in chunks do
    let (next, events) := p.feed ids
    out := out.consume events
    p := next
  let (done, events) := p.finish why
  return ⟨out.consume events, done.status⟩
```

- `Vocab.load` checks the table layout. `Tools.parse json` returns `Except String Tools`.
  Hand-built registries should contain unique fully qualified names.
- `observe v tools ids mode none` inspects a live prefix that may already contain EOS or
  an error. `parse v tools ids mode why` observes with `some why`, defaulting to `.eof`.
- `feed` and `finish` return a new parser and `Array Event`. Thread the new state forward.
  Inspect `result.output.calls[i]?`, `c.info`, `result.output.blockClosed i` and `result.candidate i`.
- `c.object?` decodes a complete object on demand. `result.candidate? i` returns
  `some (info, obj)` only for a qualifying slot. Read fields with `obj.lookup "path"`.
  `.num` preserves numeric spelling. Missing or disqualified calls yield `none`.
- `feedWith sink acc ids` and `finishWith sink acc why` avoid intermediate arrays.
  `feedRuns sink acc ids` can combine adjacent text or data within a token.
  Both feed APIs agree for a `Compatible` sink. A packet-counting sink must choose explicitly.
- Use a separate state per concurrent stream. Delta consumers can release old parsers,
  token arrays and summaries. Keeping historical snapshots retains their buffers.

## JSON Lines

A long-lived process maintains one streaming session, skips blank lines and flushes
one UTF-8 JSON response per request. Send these four lines to one process.

```jsonl
{"op":"start","mode":"chat","tools":[],"collect":true}
{"op":"feed","tokens":[23166,21716]}
{"op":"feed","tokens":[240,1]}
{"op":"finish","end":"eof"}
```

The first chunk emits `Hi` and holds three bytes. The next completes `🌏` and reaches EOS.
The last request returns the summary. In the [Python client](../examples/deepseek/consume.py),
replace `chunks` with an iterator over generated ID arrays.

| Operation | Fields | Response |
| --- | --- | --- |
| `parse` or omitted | `tokens`, optional tools, mode and `end` | Independent `output` and `status`. Preserves the live session. |
| `start` | Optional tools, mode and `collect` | Replace the session. Empty `events` and initial `status`. Collection defaults to true. |
| `feed` | Array of nonnegative `tokens` | New `events` and `status` |
| `snapshot` | None | Current `output` and `status` when `collect=true` |
| `finish` | Optional `end` | Last `events` and `status`, plus `output` when collecting |

Use OpenAI function wrappers, direct definitions or names such as `["repo::read","search"]`.
A namespace may be a string, an object with `name`, a function field or part of a qualified
name. Reject conflicting namespaces, empty components, multiple `::` separators and duplicate
registrations. Lookup uses the full name.

The available ends are `eos` (stripped EOS), `stop` (explicit normal stop), `length`,
`cancelled` and `eof` (data exhausted, default). Batch also accepts `"live"`.
The first end wins. Use `snapshot` to inspect a resumable stream. Closing stdin produces
no extra response.

### Consume deltas

| Event | Action |
| --- | --- |
| `text` | Append `text` to the specified `reasoning` or `content` channel. |
| `call` | Open the slot and store `qualifiedName`, `namespace`, `name`, `registered` and `validName`. The initial `arguments` is `{`. |
| `parameter` | Start a field with `key`, nullable boolean `string` and `encoding`. |
| `data` | Preview `raw` separately. Its JSON contribution is already in `arguments`. |
| `endParameter` | Read `valueType` and `mismatch`, then clear the preview. |
| `duplicate` | Record the duplicate and keep the first value. |
| `close` | Read `complete` and the list of `missing` required keys. |
| `blockClosed` | The outer close confirms `count` invocations. |

Append `arguments` exactly once on **every indexed event** and collect any `issues` in order.
All punctuation is included. With `collect=false`, deltas, the final count and end status
suffice to reconstruct calls and eligibility. Grouping can vary without changing characters
or structural order.

### Status and diagnostics

- `zone` is `thinking`, `content`, `beforeInvoke`, `inInvoke`, `inValue`, `afterInvoke`
  or `afterBlock`. A new slot requires a complete opening tag.
- `closed` counts closed calls. `current` is the sole open index or null.
  `blockClosed` records outer closure. Text-only answers require no block.
- `heldBytes` counts incomplete UTF-8. `heldAtoms` counts a pending separator or tag progress.
  The bounds are 10 atoms in content and 13 in a value. Tag names can grow longer.
  The dedicated DSML marker counts as one atom.
- `normalEnd` requires `terminal`, no fault and `eos` or `stop`. A `length`, `cancelled`
  or `eof` stop is abnormal even at a complete boundary.
- Invalid requests return `error` without changing the session. Model output problems appear
  in `status.fault` or per-call `issues`. Earlier deltas survive terminal faults.

## Verify

Run `uv run --no-project scripts/verify_deepseek.sh` for offline checks and `lake test` for
the combined suites. See [verification](DEEPSEEK-VERIFICATION.md) for tokenizer comparisons,
kernel replay and assumptions. On Linux [`scripts/package.sh`](../scripts/package.sh)
builds source and native archives.
