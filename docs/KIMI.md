# Kimi K3.1 Pro streaming parser

[XTML protocol](KIMI_PROTOCOL.md) · [Proofs](KIMI_VERIFICATION.md) · [Benchmarks](KIMI_PERFORMANCE.md)

Start a fresh parser for each generation. Feed only new token IDs, including all controls.
Send `response` text to the user and keep `reasoning` private. Open a slot when the tool
name arrives and append `arguments` by `index`.

## Run

Use the [pinned Lean toolchain](../lean-toolchain). The build and `lake test` need no model
files. Set `MODEL_DIR` to the checkpoint directory. The native CLI only needs its vocabulary.

```sh
lake build Kimi kimi
export KIMI_VOCAB="$MODEL_DIR/tiktoken.model"
.lake/build/bin/kimi < examples/kimi-batch.jsonl
.lake/build/bin/kimi < examples/kimi-stream.jsonl
.lake/build/bin/kimi < examples/kimi-cutoff.jsonl
```

Run `lake build kimi` for the executable alone. The native package includes `bin/kimi`.
Supply the vocabulary separately. Lookup checks `--vocab FILE`, `KIMI_VOCAB`, then
`data/tiktoken.model` and `tiktoken.model` relative to the working directory, executable
directory, its first and third ancestors, and the default model directory.
One process can reuse the loaded table across turns.

### Two calls with the same name

```sh
uv run python examples/kimi.py
uv run python examples/kimi.py --cut
lake env lean --run examples/KimiUse.lean
```

The [full continuation](../examples/kimi-batch.jsonl) has 107 IDs. The [cutoff](../examples/kimi-cutoff.jsonl)
ends after 78 with `reason="length"`, `closed=1`, `current=1` and `fault="incompleteCall"`.

| Index | Name | Committed `arguments` | closed | complete | candidate | blockClosed |
| ---: | --- | --- | --- | --- | --- | --- |
| 0 | `read_file` | `{"path":"A.lean"}` | true | true | true | false |
| 1 | `read_file` | `{"path":"B.` | false | false | false | false |

In the full stream the invocations close at IDs 53 and 100 and the enclosing block at 103.
The second argument object becomes `{"path":"B.lean","start":2}`. On cutoff the parser
preserves the first call and leaves the second prefix without adding quotes or braces.

## Starting channel

Generation prompts often open the first channel. Choose one selector. The default is thinking.

| JSON request | Lean mode | When to use it |
| --- | --- | --- |
| `"thinking":true` or `"mode":"thinking"` | `.thinking` | Initial text is reasoning. |
| `"thinking":false` or `"mode":"response"` | `.response` | Initial text is immediately visible. |
| `"prompt_tokens":[…]` | `Mode.ofPrompt? v ids` | Detect the prompt suffix. The last ten IDs suffice. An unknown suffix rejects the request. |
| `"mode":"tagged"` | `.tagged` | Expect explicit tags or an assistant header. Treat an untagged start as visible. |
| `"mode":"auto"` | `.auto` | Buffer ordinary text until a tag resolves its channel. On cutoff leave unresolved text unpublished. |

Use a known mode or the prompt suffix for low latency. The same initial text can belong to
either channel. Keep history, previous calls, tool results and the prompt out of `tokens`.

## Lean API

The [full example](../examples/KimiUse.lean) compares the [streaming and batch APIs](../Kimi/Parser.lean).

```lean
import Kimi.Parser
open Kimi

def runTurn (v : Vocab) (tools : Tools) (chunks : Array (Array TokenId))
    (mode : Mode) (reason : End) : IO Result := do
  let mut p := Parser.new v tools mode
  let mut out : Output := {}
  for chunk in chunks do
    let (q, es) := p.feed chunk
    for e in es do
      if let .text .response s := e then IO.print s
      -- e.index? and e.arguments give the slot and JSON delta.
    out := out.consume es
    p := q
  let (q, es) := p.finish reason
  return ⟨out.consume es, q.status⟩

def runBatch (v : Vocab) (ids : Array TokenId) : Result :=
  parse v ["read_file"] ids .thinking .eof
```

- Load once with `let v ← Vocab.load (← Vocab.defaultPath)`. Share `v` across independent parsers.
- `Tools` is a `List String`. `Tools.parse` accepts a JSON string and `Tools.fromJson` a
  `Glimmer.Json` value. Both return `Except String Tools`.
- Thread the state returned by `feed` into the next call. Read `status` at any time.
  `finish` records an external end without emitting more events.
- `Output.consume` is optional. From `out.calls[i]?` inspect `c.info.name`, `c.arguments`,
  `c.complete`, `c.candidate` and `out.blockClosed i`.
- `feedWith step acc ids` and `finishWith step acc reason` take a pure `A → Event → A`
  and return `Parser × A`. This avoids event arrays and can split runs more finely.
  `parse` collects the result directly.

## JSON Lines

[KimiMain](../KimiMain.lean) maintains one streaming session per process, ignores blank
lines and flushes one UTF-8 response per request. Malformed requests return `{"error":"…"}`
and preserve state. Send `finish` before closing stdin to retrieve final status.

```jsonl
{"thinking":false,"tokens":[22931,163588,12092,163589,163586]}
{"op":"start","tools":["read_file"],"prompt_tokens":[163587,39964,163589],"collect":true}
{"op":"feed","tokens":[163588,39964,163589,163587,12092,163589,22931]}
{"op":"finish","end":"length"}
```

The batch request returns `output.content="hello"`. The next turn emits
`{"type":"text","channel":"response","text":"hello"}` on `feed`. Ending inside the
response channel reports `incompleteChannel` and preserves the text.

| Operation | Input | Result |
| --- | --- | --- |
| `parse` or omitted | `tokens`, optional tools, channel and `end` | Independent `output` and `status` |
| `start` | Optional tools, channel and `collect` (default true) | Replace the session and return initial `status` and empty `events` |
| `feed` | Array of natural-number `tokens`, possibly empty | New `events` and current `status` |
| `finish` | Optional `end`, default `eof` | Empty `events`, final `status` and, if collecting, `output` |

`tools` defaults to `[]`. Entries may be names, `{"name":"f"}` or OpenAI function wrappers.
Empty and repeated names fail configuration. Matching compares full decoded names, including
case and Unicode spelling. XTML declares value types. Schema hints do not coerce them.

Valid external ends are `stop`, `length`, `cancelled`, `eof`, `eom` and `eos`.
Use the last two for stripped controls. The first in-band stop, fault or explicit end wins.
Subsequent feeds and finishes emit nothing and preserve status.

### Consume deltas

The [Python example](../examples/kimi.py) uses `collect:false`. Consume every event in
order even when the same response reports a fault.

| Event | Trigger | Consumer action |
| --- | --- | --- |
| `text` | A complete scalar | Append to `reasoning` or `response`. The public summary field is `content`. |
| `call` | Invocation header SEP | Store `name`, `registered`, `wireIndex` and `indexMatches` at `index`. |
| `value` | Argument header SEP | Read `form`, `valueType`, optional `key` and `duplicate`. |
| `data` | Decodable value fragment | Preview `raw` and append only `arguments` to JSON. |
| `endValue` | Value close SEP | Check `valid` and `actual`. JSON null has type `"null"`. Parse failure has a null type. |
| `close` | Invocation close SEP | Append the last delta before checking `complete` and `problem`. |
| `blockClosed` | Tool block close SEP | Seal calls with `index < count`. |

Every event from `call` through `close` carries `index` and `arguments`.
Append the latter once, including keys, escapes and punctuation. Chunking can change
the grouping of characters while preserving order and structural boundaries.

### Completion

| Signal | Meaning |
| --- | --- |
| `closed` | The invocation closed. Its name, arguments and diagnostics are fixed. |
| `complete` | Closed, type-correct, decodable as an object and free of duplicate field keys. |
| `candidate` | `complete && registered && indexMatches`, computed from `call` and `close`. |
| `problem` | First `duplicate` or `badValue`. Null on an open call means none observed yet. |
| `blockClosed` | The enclosing block closed, equivalent to `index < output.sealedCount`. |

Check the full schema, permissions and application rules. For atomic dispatch, wait for
the entire block or message. Indices restart at zero. Generate cross-turn IDs in the
application and associate results with the corresponding history entries.

`status.closed` includes invalid closed calls. `current` identifies the single open slot
or is null. `terminal` ends the session. `reason` gives the end source and `fault` the
structural or truncation issue. Parameter issues live on the call. `messageClosed`
requires an actual closing tag.

## Verify

```sh
lake test
uv run --no-project scripts/verify_kimi.sh
uv run --no-project --with-requirements tests/kimi/requirements.txt scripts/verify_kimi.sh "$MODEL_DIR"
```

The final command also regenerates fixtures and performs randomized round trips with
the local tokenizer. See [dependencies and assumptions](KIMI_VERIFICATION.md).
