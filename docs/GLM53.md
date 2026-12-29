# GLM-5.3 streaming parser

[Lean example](../examples/glm53/Use.lean) · [Python client](../examples/glm53/consume.py) · [Proofs](GLM53-VERIFICATION.md) · [Benchmarks](GLM53-PERFORMANCE.md)

Give the parser the tools available this turn and the IDs generated after the prompt.
The output separates `reasoning`, visible `content` and ordered `calls`. Each call has a
name, incremental JSON arguments, completion flag and diagnostics.

## Run

The [pinned Lean toolchain](../lean-toolchain) builds the native CLI with no external Lean
packages. It needs the [byte table](../data/glm53.bpe) and no model weights. The final
command below runs an optional Python client.

```sh
lake build glm53
.lake/build/bin/glm53 < examples/glm53/batch.jsonl
.lake/build/bin/glm53 < examples/glm53/stream.jsonl
.lake/build/bin/glm53 < examples/glm53/cutoff.jsonl
lake env lean --run examples/glm53/Use.lean
uv run python examples/glm53/consume.py --cut
```

All three fixtures call `read` twice. The full arguments are
`{"path": "src/lib.py", "lines": [1, 20]}` and `{"path": "tests/test_main.py"}`.
The cutoff leaves `closed=1`, `current=1`, `reason="length"` and `fault="incompleteTool"`.
The first call stays complete. The second has `preview.raw="tests/test"`.

Run `lake build` for all libraries and [`scripts/package.sh`](../scripts/package.sh)
for source and native archives with `dist/SHA256SUMS`. In an extracted native package,
run `./bin/glm53 < examples/glm53/stream.jsonl`. For standalone deployment, copy the
binary and vocabulary together. Lookup checks `--vocab FILE` and `GLM53_VOCAB`, then
`data/glm53.bpe` under the working directory, executable directory and its first and
third ancestors. See the [vocabulary notice](../data/GLM53-NOTICE).

## Serving a turn

1. Build the prompt with the checkpoint template. Leave history, tool results,
   `<|assistant|>` and the prefilled `<think>` in the prompt. Create one parser per
   generation. Share the read-only vocabulary and keep the registry fixed.
2. Feed only new IDs. Preserve controls. Route `text` by channel. Save each `call.name`
   by zero-based `index` and concatenate every `arguments` fragment for that index.
   Display previews separately using `parameter.key` and `data.raw`.
3. At `close` the call is complete. Check registration, diagnostics, full JSON Schema
   and permissions before dispatch. Applications can also require a successful turn.
4. Call `finish` with the actual reason when the service removes the stop ID. A retained
   stop takes effect immediately. During pauses read `status` without finishing.
   Include tool results in the next prompt and start a new parser.

### Lean API

```lean
import Glm53.Parser
open Glm53

def demo : IO Unit := do
  let v ← Vocab.load
  let ts ← IO.ofExcept <| Tools.parse r#"[{"name":"read"}]"#
  let (p, a) := (Parser.new v ts).feed #[154842, 14978, 154843, 878]
  let (q, b) := p.feed #[154844, 154829]
  let (r, c) := q.finish .stop
  let o := ((Output.consume {} a).consume b).consume c
  IO.println o.content
  for call in o.calls do
    IO.println s!"{call.index} {call.name} {call.arguments} {call.complete}"
  IO.println (repr r.status)
```

| Entry point | Contract |
| --- | --- |
| `Glm53.parse v ts ids reason` | Returns `Result` with `output` and final `status`. Default end is `.eof`. |
| `Parser.new v ts`, `p.feed ids`, `p.finish reason` | Thread the returned state forward and consume the new `Array Event`. Empty chunks are legal. |
| `p.status` | Inspect progress without ending the turn. |
| `Output.consume out events` | Optional collector. `call.decoded?` returns an object for a complete call and `none` otherwise. |
| `events.foldl (Event.appendArguments i) acc` | Accumulate only slot `i`, starting at `""`. |
| `p.feedWith sink acc ids`, `p.finishWith sink acc reason` | Fold without an intermediate array. Adjacent text on one channel or data with equal index and delivery mode should combine without changing the result. |

See [Parser](../Glm53/Parser.lean), [Types](../Glm53/Types.lean) and [Output](../Glm53/Output.lean).
`import Glm53` also loads the proofs. `Tools.parse` reads a JSON array and `Tools.fromJson`
accepts a parsed value. Use direct `name` and `parameters` objects, OpenAI function wrappers
or namespaces. Registration requires nonempty unique names. Matching preserves case, dots
and prefixes. For a manually built Lean list the first matching name wins.
The service controls loading, deferred availability and permissions.

### JSON Lines

Each UTF-8 request gets one flushed response. Blank lines are ignored. A process holds one
active streaming turn. To run a separate batch request, use

```sh
printf '%s\n' '{"tokens":[154842,14978,154843,878,154844,154829],"tools":[{"name":"read"}]}' | .lake/build/bin/glm53
```

| Request | Effect | Response |
| --- | --- | --- |
| `{"op":"parse","tools":[],"tokens":[154842,14978],"end":"stop"}` | Independent batch. `op` may be omitted. | `output`, `status` |
| `{"op":"start","tools":[],"collect":true}` | Replace the live stream. Disable collection to discard delivered data. | Empty `events`, `status` |
| `{"op":"feed","tokens":[154842,14978]}` | Append fresh IDs. | `events`, `status` |
| `{"op":"finish","end":"length"}` | Finish, defaulting to `eof`. | `events`, `status` and optional `output` |
| `grammar` with `tools` | Compile one required call. | `ebnf` |
| `mask` with `tools` and `tokens` | Check a complete generation prefix. | `allowed` token IDs |

Tools default to an empty array. IDs must be natural numbers. Invalid requests return
`{"error":"..."}` and preserve the session. Out-of-range natural IDs are stream faults.
Send `finish` before closing stdin for a final snapshot. Decode the response envelope
before reading text and JSON fragments.

### Events and snapshots

`text` carries `channel` and `text`. All other events carry `index` and an appendable,
possibly empty `arguments` string. Adjacent runs may coalesce within a feed.

| Event | Other fields | When it arrives |
| --- | --- | --- |
| `call` | `name`, `registered` | A name boundary commits the name and `{`. |
| `parameter` | `key`, `plan`, `unexpected` | Value start commits the key, separators and any known string opening quote. |
| `data` | `raw`, `delivery` | `escaped` emits quoted content, `json` emits raw JSON, `preview` emits only raw text. |
| `commitString` | None | The only remaining interpretation is a string. Emit the quote and escaped buffered prefix. |
| `endParameter` | `key`, `valueType`, `mismatch` | Commit any remaining JSON, including a formerly undecided value. |
| `duplicate` | `key` | Report a repeated key and skip its later value. |
| `close` | `missing` | A legal invocation close emits `}` and freezes the slot. |

`output.calls[i]` contains the identity, registration, arguments, flags, `issues` and a
`preview` of the current nonduplicate field as `{key,raw}`. The preview clears at field end.
Committed arguments always extend to a valid JSON object, even on error or cancellation.
A cutoff never adds missing quotes, braces or calls.

- `complete` means structural closure with decodable object arguments.
- `clean` requires completion, registration and no local issues. Issues appear in order
  as `unknownTool`, `duplicate`, `unexpected`, `typeMismatch` or `missing`. All except
  `unknownTool` carry a key. The first key wins. Required keys are checked at close.
- A later error preserves closed calls. Check `status.terminal` separately for turn completion.

## Constrained generation

Use this mode when the caller has already decided to require one tool call.
Start the matcher at the tool opener. Reasoning, free replies and parallel
calls are outside this grammar. The existing parser still accepts its usual
wider input. Neither generation operation changes the active parsing session.

Send these two JSON Lines to `.lake/build/bin/glm53`.

```jsonl
{"op":"grammar","tools":[{"name":"read","parameters":{"type":"object","properties":{"path":{"type":"string"}},"required":["path"]}}]}
{"op":"mask","tools":[{"name":"read","parameters":{"type":"object","properties":{"path":{"type":"string"}},"required":["path"]}}],"tokens":[154843,878]}
```

The first returns XGrammar EBNF. The second returns `{"allowed":[154847]}`.
The prefix is `<tool_call>read`. The next ID opens the key. The four ordinary
IDs `[27,858,3097,29]` decode to the same text as 154847 and cannot open a key.
Inside a value, ordinary bytes spelling `</arg_value>` stay in the string.

### Supported declarations

- Supply one or more tools using the [parser's registry](#lean-api). Every
  tool needs `type: "object"` parameters and a `properties` map. An empty
  map allows a call with no arguments.
- Each property has `type: "string"`. List every key once in `required`.
  Generation follows that array's order, even if the property map differs.
  Empty values and any valid UTF-8 text are allowed.
- The compiler accepts annotations `title` and `description`, boolean
  `additionalProperties`, and a root `"allOf": [{}]`. It always emits exactly
  the declared fields. Unsupported schemas return an error for the whole request.

### Applying the mask

For each request, pass the EBNF to the [example compiler](../examples/glm53/generate.py).
This compiler uses the bundled ordinary byte table. It reserves the 36 added IDs
by giving them an invalid UTF-8 spelling in XGrammar's private matching table.
Only explicit `Token(id)` rules and the configured stop IDs can match them.
The model's tokenizer and input IDs stay unchanged. Using a tokenizer that exposes
the added IDs as ordinary text to the matcher can let a payload consume a delimiter.

Fill the mask before sampling. Feed each sampled ID to both the matcher and the
parser. A stop ID is allowed only after the closing call tag. A length limit may
still interrupt generation. Check completion before executing a tool.

The `mask` operation is a reference for testing. It replays the entire prefix
and scans the vocabulary, returning an error if no branch survives. For serving,
keep a compiled XGrammar matcher per stream and share the compiler across requests.
Use XGrammar 0.2.8 or newer. See the [version checks and proof scope](GLM53-VERIFICATION.md#generation-guarantees).

## Protocol

The checkpoint's `chat_template.jinja`, tokenizer files and generation and model
configurations define the format. The prompt ends in `<|assistant|><think>`.
History cleanup and `reasoning_effort` affect the prompt. The template extracts
`reasoning_content`, trims historical visible text and writes dictionary entries in order.
The parser preserves whitespace on both generated channels.

```text
turn      = reasoning "</think>" content call*
call      = "<tool_call>" name field* "</tool_call>"
field     = "<arg_key>" key "</arg_key>" "<arg_value>" raw "</arg_value>"
```

Strings appear verbatim. Other values use `tojson(ensure_ascii=False)`. Calls have no
wire ID or enclosing tools block.

| IDs | Meaning |
| --- | --- |
| 0–154819 | ByteLevel BPE. Incremental UTF-8 can span pieces. |
| 154820, 154827, 154829 | `<\|endoftext\|>`, `<\|user\|>` and `<\|observation\|>` stop with `eos`, `user` and `observation` respectively. |
| Other IDs in 154821–154837 | Prompt, mask and media boundaries give `invalidToken`. |
| 154841, 154842 | `<think>`, `</think>` switch text channels. Repeated switches emit nothing. |
| 154843, 154844 | `<tool_call>`, `</tool_call>`. A call can implicitly end reasoning. |
| 154847–154850 | Key start, key end, value start, value end |
| 154838–154840, 154845–154846, 154851–154855 | Preserve literal spellings including code markers, `<tool_response>`, `/nothink` and media placeholders. |
| ≥154856 | `invalidToken`. Model vocabulary padding does not extend the decoding table. |

### Boundaries and ambiguity

- Only dedicated IDs create structure. Identical ordinary bytes stay literal.
  In text, only thinking markers and call start change zones. Stop IDs end any zone.
- Allow space, tab, CR and LF before names, between fields, between key end and value
  start and between calls. A nonempty name excludes these characters and `<`.
  A separator, key start or call close commits it. Until then `status` holds the prefix.
  An empty call can emit `call` and `close` together. Empty keys are legal.
- A colon belongs to a name. With only `read` registered, `read:` gives `unknownTool`.
  A colon in `</arg_key>:<arg_value>` gives `expectedValue`. A colon inside a value
  such as a URL stays in the data.
- Inside a key or value only its own closing ID ends the field. Other supported tags,
  including `</tool_call>` inside a value, remain literal. No XML entity decoding occurs.
  The first matching closing ID wins even in code or nested JSON. A producer's intended
  literal use of that ID is indistinguishable from a real close.
- After a call accept only whitespace and further calls. Any other tail causes
  `trailingText`. Preserve earlier calls and stop. An empty registry still yields
  invocations with `unknownTool`.

[`glm47.rs`](https://github.com/vllm-project/vllm/blob/4940aaca67f4cc162a1d11280f0561ca2e35aef0/rust/src/parser/src/reasoning/glm47.rs)
and [`glm47_moe.rs`](https://github.com/vllm-project/vllm/blob/4940aaca67f4cc162a1d11280f0561ca2e35aef0/rust/src/parser/src/tool/glm_xml/glm47_moe.rs)
also support implicit reasoning termination, flexible name boundaries and multiple calls.
The reference Rust tool parser scans decoded text and converts complete calls.
Kaze uses IDs, emits per-field deltas and reports malformed tails and fields explicitly.

### Type selection

| Plan | Condition | Commitment |
| --- | --- | --- |
| `string` | Only strings are allowed | Escape the entire raw value, including surrounding whitespace, quotes and backslashes. |
| `json` | Strings are excluded | Recognize one strict JSON value incrementally. Preserve numeric spelling and whitespace. Emit only extendible prefixes. Report type mismatches at close and reject invalid JSON. |
| `infer` | Missing hint or mixed string union | Preview immediately. Prefer an allowed non-string JSON value at close and trim outer whitespace. Otherwise quote the full original. Commit early once only a string remains possible. |

Both `"12"` and `12` render as `12`. A string hint preserves the string. Integer/string
and no hint choose the integer. An extension to `12s` makes a string necessary.
Without hints, literal surrounding quotes also survive. Numbers never pass through
floating point. Decimal points and exponents classify a value as `number`.

When strings and integers are allowed but general numbers are excluded, an integer
must render to the exact original text. Thus `-0`, ` 12 ` and `012` stay strings.
This rule applies only to `infer` with that restriction. See the [union proof](GLM53-VERIFICATION.md#union-ambiguity).

Check `properties` first and `additionalProperties` next. Extra keys are allowed by
default. Explicit false yields `unexpected`. The [hint reader](../Glimmer/Schema.lean)
handles type names and arrays, local JSON Pointers, `anyOf` and `oneOf` type unions,
`allOf` intersections, `nullable` and hints from `enum`, `const`, `items` and `properties`.
Reference resolution has a depth budget of 32. Unknown references and cycles may leave
no hint. The application must enforce nested constraints, enum membership, ranges,
patterns, schema composition and authorization.

### Stops and errors

`zone` is `reasoning`, `content`, `name`, `arguments`, `key`, `beforeValue`, `value` or
`afterCall`. It freezes on termination. `closed` counts completed invocations.
`current` identifies the named open call or is null. `heldBytes` counts up to three
pending UTF-8 bytes. `heldChars` counts an unfinished name or key, including a key
awaiting value start. Lean always exposes `pending`. The CLI sends the full string
only at termination to avoid repeatedly copying long keys.

After `terminal=true` no more events arrive. The first stop wins. External reasons are
`stop`, `eof`, `length`, `cancelled` or a stripped `eos`, `user` or `observation`.
A reason and fault can coexist. A length stop in ordinary content can be fault-free.

| Fault | Meaning |
| --- | --- |
| `null` | No fault so far. Inspect `terminal` and `reason`. |
| `incompleteUtf8` | A partial scalar at end takes precedence over other truncation faults. |
| `incompleteReasoning` | End inside reasoning. Preserve received text without inventing content. |
| `incompleteTool` | End within a name, field or invocation |
| `invalidToken`, `invalidUtf8` | Unmapped ID or invalid encoding, including a non-stop tag interrupting a scalar |
| `invalidName`, `expectedKeyOrClose`, `expectedValue`, `trailingText` | Structural error |
| `invalidJson` | An impossible JSON prefix or an incomplete value at close, including bad escapes and lone surrogates |

The last three rows stop at the first error with `reason=null`. The offending scalar
or tag and the remaining input are uncommitted. Local `issues` allow later calls.
