# Kimi K3.1 Pro XTML

[Integration](KIMI.md) · [Specification](../Kimi/Spec.lean) · [Renderer](../Kimi/Spec/Template.lean) · [Proofs](KIMI_VERIFICATION.md)

## Turn boundary

Kaze parses one assistant continuation. The checkpoint's `encoding_k3.py` defines
`build_chat_segments`, `_render_assistant_segments` and `normalize_tool_arguments`.
The tokenizer implementation, `tiktoken.model`, tokenizer configuration and generation
configuration supply IDs and bytes. [`kimi_k3.rs`](https://github.com/vllm-project/vllm/blob/4940aaca67f4cc162a1d11280f0561ca2e35aef0/rust/src/parser/src/unified/kimi_k3.rs)
and its `kimi_k3/grammar.rs` provide a compatibility reference. Kaze defines its own
recovery policy where the template is silent.

Build the prompt from full history, including earlier reasoning, tool definitions and
reordered results. Send only new IDs to a fresh parser. For the next turn keep
`reasoning_content`, `content` and ordered `tool_calls`. The application assigns
cross-turn call IDs. Full conversations, images and media tokens are outside this grammar.

| ID | Symbol | Meaning |
| --- | --- | --- |
| 0–163583 | BPE | Raw rank in `tiktoken.model`. A piece may end within a scalar. |
| 163587 | OPEN | `<\|open\|>` begins an opening tag |
| 163588 | CLOSE | `<\|close\|>` begins a closing tag |
| 163589 | SEP | `<\|sep\|>` ends a header |
| 163586 | EOM | `<\|end_of_msg\|>`, configured generation stop |
| 163585 | EOS | `[EOS]`, accepted stop |

During an active message, all other IDs and missing vocabulary entries give `invalidToken`.
Treat the three XTML control IDs as structural even if configured with `special:false`.

Tag names, attributes and bodies are ordinary bytes. A field can literally contain
`<|close|>argument<|sep|>` in ordinary BPE. Detokenizing, skipping controls or retokenizing
a rendered string can erase this distinction. Use `apply_chat_template(..., tokenize=True)`
for template comparisons.

## Template grammar

`O(h)` denotes OPEN, ordinary UTF-8 bytes for `h` and SEP. `C(h)` starts with CLOSE.
Quotes inside headers are literal. Layout is for readability. `TEXT` may be empty.

```text
assistant   = O(message role="assistant"[ name="…"])
              think? response tools? C(message) EOM
think       = O(think) TEXT C(think)
response    = O(response) TEXT C(response)
tools       = O(tools) call+ C(tools)
call        = O(call tool="…" index="…") (field* | raw) C(call)
field       = O(argument key="…" type="…") TEXT C(argument)
raw         = O(json type="object") TEXT C(json)
```

- With the default `thinking=true` the prompt contains the message header and `O(think)`.
  The continuation begins with reasoning, then `C(think) O(response)` even for empty reasoning.
- With `thinking=false` the prompt ends at `O(response)`. A tool-only turn still has
  an empty response channel.
- `index` is a one-based decimal ordinal per turn. Tools may repeat. The header carries
  no arbitrary historical `tool_call_id`.
- Decode `&amp;` and `&quot;` once in attributes. Thus `&amp;quot;` becomes `&quot;`.
  Empty keys are legal. Empty tool names fail. Bodies preserve entities, tabs, spaces,
  newlines, NUL, combining characters and literal control spellings.

### Argument normalization

| Source | Template | Published `arguments` |
| --- | --- | --- |
| `None`, empty string or empty object | No fields | `{}` at `C(call)` |
| Dictionary | Ordered fields, raw strings and `json.dumps(..., ensure_ascii=False)` for other values | Compact outer object such as `{"k":1,"k2":true}` |
| String containing an object | Parse the top level once and decode strings | Quote keys and strings again. Preserve other JSON fragments, order and inner whitespace. |
| Other nonempty string | Verbatim `json type="object"` block, including whitespace, arrays and broken JSON | Original spelling. Only a valid object passes. |

The tokenizer's object reader can discard content following the first complete object.
Original escape spellings, top-level spacing, discarded tails and caller IDs may be lost.
The formal template starts from normalized fields or a raw block and retains duplicates.
A model can also emit a valid raw object directly.

A `string` holds unquoted text, even for `true`, `123`, `null` or literal quotes.
`number` covers integers and other JSON numbers. XTML has no separate `integer` type.
`boolean`, `null`, `array` and `object` each require one matching JSON value with optional
outer JSON whitespace. Preserve number spelling without machine conversions. Strict UTF-8
and JSON checks include paired surrogate escapes.

The first field emits `{`. Subsequent fields emit commas. A string opens and closes with
its field, and `}` arrives at call close. A raw block supplies its own braces.
Non-string fragments are visible immediately and validated on field close. Even a valid
object remains incomplete until the invocation closes.

## Ambiguity and recovery

The [grammar](../Kimi/Grammar.lean) and [tag reader](../Kimi/Tag.lean) apply these rules in one pass.

- **Unknown prefill.** Any text `s` can start both `s C(think) O(response) C(response)…`
  and `s C(response)…`. Mode `auto` buffers `s`. A following `C(think)` or `O(response)`
  assigns it to reasoning. `C(response)` assigns it to the public response. Early
  termination yields `ambiguous` and publishes neither. Keep IDs and prompt context for replay.
- **Explicit start.** Accept `O(think)`, `O(response)` or `O(tools)`, optionally after a
  complete assistant header. Mode `tagged` publishes an untagged start as visible text.
- **Omitted tags.** A prompt-opened thought may switch directly to `O(response)`.
  An explicitly opened thought requires `C(think)`. Tools may immediately follow a
  closed thought. A response body may lead directly to tools or `C(message)`.
  After a closed response or tools block, end without `C(message)` leaves `messageClosed=false`.
- **Attributes.** Require template order, case, single spaces and double quotes.
  Preserve unknown entities. A missing or malformed index becomes null or the observed
  string. It only affects `indexMatches`. Reject missing names, unknown types, extra
  attributes and reordering.
- **Local diagnostics.** Unknown tools keep their names, indices and deltas with
  `registered=false`. The first duplicate field or bad value sets `problem` and parsing
  continues. Raw and nested objects get syntax and root-type checks. Use a decoder that
  preserves key pairs for nested duplicate detection.
- **Committed output.** In thinking mode an unexpected `C(response)` never republishes
  reasoning as visible text. Invalid non-strings retain their bytes and a diagnostic.
  Malformed controls, headers and UTF-8 stop at the first fault. These choices can
  differ from the reference Rust implementation.

## Stops and faults

`status.zone` gives the live or last grammar position. `tag` is `open`, `close` or null.
`heldChars` counts ordinary scalars in the current header, `heldBytes` counts up to
three unfinished UTF-8 bytes and `unresolved` counts undecided scalars in `auto`.
Counts exclude control IDs and freeze at termination.

| Fault | Condition |
| --- | --- |
| `invalidToken` | Unsupported ID, recorded in `invalidToken` |
| `invalidUtf8` | Illegal prefix or continuation, overlong encoding, surrogate, out-of-range scalar or interrupted scalar. Preserve earlier complete characters. |
| `unexpectedControl` | SEP alone or another OPEN or CLOSE inside a header |
| `unexpectedText` | Text where only structure and space, tab, CR or LF are allowed |
| `invalidTag` | SEP completes a bad header, attribute set or nesting, including empty tools and mixed argument forms |
| `incompleteUtf8` | Pending bytes at end |
| `incompleteTag` | No header SEP yet |
| `ambiguous` | Unknown initial channel still unresolved |
| `incompleteCall` | End within a call or value. `current` identifies the slot. |
| `incompleteTools` | End between calls inside an open block. Closed calls survive. |
| `incompleteChannel` | Missing channel, open thought, absent response or tools after thought, or unclosed response |

At end, check bytes, then the partial header, then the channel. Never synthesize missing
tags. Structural and decoding errors stop immediately and may leave `reason` null.
After `C(message)` only the end reason matters. Check [each call](KIMI.md#completion)
even if `terminal=true` and `fault=null`.
