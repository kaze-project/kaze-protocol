# Glimmer ATEM wire format

[Integration](GLIMMER.md) · [Verification](VERIFICATION.md)

The checkpoint's `chat_template.jinja` defines routing and escaping through `esc`, `esc_attr`,
`render_atem`, `render_valid_recipients` and the assistant branch. Stop IDs come from
`generation_config.json` and ordinary bytes from `tokenizer.json`. The response template
alone leaves progress messages, partial calls and chunk boundaries unspecified.
The compatibility reference is [`muse.rs`](https://github.com/vllm-project/vllm/blob/4940aaca67f4cc162a1d11280f0561ca2e35aef0/rust/src/parser/src/unified/muse.rs).

## Turn boundary

With `add_generation_prompt=true`, the prompt ends in `<|start|>assistant`.
Feed the first generated ID through the first terminal condition. History stays
in the prompt. Each new turn starts at call index zero with a fresh tool registry.

| ID | Symbol | Meaning |
| --- | --- | --- |
| 0–199999 | BPE | One or more raw bytes |
| 200022 | `<\|start\|>` | Start of explicit role header |
| 200023 | `<\|message\|>` | Header/body boundary |
| 200007 | `<\|eom\|>` | End of segment, turn may continue |
| 200008 | `<\|eot\|>` | End of turn, `eot` |
| 200001 | `<\|end_of_text\|>` | Alternative stop, `eos` |
| Other | BOS, PAD, media and reserved IDs | `invalidToken` with offending ID |

Only the ID identifies a control. Ordinary BPE bytes spelling `<|eot|>` remain text.
Strict UTF-8 decoding spans tokens and chunks. It rejects overlong sequences, surrogates
and values above U+10FFFF. It never inserts replacement characters or uses a control as
a continuation byte. Matching is case-sensitive on Unicode scalars without normalization.

## Template grammar

Uppercase controls below stand for single IDs. Quoted text is ordinary UTF-8,
`LF` is a newline and `name` uses `[A-Za-z0-9_.-]+`. An external end is a call to `finish`.

```text
turn         = segment (EOM START "assistant" segment)* end
segment      = " to=" name MSG body
end          = EOT | EOS | external-end | EOM external-end
tool-body    = "<atem:function_calls>" LF invoke LF "</atem:function_calls>"
invoke       = "<atem:invoke name=\"" attr "\">" LF
               (parameter LF)* "</atem:invoke>"
parameter    = "<atem:parameter name=\"" attr "\">" raw "</atem:parameter>"
```

The template can emit `self` first. With tools, visible prose goes to `commentary`,
followed by one message per tool, separated by EOM. Final replies usually go to `user`.
A lone `self` or `commentary` may end at EOM and need an explicit `finish`.
The parser also accepts other orders, including a reply after a tool.

| Recipient | Output |
| --- | --- |
| `self` or MSG with no recipient | Private `reasoning` |
| `commentary` | `commentary` and `content` |
| `user` | `answer` and `content` |
| `developer` | Discard body |
| Other, including `tool` | Expect an ATEM block. Read the call name from each invocation. |
| Initial plain-text fallback | `plain` events, `answer` and `content` |

Adjacent text on one channel may coalesce. No whitespace is inserted. Keep the original IDs
if exact segment boundaries matter.

### Routing ambiguities

- At the start and after EOM, accept a short header or START followed by literal
  `assistant`. After trimming space, tab, CR and LF, the header must be empty or `to=NAME`.
- A missing EOM is recoverable. START begins a new explicit header. MSG consumes an immediately
  preceding `to=NAME` even without a separating space. Otherwise the pending suffix returns
  to the old channel and the next body defaults to private reasoning.
- Hold only the longest suffix that could become a route. In `auto=user` followed by MSG,
  `au` stays on the old channel. In `auto=user!` the whole string does. Names are unbounded,
  so this delay has no fixed upper bound. EOM, START or end releases an unconfirmed suffix.
- ATEM spelling in prose stays prose. A route spelling inside a value stays in that value.
- Initial unmarked text can fall back to `plain` only at end. Suppress a trimmed `t`, `to`
  or any prefix beginning `to=` as an incomplete header. Explicit and inter-segment
  headers never fall back. Unrouted text can therefore wait a full turn. Filter `plain`
  if your service only displays explicitly routed messages.

## ATEM blocks

A block contains one or more invocations, indexed as opening tags complete. After a block,
ignore ordinary bytes up to the next route boundary. Structural tags allow ASCII whitespace
between them. A named opening tag has exactly one `name` attribute after at least one
whitespace character. Spaces around `=` are optional. Single and double quotes work.
Bare names use the route alphabet. Invocation names must be nonempty. A quoted key can be empty.

`>` always closes the tag. Escape it inside attributes. Decode `&quot;`, `&#39;`, `&apos;`,
`&lt;`, `&gt;` and `&amp;` once, left to right. The template inserts spaces into user-supplied
`<|`, `<image>` and `<video>` and replaces newlines in headers. Only the resulting spelling survives.

The raw value begins immediately after `>`. Whitespace, quotes, backslashes, entities and
other ATEM tags are literal. The first complete delimiter wins.

1. `</atem:parameter>` closes the field and preserves any preceding LF.
2. `</atem:invoke>` recovers a missing last field close. Drop one immediately preceding LF
   as a separator, close the field and invocation, and mark `recovered`. The call fails
   `clean`. Discarded duplicates already have a diagnostic and produce no field events.

Neither delimiter has an unambiguous raw escape, even in source code, patches or JSON strings.
A producer can use JSON escapes inside strings or choose a different encoding.
The parser holds the longest possible prefix of either delimiter or LF plus the invocation
close, at most 16 characters. On cutoff it leaves this suffix pending and never invents a close.

### Registry and names

`Tools.parse` accepts direct tools, OpenAI `function` wrappers and `namespace` objects
with nested `tools`. Members become `namespace.member`. Empty names and duplicate
registrations fail configuration. A manually constructed Lean list uses the first match.

- `emitted` is the entity-decoded attribute. `recipient` is the route. Exact registrations win.
- For an unregistered `A.B` split at the **first** dot. Collapse to `A` only if it is
  nonempty and registered, and either `B=A` or no registered member starts with `A.`.
  This includes trailing dots and accidental argument suffixes. Never search by suffix across namespaces.
- `registered` tests the normalized name. `aligned` requires the generic route `tool` or
  a matching normalized recipient. Unknown or mismatched calls remain observable with
  `unknownTool` or `differentRecipient`. A strict application can also require
  `emitted=name` and check the original recipient. Keep the registry fixed for the turn.

### Argument types

The first value of each key wins within an invocation. Scan duplicates for structure,
report `duplicate` and skip their contents. Output follows first appearance with `, ` and
`: ` as separators and `{}` for no fields. Preserve nested key order and number spelling
without floating-point conversion.

| Hint or state | Interpretation |
| --- | --- |
| String only | Escape online. Preserve surrounding whitespace, quotes, `null` and leading zeros. |
| String and other types | Use an allowed, valid non-string JSON value if available. Otherwise quote the original string. |
| Unknown hint or string excluded | Accept complete JSON after trimming outer ASCII whitespace. On failure quote the entire original text. Report `typeMismatch` against known hints. |
| JSON recognizer has failed | Emit `commitString`, include earlier previewed characters and keep escaping online. |
| No allowed non-string JSON type remains | Commit to string early. For example, `{` excludes null in a string/null union. |
| Multiple interpretations remain | Preview raw text now. Wait for the closing tag before publishing the type and remaining JSON. |

For integer/string, `3` is still ambiguous and the next `.` forces a string.
For number/string, `3.5` remains possible. Under string/null, `1984` stays a string and
`null` becomes JSON null. Under integer/string, `1984` becomes an integer. With integer
alone, `1.10` keeps its spelling and gets a mismatch diagnostic.

[Schema hints](../Glimmer/Schema.lean) use `properties`, `additionalProperties`, `required`,
type names and arrays, `enum`, `const`, `nullable`, type unions for `anyOf` and `oneOf`,
intersections of known types for `allOf` and local `$ref` relative to the parameter root.
The resolution budget is 32. Cycles or unresolved references yield unknown hints.
The root may follow a reference or a single `allOf` branch. An empty conjunct preserves
its siblings. Explicit types take precedence over literal inference. `number` accepts
integers. An integer has no decimal point or exponent.

With `properties` and no explicit additional-property policy, unlisted keys get
`unexpected`, matching the template's closed object. Explicit allowances and additional
schemas take precedence. Report `missing` at invocation close. Unpaired surrogate
escapes invalidate JSON. Applications still need to check nested properties, enum membership,
ranges, patterns, full schema composition and duplicate keys within nested JSON.

## Stops and events

| `status.fault` | Condition |
| --- | --- |
| `null` | No structural fault. Generation may still be live or stopped between segments. |
| `invalidToken` | Unsupported ID or invalid vocabulary slice |
| `invalidUtf8` | Invalid bytes or a non-stop control interrupting a scalar |
| `invalidHeader` | A boundary proves a header invalid, including unexpected EOM or START |
| `invalidTag` | Unexpected non-whitespace while waiting for `<`, or an invalid completed tag |
| `interruptedTool` | START, MSG or EOM inside tool structure |
| `incompleteHeader` | End with a header ineligible for fallback |
| `incompleteTool` | End while waiting for tool structure or reading a value |
| `incompleteUtf8` | One to three pending bytes at end. Takes precedence over other truncation faults. |

Errors and stops set `terminal`. A structural error stops immediately and may leave
`reason` null. Later EOS cannot replace it. Truncation retains the end reason.
`zone` records the stopping position. `heldChars` counts unresolved syntax or a failed tag,
and `heldBytes` counts partial UTF-8. Neither includes previews or complete buffered values.

| Event | Fields and effect |
| --- | --- |
| `text` | `channel` and `text` |
| `call` | Fixed `name`, `emitted`, `recipient`, `registered` and `aligned` |
| `parameter` | `key`, `streamString` and `unexpected`. Start a preview. |
| `data` | `raw` and possibly a JSON fragment |
| `commitString` | Opening quote and escaped preview content still owed to JSON |
| `endParameter` | `key`, `valueType`, `mismatch` and `recovered`. Clear the preview. |
| `duplicate` | An ignored repeated key |
| `close` | The invocation closed. `missing` lists absent required keys. |
| `blockClosed` | `count` gives the total number of sealed calls. |

All events except `text` and `blockClosed` carry `index` and `arguments`.
Append only `arguments` to the JSON buffer. Keep `data.raw` separately for a full preview
history. A syntactically valid prefix can still be incomplete. A later block, invocation
or turn can fail after a call closes.

The compatibility policy follows Muse on short headers, multiple invocations, omitted EOM,
last-field recovery, first-key precedence and aliases. Token controls, stricter tag and
header handling, separate closure states, diagnostics, entity decoding, type inference
and lexical preservation can change the deltas or whitespace relative to the Rust parser.
The executable specification defines Kaze's behavior.
