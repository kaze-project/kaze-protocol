# GLM-5.3 specification and proofs

[Integration and protocol](GLM53.md) · [Library](../Glm53.lean) · [Axiom audit](../scripts/AuditGlm53.lean) · [Benchmarks](GLM53-PERFORMANCE.md)

## Reproduce

From the project root, use the pinned Lean toolchain and Python standard library.

```sh
lake build
lake test
lake exe glm53_test
uv run --no-project scripts/verify_glm53.sh
```

The script builds the library, CLI, tests and benchmark. It checks the executable specification,
audits axioms, replays proofs and runs Lean, Python, JSON Lines and vocabulary tests.
For [Jinja2 and tokenizers](../tests/requirements.txt) checks, set `MODEL_DIR` to the
original template, configuration and tokenizer directory. This reads no model weights
and leaves fixtures and the vocabulary unchanged.

```sh
uv run --no-project --with-requirements tests/requirements.txt scripts/verify_glm53.sh "$MODEL_DIR"
```

For the proofs alone, run

```sh
lake build Glm53
lake env lean scripts/AuditGlm53.lean
LEAN_NUM_THREADS=4 lake env leanchecker Glm53
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Glm53
```

`--fresh` replays the import closure in an empty environment. The audit traverses
every declaration in the imported Glm53, Kaze and Glimmer modules, including private
auxiliaries. It rejects new axioms, permits only `propext`, `Classical.choice` and
`Quot.sound` as transitive assumptions and prints dependencies for key theorems.

## How the specification defines a result

The stream rules give a result for any finite input, including invalid IDs, partial
scalars, open calls, duplicate keys and garbage after a stop. Recovering a particular
structured source message additionally requires the template to preserve enough information.

1. [Input](../Glm53/Spec/Input.lean) expands each ID to bytes or a dedicated control.
   `Spec.unicode` interprets scalars, controls, boundaries and errors.
2. [Protocol](../Glm53/Spec/Protocol.lean) defines the productions and visible deltas
   at each position. [Document](../Glm53/Spec/Document.lean) stores both text channels,
   closed invocations, the live call, all raw key/value pairs including duplicates and the end.
3. [Arguments](../Glm53/Spec/Arguments.lean) derives types, committed prefixes, previews
   and issues from full field spellings. [`Spec.meaning`](../Glm53/Spec.lean) projects
   the result directly from the document without replaying events.
4. [Source](../Glm53/Spec/Source.lean) independently describes text, whitespace, names,
   literals, invocations and cutoffs inductively. [Template](../Glm53/Spec/Template.lean)
   renders forward from structured turns.
5. The [machine](../Glm53/Machine.lean) keeps current context, a key set and JSON cursor.
   The [parser](../Glm53/Parser.lean) can process entire ordinary pieces and
   [output](../Glm53/Output.lean) can coalesce and collect. The specification is independent
   of the production machine. Shared definitions include ID mapping, public types, grammar
   positions, tool lookup and JSON type rules.

## All finite inputs

Unless qualified, names below belong to `Glm53.Parser`. The vocabulary, registry and
finite lists of token arrays are arbitrary. `flatten` ignores chunk boundaries, including
empty chunks. `none` means a live stream and `some r` adds an external end. A previous
stop absorbs subsequent input.

| Theorems | Guarantee |
| --- | --- |
| [`Glm53.parse_correct`, `foldChunks_correct`](../Glm53/Proof/Core.lean) | Batch equals `Spec.meaning`. Direct folding gives the specified events for any `Compatible` consumer that respects concatenation. |
| [`deliver_correct`, `collected_correct`](../Glm53/Proof/Streaming.lean) | Repeated `feed` and optional `finish` produce the specified state, normalized events and accumulated result. |
| [`chunk_invariant`, `stream_eq_parse`](../Glm53/Proof/Streaming.lean) | Equal flattened input and ending give identical snapshots, status and normalized events. A finished stream equals a batch. |
| [`wire_invariant`](../Glm53/Proof/Streaming.lean) | Different BPE splits agree if bytes, controls and end boundaries agree. |
| [`text_delivery`](../Glm53/Proof/Text.lean) | Concatenating text by channel recovers each complete view. |
| [`raw_delivery`](../Glm53/Proof/Raw.lean) | Events recover field boundaries, duplicates and all nonduplicate raw values, including open or undecided fields. |
| [`events_irrevocable`](../Glm53/Proof/Streaming.lean), [`output_irrevocable`](../Glm53/Proof/Stability.lean) | Under extension, prior events stay a prefix. Channels, indexed arguments and issues are append-only. Identity and registration persist. Complete calls freeze. |
| [`fragments_exact`](../Glm53/Proof/Fragments.lean), [`lifecycle`](../Glm53/Proof/Lifecycle.lean) | Concatenating `arguments` by index gives the exact snapshot. Each closed slot has one start and one close, with at most one further named start. |
| [`close_on_id`](../Glm53/Proof/Boundary.lean) | A single ID produces one correctly indexed close and increments the count exactly when the parser is live, no scalar is pending, it is between arguments or has a nonempty name, and the ID is 154844. |
| [`finish_status`, `finish_snapshot`, `retained_stop`](../Glm53/Proof/Boundary.lean) | Ending updates status without changing delivered output. A retained stop and arbitrary tail agree with stripping that stop and supplying its external reason. |
| [`snapshot_exact`, `counts_exact`, `preview_sound`](../Glm53/Proof/Calls.lean) | Slots correspond to original history. Completion is equivalent to an index below `closed`. The preview contains the current raw key and received value. |
| [`complete_sound`, `complete_decodes`](../Glm53/Proof/Calls.lean) | Each complete call has a source invocation and the exact [first-key object](../Glm53/Proof/Object.lean). The decoder returns an object. |
| [`decoded_fields`](../Glm53/Proof/Decoded.lean), [`Glm53.JSON.assemble`](../Glm53/Proof/JSON/Composition.lean) | Even with local issues, `Call.decoded?` gives ordered first occurrences and individually decoded values. Strings preserve the original text. |
| [`clean_iff`](../Glm53/Proof/Clean.lean) | `clean` means closed, registered, unique keys, allowed outer types and additional fields, and every required key present. |
| [`source_grammar`, `complete_span`](../Glm53/Proof/Source.lean), [`control_ids`](../Glm53/Proof/Markers.lean) | The consumed prefix matches the grammar. Each complete call has a contiguous source span. Required control IDs occur in order in the original tokens. |
| [`arguments_prefix`](../Glm53/Proof/Prefix.lean), [`Glm53.JsonPrefix.prefix_iff`](../Glm53/Proof/Viable.lean) | Every committed argument prefix extends to a JSON object. Strict JSON viability is equivalent to having an accepting suffix, even mid-escape. A viable prefix can still be incomplete. |
| [`lookahead_bound`](../Glm53/Proof/Bounds.lean), [`eos_terminal`, `finish_terminal`, `after_terminal`](../Glm53/Proof/Termination.lean) | At most three UTF-8 bytes remain buffered. Text and values have no pending tag spellings. All three stop IDs and external ends terminate immediately. Later feeds have no effect. |

`Event.atoms` splits text and data into scalars, preserving channel, slot, delivery mode
and every structural event. The preview clears at field end. Raw events remain in the log.
The proof connects [decoding](../Glm53/Proof/Input.lean), [whole pieces](../Glm53/Proof/Fast.lean),
[coalescing](../Glm53/Proof/Batch.lean), [state refinement](../Glm53/Proof/Refine.lean)
and [projection](../Glm53/Proof/Projection.lean) without an input, width or call-count limit.

## Template round trips

[`template_roundtrip`, `template_implicit`, `template_terminated` and `Glm53.parse_template`](../Glm53/Proof/Template.lean)
cover standard continuations, a call implicitly ending reasoning with no public text,
arbitrary suffixes after a retained stop and batch parsing. See [Payload](../Glm53/Proof/Payload.lean)
and [Rendering](../Glm53/Proof/Rendering.lean) for the forward construction.

- The input starts after the template has selected reasoning and trimmed historical visible
  text. Expanded IDs must match the rendered bytes and controls. Ordinary BPE boundaries
  may split UTF-8 scalars.
- `Template.Turn.Safe` excludes channel and call-start controls in text. Names consist of
  ordinary characters, are nonempty and contain neither separators nor `<`. Keys and values
  exclude their own closing IDs. Other tags can appear in payloads. Strict JSON fields must parse.
- [`Spec.value_exact` and `Parser.template_dictionary`](../Glm53/Proof/Values.lean)
  connect both complete and concatenated arguments to an ordered typed dictionary.
  Keys are unique, non-strings are allowed unpadded JSON values and strings cannot also
  spell an allowed non-string. When integers and strings are allowed but general numbers
  are excluded, integer zero cannot be spelled `-0`.
  [`Parser.template_decoded`](../Glm53/Proof/Decoded.lean) recovers ordered decoded entries.
  Collisions still follow the [type policy](GLM53.md#type-selection).

## GLM-4.7 single-field recovery

Adding `"allOf": [{}]` to the root of a `read` schema once converted the path `"12"`
to a number and suppressed a missing `path` diagnostic. The implementation and the
earlier specification both followed the empty conjunct and lost sibling `properties`
and `required`. An independent source definition exposes that shared mistake.

[`Glm47.Candidate`](../Glm53/Spec/Glm47.lean) fixes one tool and one key. A source is
missing, a string or an integer. It must satisfy the schema and render to the observed
payload. `allOf_empty` and `candidates_congruent` show that intersecting with an empty
schema preserves this set. Absence is distinct from the empty string.

[`parse_required_string`](../Glm53/Proof/Glm47.lean) relates this definition to
`Parser.collected`. For a single canonical call with one required string field,
every partition, with or without the empty root conjunct, produces the same invocation.
A present field decodes verbatim, even when empty. An absent field yields `missing`.

The call runs from `<tool_call>` to `</tool_call>`. The name follows the name grammar.
The encoded name, key and value must expand to their original bytes. An external check
of the [pinned GLM-4.7 tokenizer](https://huggingface.co/zai-org/GLM-4.7/tree/602d01efcdd332c5238ca4bcede555defbe83eb7)
found that its 151,329 ordinary entries match the GLM-5.3 prefix. `reindex` adds
3,491 to subsequent control IDs before parsing. [Regression cases](../Glm53Checks.lean)
use original template IDs. The `glm53` CLI still accepts GLM-5.3 IDs.

### Union ambiguity

For a required string or integer, both `"12"` and `12` render to `12`. A JSON number
such as `-0` has only one possible source in this model, the string `"-0"`, because
integer zero renders as `0`.

| Theorems | Guarantee |
| --- | --- |
| [`ambiguous_integer`, `ambiguous_iff` and `preferred_unique_iff`](../Glm53/Spec/Glm47.lean) | Exactly the canonical decimal spellings of integers have two candidates. `Preferred` chooses the integer when possible. Every present value has one preferred result. Missing has no candidate. |
| [`read_integer` and `ambiguity_correct`](../Glm53/Proof/Integer.lean) | The recognizer preserves arbitrarily long integers. Among integer lexemes, excluding outer whitespace and negative zero yields exactly the ambiguous spellings. No machine integer conversion is needed. |
| [`parse_union`](../Glm53/Proof/Glm47.lean) | Type arrays or `anyOf`, either order and the optional empty root conjunct give eight equivalent forms. On every partition a clean decoded value corresponds exactly to `Preferred`. A missing key still reports `missing`. |

These results are specific to that one required field and the two source types.
Other unions, cross-field constraints and general schema composition remain outside
this proof. `ambiguous` is a separate predicate. The CLI event format stays the same.

## Generation guarantees

The [generation program](../Glm53/Generation.lean) describes a single required
call. It emits literal tool and field names, dedicated control IDs and raw UTF-8
string values. The [proofs](../Glm53/Proof/Generation.lean) compare the executable
Lean matcher with a source relation, `Writes`, over expanded bytes and controls.

| Theorem | Guarantee |
| --- | --- |
| `canonical` | Every BPE segmentation of the canonical call with the declared key order and ordinary payload bytes satisfies `Writes`. |
| `accepts_writes` | The matcher accepts exactly the complete words with a source argument list. |
| `mask_iff` | A non-stop token is allowed exactly when some suffix can complete a valid call to a selected tool. A stop is allowed exactly when the prefix is already a complete call. |
| `preserves`, `stop_preserves` | On every chunking of a permitted completed call, the parser yields one clean call with the selected name and the exact ordered string object. |

The liveness proof assumes a single-token spelling for every byte. The
[vocabulary check](../tests/glm53/protocol.py) checks all 256. A possible
continuation gives no bound on when a sampler will choose to finish.

Lean checks the reference matcher and streaming parser. The EBNF printer,
XGrammar compiler and CPU masking kernel are covered by a separate
[integration test](../tests/glm53/generation.py). Run it without model weights.

```sh
lake build glm53
uv run --no-project --python 3.12 --with xgrammar==0.2.9 python examples/glm53/generate.py
uv run --no-project --python 3.12 --with xgrammar==0.2.9 python tests/glm53/generation.py
```

The example assigns a higher logit to `:` than to the key opener after `read`.
Masking removes the colon and the streamed result is `read {"path": "src"}`.
The integration test compares all 154,880 logit positions before each token,
including the stop. XGrammar 0.2.8 and 0.2.9 matched at all 75 steps.
With 0.2.7 the first value mask admitted invalid UTF-8 leads `C0` and `C1`
and excluded valid pieces such as `ED 95 9C` (한). The example rejects older versions.

## External checks

The theorems concern pure Lean and the stated definitions. The external renderer and
tokenizer, trust in tool declarations, OS pipes, compiler and JSON Lines transport
need separate checks. The application must still validate the full schema and permissions.

- [Vocabulary exporter](../scripts/export_glm53.py) checks ByteLevel inversion, ordinary
  entries, 36 added IDs, stop IDs in both configurations, byte coverage and file equality.
- [Vocabulary test](../tests/glm53/vocabulary.py) sends all 154,820 ordinary IDs through
  native decoding. 153,725 stand alone, 1,082 need adjacent bytes and 13 cannot occur
  in valid UTF-8. It also checks byte retokenization and streaming strings.
- [Renderer](../tests/glm53/render.py) runs Jinja, verifies the prompt prefix and decodes
  the suffix with the checkpoint tokenizer. Expected results come from structured messages.
  The 15 short and five coding turns contain 17 calls, reordered tool results, deferred
  tools, history cleanup, repeated names, tool-free turns, source code and patches.
- [Lean checks](../Glm53Checks.lean) compare every short cutoff and 1,000 mixed streams.
  [CLI tests](../tests/glm53/protocol.py) replay events, splits, single IDs, empty and
  random chunks, stops, added tokens, literal tags, invalid bytes, surrogate escapes,
  malformed requests and 800 generated or mutated inputs.
- [Generated cases](../tests/glm53/generated.py) use the local template for 200 conversations,
  400 assistant turns and 600 calls. They compare batch, mixed chunks and event-only
  consumption for typed dictionaries, long escaped values and interleaved tags.
