# Glimmer specification and proofs

[Integration](GLIMMER.md) · [Protocol](PROTOCOL.md) · [Benchmarks](PERFORMANCE.md)

## Run the proofs

```sh
lake build
lake test
lake env lean scripts/Audit.lean
LEAN_NUM_THREADS=4 lake env leanchecker Glimmer
```

The build includes [Glimmer](../Glimmer.lean), its specification and proofs, and the native CLI.
[Audit.lean](../scripts/Audit.lean) inspects every declaration in the imported Kaze, Glimmer
and Kimi modules, including private auxiliaries. It rejects new axioms and allows only
`propext`, `Classical.choice` and `Quot.sound` as transitive dependencies.
Use `LEAN_NUM_THREADS=4 lake env leanchecker --fresh Glimmer` to replay the full dependency
graph in an empty environment. Tests and benchmarks supply no proof assumptions.

To inspect statements and dependencies in Lean, use

```lean
import Glimmer
#print Glimmer.Spec.Published
#print Glimmer.Spec.RoundTrip
#print Glimmer.Output.Stable
#check Glimmer.parse_correct
#check Glimmer.Parser.deliver_correct
#check Glimmer.Parser.chunk_invariant
#check Glimmer.Parser.events_irrevocable
#check Glimmer.Parser.output_irrevocable
#check Glimmer.Parser.snapshot_exact
#check Glimmer.Parser.preview_sound
#check Glimmer.Parser.arguments_prefix
#check Glimmer.Parser.complete_sound
#check Glimmer.Parser.complete_decodes
#check Glimmer.Parser.clean_iff
#check Glimmer.Json.parse_quote
#check Glimmer.Parser.clean_sound
#check Glimmer.Parser.template_roundtrip
#check Glimmer.Parser.template_eom
#print axioms Glimmer.parse_template
```

## Two specifications

1. [`Spec.run`](../Glimmer/Spec.lean) evaluates a complete list of IDs. It expands tokens
   to bytes and controls, decodes scalars, derives typed protocol items and produces
   events. Residual states determine `status`. Use `none` for a live prefix or `some r`
   to append an end signal. An earlier EOS, EOT or fault can already have stopped the stream.
2. [`Message.render`, `Message.renderPrefix` and `Published`](../Glimmer/Spec/Template.lean)
   start with structured messages. They define the bytes, controls, four text views,
   ordered calls, names, arguments, invocation and block closures, end reason and fault
   directly from those messages. This checks assumptions shared by the parser and the lower-level rules.

The list semantics keeps the full field history, computes the longest candidate suffix from
scratch and stores keys in order. The runtime retains only unresolved syntax, deduplicates
with a hash set and uses incremental JSON state to release values early. Batch mode folds
events into a result. Streaming may coalesce adjacent fragments. Both share the atomic
protocol rules, name and type policies and observations.

The [snapshot specification](../Glimmer/Spec/Snapshot.lean) interprets closed fields
and the current field or boundary directly, independently of the writer and events.
This connects each visible call to the original protocol items.

### Reading the statements

Names below are in `Glimmer`. `Parser.flatten` concatenates arrays. `Parser.deliver`
models repeated `feed` and an optional `finish`, collecting every event.
`collected` then applies `Output.consume`. A service can consume deltas immediately.

`Event.atoms` splits only text and raw runs into Unicode scalars. It preserves structural
events, indices, field boundaries and diagnostics. Result equality includes the exact
JSON spelling, previews and all status fields.

A stability theorem starts with a live prefix and allows any extension, rechunking
and optional end. Finishing two different prefixes creates separate sessions.
Each end can independently resolve a trailing route such as `to=...`.

## Theorem index

| Guarantee | Lean declarations |
| --- | --- |
| Batch parsing agrees with whole-input semantics for any tools and IDs. | [`parse_correct`](../Glimmer/Proof/Core.lean) |
| The online fold agrees for any pure consumer, including empty chunks. | [`Parser.foldChunks_correct`, `Parser.feed_append`](../Glimmer/Proof/Core.lean) |
| The event stream, status and collected output agree with the specification. | [`Parser.deliver_correct`, `Parser.collected_correct`](../Glimmer/Proof/Streaming.lean) |
| Partitioning preserves observations. A finished stream equals a batch parse. | [`Parser.chunk_invariant`, `Parser.stream_eq_parse`](../Glimmer/Proof/Streaming.lean) |
| Every emitted event, including raw previews and field switches, stays in order. | [`Parser.events_irrevocable`](../Glimmer/Proof/Streaming.lean) |
| Channels, arguments and issues are append-only. Identities are fixed, closed calls freeze and seals persist. | [`Parser.output_irrevocable`, `Output.Stable.frozen`, `Output.Stable.sealed`](../Glimmer/Proof/Stability.lean) |
| Further input or repeated finishes after termination change nothing. | [`Parser.finish_terminal`, `Parser.eos_terminal`, `Parser.stopped_deliver`, `Parser.after_terminal`](../Glimmer/Proof/Termination.lean) |
| Each text view is the ordered concatenation of its routed bodies. | [`Parser.projected`, `Spec.body_exact`](../Glimmer/Proof/Routing.lean) |
| Names come from openings, arguments from indexed deltas. Completion is equivalent to an index below `closed`. | [`Parser.calls_correct` and `CallsMatch`](../Glimmer/Proof/Calls.lean) |
| Counts match opening and closing tags. At most one call is open. | [`Spec.grammatical`](../Glimmer/Proof/Shape.lean), [`Parser.counts_exact`](../Glimmer/Proof/Count.lean) |
| Direct field interpretation recovers the full slot, including partial arguments, pending types and diagnostics. | [`Spec.snapshot_at`](../Glimmer/Proof/Snapshot.lean), [`Parser.snapshot_exact` and `Spec.Accounted`](../Glimmer/Proof/Preview.lean) |
| The preview belongs to the first open occurrence of the key. Committed JSON always extends to an object, even on failure. | [`Parser.preview_sound`, `Parser.arguments_prefix`](../Glimmer/Proof/Preview.lean) |
| Every completed call has an invocation witness and its whole-field object. | [`Parser.complete_sound` and `Spec.Witness`](../Glimmer/Proof/Complete.lean) |
| The actual JSON decoder returns an object for every completed call. | [`Parser.complete_decodes`](../Glimmer/Proof/Clean.lean), [`Json.parse_object`](../Glimmer/Proof/Decode.lean) |
| `clean` requires exactly a present, sealed, registered and aligned invocation with unique keys, all required keys and no recovery, extra-key or type diagnostics. | [`Parser.clean_iff`, `Spec.Qualified` and `Spec.Checked`](../Glimmer/Proof/Clean.lean) |
| The last block close determines the sealed count. A clean call stays clean. | [`Parser.blocks_exact`, `Parser.clean_sound`, `Output.Stable.clean`](../Glimmer/Proof/Blocks.lean) |
| At most three UTF-8 bytes and 16 delimiter scalars inside a value remain pending. | [`Parser.lookahead_bound`](../Glimmer/Proof/Bounds.lean) |
| Template messages round-trip. Results are available at EOM before a turn ends. | [`Parser.template_roundtrip`, `Parser.template_eom`, `Parser.template_terminated`, `parse_template`](../Glimmer/Proof/Template.lean) |

### How the proofs connect

- [Byte expansion and UTF-8](../Glimmer/Proof/Input.lean) relate slice iteration to
  list expansion. `Spec.decode_string` recovers any encoded Lean string.
- [`cut_join`, `cut_longest` and `cut_append`](../Glimmer/Proof/Delimiter.lean) prove
  lossless splitting, longest retention and independence from already delivered text.
  The [reader](../Glimmer/Proof/Reader.lean) uses them to discard history.
- A [rejected JSON prefix](../Glimmer/Proof/JsonPrefix.lean) stays invalid after any
  extension or trimming. `JsonText.Cursor.classify_trim` justifies classification without
  rescanning. [`wholeOrCopy_eq`](../Glimmer/Schema.lean) justifies avoiding a copy.
  [`forced_run` and `forced_text`](../Glimmer/Proof/Forced.lean) handle early string
  commitment, including numeric prefixes that can still take an exponent or fraction.
- [`Spec.writer_refines`](../Glimmer/Proof/Emit.lean) covers early delivery and hash sets.
  [`Field.committed_step`, `Field.committed_end` and `invocation_exact`](../Glimmer/Proof/Arguments.lean)
  connect any field splitting to [whole-field semantics](../Glimmer/Spec/Arguments.lean).
- [Quoting](../Glimmer/Proof/Quoted.lean) handles Unicode and control characters.
  [`Spec.object_valid`](../Glimmer/Proof/Object.lean) embeds JSON values without changing
  the number spelling. [`Json.parse_iff`](../Glimmer/Proof/Decode.lean) equates decoder
  and recognizer acceptance. `Json.parse_quote`, `JsonText.quote_injective` and
  `string_roundtrip` cover reversible quoting, distinct keys and string fidelity.
  The [stack invariant](../Glimmer/Proof/Nesting.lean) preserves the outer object.
- [Attribute decoding](../Glimmer/Proof/Attributes.lean), [values](../Glimmer/Proof/Value.lean),
  [tags](../Glimmer/Proof/Tags.lean), [tool blocks](../Glimmer/Proof/ToolTurn.lean) and
  [message sequences](../Glimmer/Proof/Frames.lean) compose into the template theorem.

## Scope

The arbitrary-input theorems quantify over vocabularies, tool lists and all finite
sequences and partitions of natural-number IDs. Malformed input follows the
[specified error policy](PROTOCOL.md).

Template round trips require legal tool names distinct from reserved routes and raw
values free of both literal closing delimiters. A turn with a separate end signal has
at least one message. `Parser.template_eom` also covers the empty prefix, reasoning only
and progress only. Repeated and escaped keys are allowed. Any BPE segmentation works
if expansion matches the rendered bytes and controls. A retained stop allows arbitrary
trailing input. Multiple invocations in a block fall under the general stream theorems.

Expected values use the explicit type and duplicate-key policies after template
sanitization. Rendering can erase the original type. JSON validity uses
[`JsonText`](../Glimmer/JsonText.lean), including surrogate pairing. The theorems concern
pure Lean functions. Vocabulary provenance, external parsers, the transport, request and
tool decoding, compiler, OS, resource limits, business validation and authorization
remain outside their scope.

## Regression and provenance checks

`uv run --no-project scripts/verify.sh` runs the normal module replay, audits, examples and tests.

- [Lean](../Test.lean) compares whole-input semantics, batch parsing, single-token delivery
  and multiple widths at all short-case cutoffs.
- [Protocol tests](../tests/protocol.py) exercise the native CLI with six short turns, four
  coding turns, three boundary cases, byte splits, all short splits and cutoffs, four
  external stops, overlapping markers, 15 union commitment cases, Unicode escapes and
  2,000 seeded mixed inputs. They check event replay, collection disabled and original
  calls using Python JSON.
- [Latency tests](../tests/latency.py) align each character or structural event to
  the token containing the source byte. See [results](PERFORMANCE.md).

The vocabulary has 200,001 three-byte little-endian absolute offsets followed by raw
bytes. Adjacent offsets delimit 200,000 nonempty entries. Loading checks bounds,
monotonicity and a maximum entry length of 113. The 2,012,649-byte file has SHA-256
`288f97b069888f0904a45b3dbfdc7d32314896e9d8f20fd434589773256d6307`.
[Input.lean](../Glimmer/Input.lean) maps control IDs separately.

Set `MODEL_DIR` to a local tokenizer and chat template directory.

```sh
uv run python scripts/export_vocab.py --check "$MODEL_DIR/tokenizer.json"
uv run --no-project --with-requirements tests/requirements.txt scripts/verify.sh "$MODEL_DIR"
```

The first command compares the entire vocabulary. Omitting `--check` regenerates it.
[Template cases](../tests/template_cases.py) render the prompt and full conversation,
check the token prefix, subtract it and decode with controls preserved. Long cases use
real Lean source and patches. The fixtures come from constructed messages and the
original tokenizer. Routine regression uses the saved fixtures.
