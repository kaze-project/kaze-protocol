# Kimi K3.1 Pro specification and proofs

[Integration](KIMI.md) · [XTML protocol](KIMI_PROTOCOL.md) · [Benchmarks](KIMI_PERFORMANCE.md)

## Run the proofs

The [pinned Lean toolchain](../lean-toolchain) builds and checks proofs without a checkpoint or Python.

```sh
lake build Glimmer Kimi kimi
lake test
lake env lean scripts/Audit.lean
LEAN_NUM_THREADS=4 lake env leanchecker Kimi
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Kimi
```

`lake test` includes Kimi tests with a synthetic byte vocabulary. [Audit.lean](../scripts/Audit.lean)
walks public and private declarations in imported Kaze, Glimmer and Kimi modules. It rejects
new axioms and transitive assumptions outside `propext`, `Classical.choice` and `Quot.sound`.
`leanchecker` replays the library with the kernel. `--fresh` replays all dependencies
from an empty environment.

Set `MODEL_DIR` to a trusted local checkpoint. The first script needs the vocabulary and Python
standard library. The second also runs the checkpoint's template code with the
[listed dependencies](../tests/kimi/requirements.txt). Neither runs inference.

```sh
export KIMI_VOCAB="$MODEL_DIR/tiktoken.model"
uv run --no-project scripts/verify_kimi.sh
uv run --no-project --with-requirements tests/kimi/requirements.txt scripts/verify_kimi.sh "$MODEL_DIR"
```

## All finite inputs

Use `import Kimi` and, for example, `#check Kimi.Parser.deliver_correct` to inspect the statements.
[`Spec.run`](../Kimi/Spec.lean) takes a vocabulary, tool names, an initial mode, flattened
IDs and an optional end. `none` represents a live prefix. `some e` appends an external end.
The input may already contain stops, unknown IDs, invalid UTF-8, malformed tags or bad values.

1. [Input](../Kimi/Spec/Input.lean) expands ranks into bytes or controls and decodes scalars.
   [Reader](../Kimi/Spec/Reader.lean) derives channels, positions and structural items.
   It shares [terminals](../Kimi/Tag.lean) and [channel transitions](../Kimi/Grammar.lean) with the runtime.
2. [Arguments](../Kimi/Spec/Arguments.lean) retains complete fields, raw blocks and open drafts.
   [Emit](../Kimi/Spec/Emit.lean) builds history and events. `Derivation.result` directly
   projects channels, ordinals, arguments and diagnostics from whole values without running
   the public parser or folding events.
3. The implementation caches complete UTF-8 pieces, incrementally decodes split scalars and
   maintains a header buffer, key set and JSON cursor. Layer-by-layer refinement justifies
   chunking, coalescing adjacent events and collecting output.

| Proof files | Guarantees |
| --- | --- |
| [Input](../Kimi/Proof/Input.lean), [Join](../Kimi/Proof/Join.lean) | `Entry.bytes_ofBytes` preserves bytes and `Spec.decode_string` recovers scalars. `Decode.feed_eq` and `Parser.consume_joins` equate cached and byte paths for compatible consumers. |
| [Reader](../Kimi/Proof/Reader.lean), [Emit](../Kimi/Proof/Emit.lean), [Snapshot](../Kimi/Proof/Snapshot.lean) | `Reader.refines` and `Spec.write_word` implement character and whole-value semantics. `Spec.result_from_events` connects event folding to direct projection. |
| [Core](../Kimi/Proof/Core.lean) | `parse_correct` covers batch parsing, `Parser.foldChunks_correct` any compatible sink and initial accumulator, and `Parser.feed_append` every sink. |
| [Batch](../Kimi/Proof/Batch.lean), [Streaming](../Kimi/Proof/Streaming.lean) | `Parser.deliver_correct` covers actual events, status and summary. `chunk_invariant`, `stream_eq_parse` and `retokenize` cover empty chunks and any BPE splits preserving bytes and controls. |
| [Deltas](../Kimi/Proof/Deltas.lean) | `Parser.deltas_exact`, `slot_deltas` and `arguments_prefix` give one opening per slot, the exact concatenation of indexed JSON deltas and one matching result for each closed call. |
| [Stability](../Kimi/Proof/Stability.lean), [Bounds](../Kimi/Proof/Bounds.lean) | `Parser.events_irrevocable`, `output_irrevocable` and `cutoffs_stable` preserve text and JSON prefixes across cutoffs. Names and first problems persist, closed calls freeze and seals only advance. |
| [Termination](../Kimi/Proof/Termination.lean) | `Parser.finish_no_events` and `end_output` exclude invented data. `eos_terminal` and `after_terminal` make termination absorbing. |
| [Structure](../Kimi/Proof/Structure.lean) | `Spec.structure_exact` reconstructs closed calls and at most one open call via the [call grammar](../Kimi/Spec/Structure.lean). `Parser.counts_exact` covers opens, closes and seals. `complete_sound` supplies a close witness. |
| [Block](../Kimi/Proof/Block.lean) | `Parser.blockClosed_iff` requires a tools close after the invocation close. `blockClosed_closed` guarantees an existing closed slot. |
| [Complete](../Kimi/Proof/Complete.lean), [Json](../Kimi/Proof/Json.lean), [Decode](../Kimi/Proof/Decode.lean) | `Parser.slot_exact`, `complete_iff` and `candidate_iff` cover indices, registration, unique field keys, declared types and raw objects. `complete_decodes` yields an actual object from `Glimmer.Json.parse`. `Spec.Field.string_exact` recovers strings. |

`Event.atoms` splits text and data into scalars while preserving channels, indices, escaping,
structure and diagnostics. Packet counts may differ. The proofs compare normalized events
and exact `Output` and `Status`, including empty arguments, repeated calls and end reasons.
A custom `feedWith` consumer is `Compatible` when processing adjacent runs separately agrees
with processing their concatenation. Retokenization uses this condition. Rechunking fixed IDs
requires no such assumption.

## Independent template checks

[`Assistant.render`](../Kimi/Spec/Template.lean) encodes normalized messages, escaped
attributes, channels, one-based call ordinals, fields or raw blocks and message endings.
`Assistant.expected` derives the observations directly. Neither runs the scanner.

- [`Mode.ofPrompt_iff`](../Kimi/Proof/Prompt.lean) recognizes OPEN, at most eight
  ordinary ranks spelling `think` or `response`, then SEP after arbitrary history.
  [`Parser.undecided`](../Kimi/Proof/Ambiguity.lean) characterizes the empty output
  and pending length of an ambiguous plain prefix in `auto`.
- [`Spec.no_text_decoder`](../Kimi/Proof/Ambiguity.lean) constructs one field `a` whose
  value contains a literal closing tag and opening header for `b`, and two fields
  `a` and `b` with real controls. Both blocks are valid. After erasing control identity
  the bytes coincide, so no text-only decoder recovers both JSON objects.
- [Attributes](../Kimi/Proof/Attribute.lean), [rendering](../Kimi/Proof/Render.lean),
  [channels](../Kimi/Proof/Channels.lean) and [publication](../Kimi/Proof/Publish.lean)
  connect tool blocks and call histories to messages.
- [`Parser.template_roundtrip`, `template_before_end` and `parse_template`](../Kimi/Proof/Template.lean)
  cover known and unknown prefill, tagged channels and optionally named assistant headers.
  Names must be nonempty and expanded input must match rendering. Registries, call counts,
  Unicode, raw values, invalid arguments, partitions and tails after EOM are arbitrary.
- [`Parser.template_prefix`](../Kimi/Proof/Prefix.lean) requires only the received prefix
  to be encodable. `name_ready` publishes a slot at header SEP. `calls_ready` gives the
  final call and verdict at invocation close, before the block ends.
- [`Parser.text_now`, `field_now` and `raw_now`](../Kimi/Proof/Latency.lean) show same-feed
  delivery of nonempty consecutive ordinary text in the matching channel or open value,
  even across scalar boundaries. [Bounds](../Kimi/Proof/Bounds.lean) give `heldBytes ≤ 3`
  and `unresolved = 0` in known modes. Headers, undecided text, JSON depth and key sets
  have no fixed memory bound.

## External validation

The proofs take `Vocab` as a parameter. File provenance, I/O, Python normalization,
the compiler, runtime, transport and tool execution are external. The service chooses
the prompt mode and checks schema and authorization.

| Check | Coverage |
| --- | --- |
| [KimiChecks](../KimiChecks.lean) | Synthetic bytes, five rendering styles, UTF-8 and stops. With the real vocabulary, both corpora, multiple widths and all short-case cutoffs. |
| [generate.py](../tests/kimi/generate.py) | Subtract a verified generation-prompt prefix from each rendered message and compute expectations from source messages. `--check` compares [short](../tests/kimi/turns.json) and [coding](../tests/kimi/coding.json) fixtures byte for byte. |
| [official.py](../tests/kimi/official.py) | The checkpoint's `TikTokenTokenizer` checks 34 normalization and raw cases, plus 256 randomized turns by default with nested values, escaping and repeated calls. |
| [protocol.py](../tests/kimi/protocol.py) | Compare 1,105,983 bytes over 163,584 ranks. Exercise the CLI, all short splits and stops, long control boundaries, random cutoffs, byte retokenization and 2,000 seeded mutations. |
| [stress.py](../tests/kimi/stress.py) | Repeated names, late duplicate keys, deep arrays, long numbers and alternating completed and abandoned turns in one process. |
| [latency.py](../tests/kimi/latency.py) | Predict per-token events from source messages, BPE bytes and tag boundaries. Check text, raw and JSON deltas and close times. |

The fixtures use constructed conversations, real source and patches. The vocabulary SHA-256
is `b6c497a7469b33ced9c38afb1ad6e47f03f5e5dc05f15930799210ec050c5103`.
For larger samples, run

```sh
uv run python tests/kimi/protocol.py --fuzz 12000
uv run python tests/kimi/stress.py --count 2048 --depth 32768
uv run --no-project --with-requirements tests/kimi/requirements.txt python tests/kimi/official.py --model "$MODEL_DIR" --count 1024 --seed 3218
```
