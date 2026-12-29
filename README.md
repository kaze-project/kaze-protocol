# Kaze Protocol

Kaze parses a stream of token IDs into reasoning, visible text and tool calls.
Each parser is a Lean 4 library with a JSON Lines CLI and machine-checked proofs.

## Try a truncated tool call

Install [Elan](https://github.com/leanprover/elan) and run these commands from the repository root.
The [pinned toolchain](lean-toolchain) builds and tests all four parsers without model weights.

```sh
lake build
lake test
.lake/build/bin/glm53 < examples/glm53/cutoff.jsonl
```

The [sample](examples/glm53/cutoff.jsonl) calls `read` twice. In the last response, call 0 is complete with
`{"path": "src/lib.py", "lines": [1, 20]}`. Call 1 stops at `tests/test` and reports `complete=false`.
The turn ends with `status.fault="incompleteTool"`. Replay [the full stream](examples/glm53/stream.jsonl)
to see the second path reach `tests/test_main.py`.

Start a new parser for each turn with its tool declarations. Feed only newly generated token IDs, preserving special tokens.
Append `arguments` by call `index`, including any final events from `finish`.
Before executing a tool, check completion, validate the full schema and enforce permissions in your application.

## Constrain a GLM-5.3 call

After `<tool_call>read`, should the sampler allow a colon? With only `read(path: string)`
registered, the next ID must be the dedicated `<arg_key>`. A colon inside the path is data.

Kaze can export an XGrammar rule and compute a [reference next-token mask](docs/GLM53.md#constrained-generation)
for one required call with string arguments. The [CPU example](examples/glm53/generate.py)
gives the colon the highest score, masks before sampling and streams the chosen IDs back to Kaze.

```sh
lake build glm53
uv run --no-project --python 3.12 --with xgrammar==0.2.9 python examples/glm53/generate.py
```

Lean proves [prefix viability and argument recovery](docs/GLM53-VERIFICATION.md#generation-guarantees)
for the reference matcher. A separate test compares its masks with XGrammar.

## Parsers

| Model and guide | CLI | Protocol | Resources |
| --- | --- | --- | --- |
| [Muse Glimmer 1.5](docs/GLIMMER.md) | `glimmer` | ATEM | [Proofs](docs/VERIFICATION.md) · [Checks](scripts/verify.sh) · [Benchmarks](docs/PERFORMANCE.md) |
| [Kimi K3.1 Pro](docs/KIMI.md) | `kimi` | XTML | [Proofs](docs/KIMI_VERIFICATION.md) · [Checks](scripts/verify_kimi.sh) · [Benchmarks](docs/KIMI_PERFORMANCE.md) |
| [DeepSeek V4.1 Flash](docs/DEEPSEEK.md) | `deepseek` | DSML | [Proofs](docs/DEEPSEEK-VERIFICATION.md) · [Checks](scripts/verify_deepseek.sh) · [Benchmarks](docs/DEEPSEEK-PERFORMANCE.md) |
| [GLM-5.3](docs/GLM53.md) | `glm53` | GLM tool tags | [Proofs](docs/GLM53-VERIFICATION.md) · [Checks](scripts/verify_glm53.sh) · [Benchmarks](docs/GLM53-PERFORMANCE.md) |

`lake test` uses a synthetic Kimi vocabulary. For the Kimi CLI and verification script, set `KIMI_VOCAB` to the official `tiktoken.model` file.
The [data directory](data/) contains the other three vocabularies and their notices.

## What Lean proves

For any finite token sequence, including malformed and truncated input, each parser agrees with its own specification.
For a fixed configuration and end signal, [streaming and batch parsing agree](Glimmer/Proof/Streaming.lean)
on output and status for every partition. Event boundaries can vary. [Committed text and arguments](Glimmer/Proof/Stability.lean) are append-only.

All four parsers share [stream operations](Kaze/Stream.lean). The [`push_eq` theorem](Kaze/Proof/Stream.lean)
shows that consuming events as they arrive gives the same result as collecting them and folding the list in order.

Recovering the original call also depends on the template. For [valid DeepSeek messages](DeepSeek/Proof/JsonObject.lean),
the decoded object preserves key order and whitespace in keys. For [Kimi](Kimi/Proof/Ambiguity.lean),
two different argument lists can produce identical text once control tokens are converted to ordinary bytes.

The proofs cover the Lean parsers. Separate tests check tokenizer data, chat templates and JSON Lines.
The [SGLang comparison](tests/sgl/README.md) replays the same calls against a pinned upstream revision.

### Is `12` a string or an integer?

The [GLM-4.7 specification](Glm53/Spec/Glm47.lean) considers one call with one required field.
A candidate must satisfy the schema and render back to the exact input.

| Field type | Raw text | Possible source values | Kaze result |
| --- | --- | --- | --- |
| String | `12` | `"12"` | `"12"` |
| String or integer | `12` | `"12"` and `12` | `12` by policy |
| String or integer | `-0` | `"-0"` | `"-0"` since integer zero renders as `0` |

For these schemas, [adding `"allOf": [{}]` at the root](Glm53/Proof/Glm47.lean) preserves the call and any missing-field diagnostic.
The proof remaps GLM-4.7 control IDs to GLM-5.3 IDs. The `glm53` CLI expects GLM-5.3 IDs.
