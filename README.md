# Kaze Protocol

[中文使用说明](README.zh-CN.md)

Lean 4 streaming parsers for reasoning, visible text and tool calls.
Each parser has its own protocol specification, proofs and JSON Lines CLI.
Run `lake build` and `lake test` from the repository root to build and test all four without model weights.

| Model | CLI | Protocol and proofs | Verification |
|---|---|---|---|
| [Muse Glimmer 1.5](#muse-glimmer-15) | `glimmer` | [ATEM](docs/VERIFICATION.md) | `scripts/verify.sh` |
| [Kimi K3.1 Pro](docs/KIMI.md) | `kimi` | [XTML](docs/KIMI_VERIFICATION.md) | `scripts/verify_kimi.sh` |
| [DeepSeek V4.1 Flash](docs/DEEPSEEK.md) | `deepseek` | [DSML](docs/DEEPSEEK-VERIFICATION.md) | `scripts/verify_deepseek.sh` |
| [GLM-5.3](docs/GLM53.md) | `glm53` | [GLM](docs/GLM53-VERIFICATION.md) | `scripts/verify_glm53.sh` |

The CLIs are in `.lake/build/bin/`. Kimi uses a synthetic vocabulary in `lake test`.
For the Kimi CLI and its verification script, set `KIMI_VOCAB` to the official `tiktoken.model` file.
Run `scripts/package.sh` to package all four CLIs and the source code.

[Kaze.Stream](Kaze/Stream.lean) defines the shared stream operations. [Kaze.Proof.Stream](Kaze/Proof/Stream.lean) proves that pushing outputs directly into a consumer agrees with collecting and folding the output list.

[SGLang tool call checks](tests/sgl/README.md) compare the Python and Rust parsers with the original calls and Lean results across streaming boundaries.

## Muse Glimmer 1.5

A Lean 4 streaming parser for Muse Glimmer 1.5. Feed it the tools available for
a turn and the assistant's newly generated token IDs. It emits reasoning,
visible text and incremental tool calls.

[Protocol](docs/PROTOCOL.md) · [Proofs](docs/VERIFICATION.md) · [Benchmarks](docs/PERFORMANCE.md)

### Run

Install [Elan](https://github.com/leanprover/elan) and run from the repository
root. The pinned toolchain and bundled vocabulary are sufficient for the Lean
build and tests. No model weights are required.

```sh
lake build
lake test
.lake/build/bin/glimmer < examples/stream.jsonl
.lake/build/bin/glimmer < examples/cutoff.jsonl
```

Use [Glimmer.Parser](Glimmer/Parser.lean) from [Lean](examples/Use.lean) or
send JSON Lines to the CLI from [another language](examples/consume.py).
Append argument deltas by call index. A complete call has a closed invocation
and decodable JSON object. Validate the tool, arguments and permissions before
execution.

### Verify

```sh
uv run scripts/verify.sh
```

This builds the parser, audits proof dependencies, replays the proofs with
Lean's kernel checker and runs the examples and protocol tests. To also
regenerate and compare the vocabulary and template fixtures in memory, point
`MODEL_DIR` at the original Glimmer tokenizer and chat template directory.

```sh
uv run --with-requirements tests/requirements.txt scripts/verify.sh "$MODEL_DIR"
```

The proofs relate the implementation to the [specification](Glimmer/Spec.lean)
for arbitrary finite input, including chunk invariance and irrevocable output.
The [round-trip theorem](Glimmer/Proof/Template.lean) has additional assumptions
about unambiguous template messages. Protocol policy, tokenizer provenance and
the JSON Lines transport require separate checks.

See the vocabulary [notice](data/NOTICE) and [license](data/LICENSE).
