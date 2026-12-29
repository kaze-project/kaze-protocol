<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/kaze-protocol-logo-dark.svg">
    <img src="docs/assets/kaze-protocol-logo-light.svg" width="288" alt="Kaze Protocol">
  </picture>
</h1>

**Kaze Protocol is a formally verified specification and reference implementation for LLM tool calling.**

It defines how to turn token IDs into reasoning, visible text and function calls.
Lean 4 proves that each streaming parser agrees with its model's specification, even if a response ends halfway through an argument.

[Documentation](https://kaze-project.org/docs/protocol) · [Quickstart](#quickstart) · [Parsers](#parsers) · [Proofs](#what-lean-proves) · [SGLang comparison](tests/sgl/README.md)

## Quickstart

What should a client receive when a model completes one tool call and hits its token limit during the next?

Install [Elan](https://github.com/leanprover/elan) and run these commands from the repository root.
The [pinned toolchain](lean-toolchain) builds and tests all four parsers without model weights.

```sh
lake build
lake test
.lake/build/bin/glm53 < examples/glm53/cutoff.jsonl
```

The [sample](examples/glm53/cutoff.jsonl) calls `read` twice. The final response reports `status.fault="incompleteTool"`.

| Call | Result at the token limit |
| --- | --- |
| 0 | Complete with `{"path": "src/lib.py", "lines": [1, 20]}` |
| 1 | Incomplete with a path preview of `tests/test` |

Replay [the full stream](examples/glm53/stream.jsonl) to see the second path reach `tests/test_main.py`.

Start a new parser for each turn with its tool declarations. Feed only newly generated token IDs, preserving special tokens.
Append `arguments` by call `index`, including any final events from `finish`.
Before executing a tool, check completion, validate the full schema and enforce permissions in your application.

## Constrained decoding with XGrammar

After `<tool_call>read`, should GLM-5.3 be allowed to generate a colon?
With only `read(path: string)` registered and one call required, the next ID must be
`154847` (`<arg_key>`). Four ordinary tokens can spell the same tag, but only the
dedicated ID opens a key. Inside the path, a colon is data.

Kaze exports a grammar for XGrammar and computes a [reference next-token mask](docs/GLM53.md#constrained-generation).
The [CPU example](examples/glm53/generate.py) gives the colon the highest score.
XGrammar masks it before sampling. Kaze parses the sampled IDs as `read {"path": "src"}`.

```sh
lake build glm53
uv run --no-project --python 3.12 --with xgrammar==0.2.9 python examples/glm53/generate.py
```

Generation currently covers one GLM-5.3 call with required string fields in the order listed in `required`.
Lean proves [which prefixes can still complete and which arguments the parser recovers](docs/GLM53-VERIFICATION.md#generation-guarantees).
A separate [integration test](tests/glm53/generation.py) compares the reference masks with XGrammar.

## Parsers

Each parser ships as a Lean 4 library and a JSON Lines CLI.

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

### Test a serving stack

Start with a structured call and render it with the model's chat template. Replay the tokens or text
in different chunk sizes and compare the reconstructed names, types and values with the original call.
The [SGLang comparison](tests/sgl/README.md) uses a pinned upstream revision and separates
parser disagreements from information lost during rendering.
Tokenizer data, external templates and JSON Lines transport are tested separately from the Lean proofs.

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
