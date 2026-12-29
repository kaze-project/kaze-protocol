# SGLang tool call checks

Given a structured assistant turn, can a parser recover the same ordered tool calls, names and typed arguments after template rendering? Does that result change with streaming boundaries?

## Reproduce

From the project root, use a local SGLang checkout, a Python interpreter with its dependencies installed, Lean, Rust, CMake and uv. The script builds the checkout's committed HEAD in a temporary directory. Set `SGLANG_REV` to test another fetched revision without switching branches. It uses the same revision for Python and Rust. Use trusted local tokenizer directories. The renderers load Python code supplied by the Kimi and DeepSeek checkpoints. No model weights or inference server are needed.

```sh
tests/sgl/run.sh "$SGLANG" "$SGLANG_PYTHON" "$GLIMMER" "$KIMI" "$GLM" "$DEEPSEEK"
```

| Input | Tested revision | Required files |
|---|---|---|
| SGLang | [`sgl-project/sglang@0d0a62bfc`](https://github.com/sgl-project/sglang/commit/0d0a62bfc62c204a5c79a17b943e3526b98c6905) | Source checkout and Python dependencies including `sgl-deepseek-recipe==0.2.3` |
| Muse Glimmer 1.5 | `meta-models/Muse-Glimmer-1.5-30B-NVFP4` | tokenizer.json and chat_template.jinja |
| Kimi K3.1 Pro | `moonshotai/Kimi-K3.1-Pro@c51ef07` | tiktoken.model, tokenizer configuration, tokenization_kimi.py and encoding_k3.py |
| GLM-5.3 | `zai-org/GLM-5.3@ba32f8c` | tokenizer.json and chat_template.jinja |
| DeepSeek V4.1 Flash | `deepseek-ai/DeepSeek-V4.1-Flash@314113f` | tokenizer.json, chat_template.jinja and encoding/encoding.py |

The run writes `revision`, `generated.jsonl`, `report.jsonl` and `summary` to `runs/sgl/` by default or `runs/sgl-<short-revision>/` when `SGLANG_REV` is set. A completed comparison prints “Completed all inputs” and exits 1 if any SGLang or Lean result differs from the original calls. This includes lossy templates. Inspect a specific case with

```sh
jq 'select(.model=="deepseek" and .label=="key-6")' runs/sgl/report.jsonl
jq 'select(.[0]=="deepseek" and .[1].label=="key-6") | .[1].wire' runs/sgl/generated.jsonl
```

## Scope

- Replay 64 stored turns and render [40 more cases](render.py) per model. The expected values come from the original calls. This suite uses the Lean batch API on token IDs. The focused GLM-4.7 suite below also replays Lean streams.
- Compare final reconstructed calls after one whole streaming chunk, chunks of 1 or 17 units, and seeded mixed chunks of 1–31 units. Text detectors receive Unicode characters after framing and reasoning separation where required. DeepSeek recipe receives token IDs with EOS passed to finish. Text paths also run their non-streaming API.
- Flatten namespaces to the wire names for SGLang. Compare arguments as parsed JSON with sorted object keys, retaining array order and distinguishing numbers from strings. The comparison uses Python's default JSON number decoding. It does not validate duplicate keys, exact decimal spelling, timing, partial-call states, reasoning, or HTTP handling.
- `split` counts disagreements among streaming schedules. `batch_diff` compares non-streaming output with one whole streaming chunk. DeepSeek recipe has no independent batch mode. A match requires agreement with the original calls in every tested mode.

## Observations at 0d0a62bfc

Replaying the same 224 inputs as at `a4965bb0c` gave the same match counts across 2,170 SGLang parses. Only the Python streaming results for Kimi `parallel` and `literal-0` changed. Both now produce valid JSON but still truncate an argument. This corpus deliberately includes boundary cases. Its match counts do not predict production error rates.

| Model | Python detector | Python recipe | Rust | Lean |
|---|---:|---:|---:|---:|
| Glimmer | 34/50 | — | — | 47/50 |
| Kimi | 50/54 | — | 50/54 | 54/54 |
| GLM-5.3 | 56/60 | — | 53/60 | 59/60 |
| DeepSeek | 58/60 | 56/60 | 56/60 | 60/60 |

The Rust adapter uses SGLang's Kimi detector, Dynamo-backed GLM path and DeepSeek recipe. No Glimmer implementation was identified in this Rust processor. All streaming schedules agreed within each path. Python batch and streaming differed on GLM `types-6` and `string-8`.

| Case | Observed difference |
|---|---|
| Glimmer `string-2`, `key-0` | Python turned the string `"1984"` into an integer despite a string schema, and returned the key `x&amp;y` for `x&y`. |
| Kimi `literal-0` | The argument contains ordinary BPE text spelling `<\|close\|>argument<\|sep\|>`. Both text parsers ended the value early. Python now returns `"a"` for the entire pattern. The dedicated closing token IDs remain distinguishable at the token level. |
| GLM `string-8` | Python batch stripped the literal quotes around `quoted`. Streaming preserved them. |
| GLM `typed-5` to `typed-7` | Rust preserved the scalar integer 9007199254740993123456789 but converted it to a floating-point number inside an array or object. |
| DeepSeek `key-6` | Both recipe paths emitted invalid JSON for the key `file path`. The Python text detector preserved the key. |

Some differences start at rendering. Glimmer inserts a space in literal `<|` sequences in `literal-0` and `literal-1`. Glimmer `literal-3` and GLM `literal-2` contain unescaped field delimiters. These four cases also failed the Lean round trip. DeepSeek fixed turns 4 and 12 contain an unescaped quote inside an attribute name. Treat these separately when assessing parser correctness.

## GLM-4.7 recovery and ambiguity

The three-argument form needs only the SGLang checkout and environment above, plus the official [GLM-4.7 tokenizer and template](https://huggingface.co/zai-org/GLM-4.7/tree/602d01efcdd332c5238ca4bcede555defbe83eb7). It writes a separate report per SGLang revision. To inspect a failure, use the original wire, IDs, schema and per-mode calls in that row.

```sh
SGLANG_REV=0d0a62bfc uv run --no-project --with cmake --with ninja tests/sgl/run.sh "$SGLANG" "$SGLANG_PYTHON" "$GLM47"
jq 'select(.label=="separator" or .label=="parallel")' runs/sgl-glm47-0d0a62bfc/report.jsonl
```

[The replay](glm47.py) renders one required `path` under eight equivalent schemas. It varies `type` vs `anyOf`, branch order and the presence of root `allOf: [{}]`. Each schema receives the same 97 inputs, including both source types for some identical payloads. Counts are schema/input combinations. Kaze consumes [remapped IDs](../../Glm53/Proof/Glm47.lean) in batch, whole, single-token and mixed streams. SGLang receives the rendered text in the five modes above.

Under the [string and integer specification](../../Glm53/Spec/Glm47.lean), a candidate must satisfy the schema and render back to the same payload. A canonical decimal integer has two candidates. The replay accepts either choice for SGLang and checks Kaze's integer preference independently.

| Group at `0d0a62bfc` | SGLang Python | SGLang Rust | Kaze |
|---|---|---|---|
| Unique string | 584/656 | 656/656 | 656/656 |
| Two candidates | 112 integers | 112 strings | 112 integers |
| Missing required field | 8 empty objects | 8 empty objects | 8 `missing` diagnostics |

All eight forms agreed within each parser. The 72 Python differences come from nine of the 82 distinct strings with a unique source. For example, `-0` becomes `0`, and ` 12 ` becomes `12`. Rendering the resulting integer cannot reproduce the input. The integer model here excludes floats, including mathematically integral floats.

Seven more probes cover a string-only field with and without the empty intersection, a URL containing colons, two mutations and two sequences of adjacent calls. For the calls the Rust driver tests both a separate stop event and a stop on the last text. Adding a colon between `</arg_key>` and `<arg_value>` made Python return an empty object in batch and a complete argument in streaming. Rust returned an empty object in both. Kaze stopped with `expectedValue`. Changing the name to `read:` made Python drop the call, Rust emit it and Kaze flag `unknownTool`.

A completed run exits 1 for mismatches, disagreements across modes or a change under equivalent schemas. Invalid calls have no recovery score. Their mode consistency is still checked. The colon mutations and parallel calls are empirical probes outside the single-field recovery theorem.
