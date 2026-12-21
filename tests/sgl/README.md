# SGLang tool call checks

Given a structured assistant turn, can a parser recover the same ordered tool calls, names and typed arguments after template rendering? Does that result change with streaming boundaries?

## Reproduce

From the project root, use a local SGLang checkout, a Python interpreter with its dependencies installed, Lean, Rust and uv. The script builds from the checkout's committed HEAD in a temporary directory. It uses the same revision for Python and Rust. Use trusted local tokenizer directories. The renderers load Python code supplied by the Kimi and DeepSeek checkpoints. No model weights or inference server are needed.

```sh
tests/sgl/run.sh "$SGLANG" "$SGLANG_PYTHON" "$GLIMMER" "$KIMI" "$GLM" "$DEEPSEEK"
```

| Input | Tested revision | Required files |
|---|---|---|
| SGLang | `a4965bb0cb14fa6fd625df5e6538a440f4355937` | Source checkout and Python dependencies including `sgl-deepseek-recipe==0.2.3` |
| Muse Glimmer 1.5 | `meta-models/Muse-Glimmer-1.5-30B-NVFP4` | tokenizer.json and chat_template.jinja |
| Kimi K3.1 Pro | `moonshotai/Kimi-K3.1-Pro@c51ef07` | tiktoken.model, tokenizer configuration, tokenization_kimi.py and encoding_k3.py |
| GLM-5.3 | `zai-org/GLM-5.3@ba32f8c` | tokenizer.json and chat_template.jinja |
| DeepSeek V4.1 Flash | `deepseek-ai/DeepSeek-V4.1-Flash@314113f` | tokenizer.json, chat_template.jinja and encoding/encoding.py |

The run writes `revision`, `generated.jsonl`, `report.jsonl` and `summary` to `runs/sgl/`. A completed comparison prints “Completed all inputs” and exits 1 if any SGLang or Lean result differs from the original calls. This includes lossy templates. Inspect a specific case with

```sh
jq 'select(.model=="deepseek" and .label=="key-6")' runs/sgl/report.jsonl
jq 'select(.[0]=="deepseek" and .[1].label=="key-6") | .[1].wire' runs/sgl/generated.jsonl
```

## Scope

- Replay 64 stored turns and render [40 more cases](render.py) per model. The expected values come from the original calls. Lean runs independently against the token IDs.
- Compare final reconstructed calls after one whole streaming chunk, chunks of 1 or 17 units, and seeded mixed chunks of 1–31 units. Text detectors receive Unicode characters after framing and reasoning separation where required. DeepSeek recipe receives token IDs with EOS passed to finish. Text paths also run their non-streaming API.
- Flatten namespaces to the wire names for SGLang. Compare arguments as parsed JSON with sorted object keys, retaining array order and distinguishing numbers from strings. The comparison uses Python's default JSON number decoding. It does not validate duplicate keys, exact decimal spelling, timing, partial-call states, reasoning, or HTTP handling.
- `split` counts disagreements among streaming schedules. `batch_diff` compares non-streaming output with one whole streaming chunk. DeepSeek recipe has no independent batch mode. A match requires agreement with the original calls in every tested mode.

## Observations at a4965bb0c

The two runs produced byte-identical reports for 224 inputs and 2,170 SGLang parses. This corpus deliberately includes boundary cases. Its match counts do not predict production error rates.

| Model | Python detector | Python recipe | Rust | Lean |
|---|---:|---:|---:|---:|
| Glimmer | 34/50 | — | — | 47/50 |
| Kimi | 50/54 | — | 50/54 | 54/54 |
| GLM | 56/60 | — | 53/60 | 59/60 |
| DeepSeek | 58/60 | 56/60 | 56/60 | 60/60 |

The Rust adapter uses SGLang's Kimi detector, Dynamo-backed GLM path and DeepSeek recipe. No Glimmer implementation was identified in this Rust processor. All streaming schedules agreed within each path. Python batch and streaming differed on GLM `types-6` and `string-8`, and Kimi `parallel` and `literal-0`.

| Case | Observed difference |
|---|---|
| Glimmer `string-2`, `key-0` | Python turned the string `"1984"` into an integer despite a string schema, and returned the key `x&amp;y` for `x&y`. |
| Kimi `literal-0` | The argument contains ordinary BPE text spelling `<\|close\|>argument<\|sep\|>`. Both text parsers ended the value early. Python streaming produced incomplete JSON. The dedicated closing token IDs remain distinguishable at the token level. |
| GLM `string-8` | Python batch stripped the literal quotes around `quoted`. Streaming preserved them. |
| GLM `typed-5` to `typed-7` | Rust preserved the scalar integer 9007199254740993123456789 but converted it to a floating-point number inside an array or object. |
| DeepSeek `key-6` | Both recipe paths emitted invalid JSON for the key `file path`. The Python text detector preserved the key. |

Some differences start at rendering. Glimmer inserts a space in literal `<|` sequences in `literal-0` and `literal-1`. Glimmer `literal-3` and GLM `literal-2` contain unescaped field delimiters. These four cases also failed the Lean round trip. DeepSeek fixed turns 4 and 12 contain an unescaped quote inside an attribute name. Treat these separately when assessing parser correctness.
