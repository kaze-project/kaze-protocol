# Kimi K3.1 Pro latency, throughput and memory

With a known starting channel, every visible scalar, argument character and call boundary
in the coding fixtures arrived as soon as it was decidable. Single-token `feed` plus
consumption reached **4.66 million tokens/s** with **0.390 µs p99**. Synchronous Python
round trips to a warm CLI took **24.477 µs p99**. These exclude inference and network queues.

## Reproduce

Set `MODEL_DIR` to the directory containing the official vocabulary.

```sh
export KIMI_VOCAB="$MODEL_DIR/tiktoken.model"
lake build kimi kimi_bench
uv run python tests/kimi/latency.py
taskset -c 4 uv run python scripts/bench_kimi.py --repeats 5 --json kimi-bench.json
```

[Raw measurements](kimi-bench.json) give five independent processes per scenario,
36 scenarios and medians by column. The host used AMD x86-64 Linux, Lean 4.37.1 Release
and Python 3.12.3. The script and children shared a logical CPU. Adjust or omit `taskset`
for your machine. Timing depends on hardware, scheduling and workload.

[Short conversations](../tests/kimi/turns.json) include 10 turns, 900 IDs and eight calls
with parallel and repeated tools, special characters and number spellings.
[Coding conversations](../tests/kimi/coding.json) include four turns, 11,711 IDs and five
calls with Lean files, patches, nested JSON, tool results and multilingual replies.
The local template and tokenizer rendered constructed conversations without model weights.

## Delay in generated tokens

[latency.py](../tests/kimi/latency.py) reconstructs delivery times from expected messages,
BPE bytes and controls. Each scalar starts at its last UTF-8 byte, each tag at SEP.
Checks include keys, quotes, escapes, commas, braces, indices, slots and closure counts.
Both corpora matched with zero extra tokens.

| Observation | Short | Coding |
| --- | ---: | ---: |
| Reasoning scalars | 86 | 2,391 |
| Response scalars | 157 | 5,225 |
| Call headers / closes | 8 / 8 | 5 / 5 |
| Argument headers / closes | 24 / 24 | 8 / 8 |
| Raw string scalars | 78 | 18,235 |
| Other raw scalars | 171 | 10,272 |
| Escaped `data.arguments` scalars | 273 | 29,233 |
| Block closes | 5 | 3 |

Wider inputs wait for the chunk. Mode `auto` waits for a disambiguating tag.
An unfinished header also waits. The [proofs](KIMI_VERIFICATION.md) cover UTF-8 buffering,
delivery of ordinary decoded runs, and template name and completion timing under their respective hypotheses.

## Native Lean

[KimiBench.lean](../KimiBench.lean) preloads vocabulary, tools and inputs. Throughput includes
creation, feeds, finish and consumption. Byte totals are checked before timing. Short and
coding corpora run 1,300 and 100 iterations. Separate latency passes run 100 and 20 iterations,
using `IO.monoNanosNow` around a feed and its consumer or one batch continuation.

- `stream` counts UTF-8 bytes of text, reasoning and JSON deltas from `Parser.feed`.
- `collect` also builds the full result with `Output.consume`.
- `sink` counts bytes with `feedWith`, avoiding event arrays.
- `batch` calls `parse` for the whole turn.

Peak RSS is process-wide Linux `VmHWM` after throughput and before the latency pass.
It includes startup, shared vocabulary, fixtures, chunks and runtime allocations.

| Corpus | Mode | IDs/chunk | Tokens/s | p50 µs | p95 µs | p99 µs | Peak MiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Short | `batch` | turn | 9,532,014 | 6.359 | 22.194 | 23.245 | 25.40 |
| Short | `stream` | 1 | 5,707,913 | 0.130 | 0.341 | 1.051 | 25.62 |
| Short | `stream` | 16 | 8,668,212 | 1.723 | 2.714 | 2.954 | 25.57 |
| Short | `stream` | 64 | 8,790,807 | 6.249 | 8.903 | 9.765 | 25.52 |
| Short | `collect` | 1 | 5,214,389 | 0.140 | 0.431 | 1.152 | 25.66 |
| Short | `collect` | 16 | 8,259,071 | 1.782 | 2.865 | 3.035 | 25.46 |
| Short | `sink` | 1 | 7,225,760 | 0.120 | 0.281 | 0.961 | 25.48 |
| Short | `sink` | 16 | 10,143,568 | 1.392 | 2.374 | 2.575 | 25.50 |
| Coding | `batch` | turn | 8,520,556 | 123.698 | 730.377 | 744.408 | 27.53 |
| Coding | `stream` | 1 | 4,657,399 | 0.220 | 0.310 | 0.390 | 27.63 |
| Coding | `stream` | 16 | 7,725,455 | 2.073 | 2.574 | 3.065 | 27.61 |
| Coding | `stream` | 64 | 8,117,972 | 7.771 | 9.475 | 11.057 | 27.51 |
| Coding | `collect` | 1 | 4,190,522 | 0.250 | 0.341 | 0.460 | 27.60 |
| Coding | `collect` | 16 | 7,635,588 | 2.103 | 2.584 | 3.044 | 27.60 |
| Coding | `sink` | 1 | 7,192,917 | 0.150 | 0.210 | 0.280 | 27.52 |
| Coding | `sink` | 16 | 9,690,969 | 1.743 | 2.063 | 2.474 | 27.63 |

## Long values and incomplete prefixes

Each body repeats ID 22931 (five-byte `hello`) 10,000 or 1,000,000 times.
Streams reuse a 16-ID array. Batch prebuilds the entire input. `json` contains a long string
in an array, `raw` a long string inside an object. Tail time includes the final structure,
output consumption and terminal check after the body. The vocabulary stays loaded.

| Case | Mode | 10K peak MiB | 1M peak MiB | 1M tokens/s | 1M tail µs |
| --- | --- | ---: | ---: | ---: | ---: |
| `text` | `stream` | 25.60 | 25.61 | 11,220,520 | 6.650 |
| `string` | `stream` | 25.63 | 25.62 | 8,376,909 | 8.613 |
| `json` | `stream` | 25.44 | 25.55 | 6,646,509 | 9.575 |
| `raw` | `stream` | 25.57 | 25.55 | 6,664,366 | 9.404 |
| `string` | `collect` | 25.57 | 33.62 | 8,172,907 | 13.571 |
| `string` | `batch` | 25.54 | 61.61 | 8,258,691 | — |
| `auto` | `stream` | 25.57 | 41.55 | 29,872,799 | 10.376 |
| `header` | `stream` | 27.62 | 77.56 | 8,432,497 | 88,632.351 |

With known channels, fixed keys and fixed JSON depth, a delta consumer can discard delivered
portions of a 5 MB body. State includes the current tag, partial UTF-8, per-call key set and
first issue, JSON stack and lexical cursor. `feed` buffers the current events. Collection
and batch results grow with output size.

`auto` can retain the entire ambiguous prefix until a closing tag, so its throughput gives
little information about display latency. `header` places the long text in a key and pays
attribute handling and quoting costs at header end. Key lengths, key counts, registry size,
JSON depth and chunk width matter. Registration uses exact list lookup at call start.
Duplicate detection uses a hash set.

## Synchronous JSON Lines

[bench_kimi.py](../scripts/bench_kimi.py) starts a new process per measurement. A warmup
request absorbs about 0.12 seconds of startup and vocabulary loading. Timing includes
both JSON codecs, pipes and Python. The coding corpus runs 30 times in batch and three
times in streaming mode with `collect=false`. Throughput includes `start` and `finish`.
Percentiles cover `feed` or one batch request. RSS covers the server process only.

| IDs/chunk | Tokens/s | p50 µs | p95 µs | p99 µs | Peak MiB |
| ---: | ---: | ---: | ---: | ---: | ---: |
| turn | 2,079,890 | 776.267 | 2,656.558 | 2,697.100 | 25.59 |
| 1 | 50,621 | 19.390 | 20.511 | 24.477 | 25.49 |
| 16 | 544,544 | 28.233 | 32.369 | 37.176 | 25.59 |
| 64 | 1,114,178 | 53.752 | 63.636 | 75.354 | 25.59 |

Feed individual IDs for earliest display. Forward an existing batch as a unit to avoid
extra round trips. For an in-process consumer, use the [Lean API](KIMI.md#lean-api).
