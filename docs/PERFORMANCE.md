# Glimmer latency, throughput and memory

On the coding fixtures, **97.56% of answer characters** and **98.41% of raw argument
characters** arrived on the first token that made them decodable. Every call name, key,
field end, invocation close and block seal arrived with the last token of its tag.
Single-token `Parser.feed` with a consumer took **1.492 µs at p99**. These measurements
exclude generation and network queuing.

## Reproduce

```sh
lake build glimmer glimmer_bench
uv run python tests/latency.py
uv run python scripts/bench.py --json glimmer-native.json
uv run python scripts/bench_pipe.py --json glimmer-pipe.json
```

[Native](bench.json) and [JSON Lines](pipe.json) records include individual runs and
column medians for three independent processes. The host ran Linux on AMD x86-64
with Lean 4.37.1 Release. Each script ran on one logical CPU using `taskset -c 4`.
Absolute times depend on the host, scheduling and inputs.

| Fixtures | Turns | IDs | Calls |
| --- | ---: | ---: | ---: |
| [Short](../tests/turns.json) | 6 | 773 | 7 |
| [Coding](../tests/coding.json) | 4 | 10,695 | 5 |

The template and tokenizer rendered constructed conversations with Lean files, long
patches, nested JSON, multilingual text and code. The benchmarks run without inference.

## Delivery delay

[latency.py](../tests/latency.py) locates the last byte of each scalar or structural
tag in the BPE spans. Delay counts the tokens between that source position and delivery.
Immediate means zero additional tokens. The bytes needed to finish a scalar precede the clock.

| Observation | Short, immediate / total | Coding, immediate / total | Max extra IDs |
| --- | ---: | ---: | ---: |
| Reasoning | 209 / 213 | 474 / 481 | 1 |
| Commentary | 45 / 45 | 65 / 65 | 0 |
| Answer | 32 / 32 | 4,474 / 4,586 | 1 |
| Call name | 7 / 7 | 5 / 5 | 0 |
| Key | 20 / 20 | 18 / 18 | 0 |
| Raw value | 376 / 386 | 26,522 / 26,951 | 4 |
| Field end | 20 / 20 | 18 / 18 | 0 |
| Call close | 7 / 7 | 5 / 5 | 0 |
| Block seal | 7 / 7 | 5 / 5 | 0 |

`data.raw` measures preview latency. A known string streams escaped JSON alongside the raw
value. An ambiguous value can wait until a string commitment or field close for its JSON.

These maxima describe the fixtures. The [general bounds](../Glimmer/Proof/Bounds.lean)
are three pending UTF-8 bytes and 16 pending delimiter scalars inside an argument.
A possible `to=NAME` suffix has no length limit. Plain-text fallback waits for end.
Feeding larger chunks also delays the first observation until the chunk arrives.

## Native Lean

[Bench.lean](../Bench.lean) preloads the vocabulary, tools and IDs. Throughput includes
parser creation and finishing. Timings exclude tokenization, file reads and transport.
A separate monotonic-clock pass measures a feed plus its consumer or a whole batch turn.
The short workload uses 2,000 throughput and 80 latency iterations. Coding uses 142 and 12.

- `stream` consumes `Parser.feed` events and counts text and JSON bytes.
- `collect` also maintains the full result with `Output.consume`.
- `sink` counts bytes directly with `feedWith`.
- `batch` returns the complete result of `parse`.

Each scenario checks byte counts. Regression tests check the contents.
Linux `VmHWM` includes the runtime, vocabulary, fixtures, chunks and latency arrays.

| Corpus | Mode | IDs/chunk | Tokens/s | p50 µs | p95 µs | p99 µs | Peak RSS MiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Short | `batch` | turn | 3,132,157 | 32.560 | 101.424 | 106.032 | 13.71 |
| Short | `stream` | 1 | 2,494,838 | 0.281 | 1.122 | 1.753 | 17.73 |
| Short | `stream` | 8 | 3,026,532 | 2.453 | 4.537 | 5.028 | 15.73 |
| Short | `stream` | 16 | 3,107,005 | 5.237 | 7.791 | 9.204 | 13.71 |
| Short | `stream` | 64 | 3,176,376 | 17.456 | 23.786 | 25.038 | 13.61 |
| Short | `collect` | 16 | 2,998,725 | 5.449 | 8.122 | 9.314 | 13.83 |
| Short | `sink` | 16 | 3,411,270 | 4.818 | 7.241 | 7.632 | 13.62 |
| Coding | `batch` | turn | 2,378,768 | 485.257 | 2778.322 | 2810.150 | 19.58 |
| Coding | `stream` | 1 | 1,959,488 | 0.431 | 1.082 | 1.492 | 23.78 |
| Coding | `stream` | 16 | 2,417,815 | 6.149 | 9.995 | 11.688 | 19.71 |
| Coding | `collect` | 16 | 2,415,272 | 6.379 | 10.316 | 12.028 | 19.71 |

Each coding run has 128,340 single-ID latency samples or 8,040 samples at width 16.
For the 48 batch observations the reported p99 is the maximum.

## Synchronous JSON Lines

[bench_pipe.py](../scripts/bench_pipe.py) sends coding turns to a warm Lean process and
waits for one response per request. Timing includes Python encoding and decoding, pipe
transfer, server decoding, parsing, serialization and flushing. Streams use `collect:false`.
Batch returns a summary. Throughput includes `start`, tools and `finish`. Streaming percentiles
time `feed` round trips. Startup and vocabulary loading happen before measurement.

| Request | Tokens/s | p50 µs | p95 µs | p99 µs |
| --- | ---: | ---: | ---: | ---: |
| 1 ID | 53,407 | 18.13 | 21.23 | 23.39 |
| 16 IDs | 483,838 | 31.02 | 37.98 | 42.48 |
| 64 IDs | 872,697 | 67.01 | 82.88 | 100.97 |
| Whole turn | 1,230,865 | 1,175.32 | 4,978.96 | 5,087.46 |

## Long values and memory

The [long-input probe](../Bench.lean) repeats ID 19873 (`Hello`) to produce bodies of
50,000 or 5,000,000 bytes. Streams reuse a 16-ID array. `tailNs` covers final structure,
termination and byte counting, excluding terminal or network writes. Each row is a process.

| Workload | 10K body IDs, MiB | 1M body IDs, MiB | 1M body IDs, tail µs |
| --- | ---: | ---: | ---: |
| Answer, stream | 13.67 | 13.71 | 9.574 |
| String, stream | 13.66 | 13.73 | 23.816 |
| Untyped Hello, stream | 13.65 | 13.84 | 24.708 |
| Untyped JSON array, stream | 15.55 | 23.62 | 28.142 |
| Same array under string/null, stream | 13.73 | 13.67 | 22.734 |
| String, collect | 15.61 | 33.72 | 27.062 |
| String, batch | 17.62 | 57.62 | whole turn |

For untyped `Hello`, the initial `H` rules out JSON and allows immediate escaping.
The untyped array `["Hello…"]` must stay available until closure. Under string/null,
`[` rules out null immediately. An unpadded valid JSON value can reuse its string.
Trimming, escaping a large pending prefix or copying into the summary can still take
time proportional to the value length on the last step.

Share the 2,012,649-byte vocabulary. Lookup depends on registry size and schema shape,
with a depth budget for references. Deltas require the current chunk, events, registry,
seen keys, partial tag or route, unresolved value and JSON stack. Delivered text and
committed strings can be discarded. Long headers, attributes and JSON values have no
fixed space bound. Collection adds text views, arguments, diagnostics and the live preview.
Batch also retains all IDs. Bound generation and release old states and consumed events.
