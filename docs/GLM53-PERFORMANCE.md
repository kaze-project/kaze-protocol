# GLM-5.3 latency, throughput and memory

[Integration](GLM53.md) · [Proofs](GLM53-VERIFICATION.md) · [Raw results](glm53-bench.json) · [Lean benchmark](../Glm53Bench.lean)

## Reproduce

```sh
lake build glm53 glm53_bench
uv run python scripts/bench_glm53.py --json glm53-bench.json
.lake/build/bin/glm53_bench coding stream 1 142
.lake/build/bin/glm53_bench string stream 16 1000000
```

The recorded runs used AMD x86-64 Linux, glibc 2.39, Lean 4.37.1 Release and Python 3.12.3.
Prefix the Python command with `taskset -c 7` to reproduce the single-CPU affinity where
available. Each column reports the median of three independent processes. Throughput
counts input IDs per second and excludes model inference. Timing depends on host,
scheduling, workload and chunk width.

The [saved fixtures](../tests/glm53/) use the checkpoint template. `turns` repeats
15 short turns with 575 IDs 2,000 times. `coding` repeats five turns with 8,146 IDs
142 times, using source code, patches, commands, numeric arrays and nested objects.

## Native Lean

Load vocabulary, tools and input arrays before timing. Throughput includes parser
initialization and finishing. Compare text and JSON byte counts to the batch result.
A separate pass times one nonempty feed or an entire batch turn. Final chunks can be shorter.

| Corpus | Mode | IDs/chunk | Tokens/s | p50 µs | p95 µs | p99 µs |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Short | stream | 1 | 3,889,934 | 0.220 | 0.661 | 1.212 |
| Short | stream | 16 | 5,051,610 | 2.544 | 4.857 | 8.142 |
| Short | batch | turn | 5,164,205 | 1.963 | 38.419 | 39.129 |
| Coding | stream | 1 | 4,567,962 | 0.220 | 0.330 | 0.400 |
| Coding | stream | 8 | 6,245,575 | 1.132 | 1.883 | 2.134 |
| Coding | stream | 16 | 6,592,231 | 2.113 | 3.555 | 3.936 |
| Coding | stream | 64 | 7,008,411 | 7.642 | 13.360 | 14.432 |
| Coding | collect | 1 | 4,105,658 | 0.251 | 0.371 | 0.450 |
| Coding | sink | 16 | 8,281,061 | 1.783 | 2.974 | 3.275 |
| Coding | batch | turn | 7,034,550 | 205.282 | 636.235 | 648.814 |

`stream` folds and discards events. `collect` maintains `Output` too. `sink` calls
`feedWith` directly. `batch` calls `parse`. Latencies include timer overhead.
The process RSS for these workloads includes the driver, vocabulary, examples, chunks
and percentile arrays. The long-input probe below isolates streaming memory.

## Time to first usable output

An independent incremental UTF-8 decoder derived the newly available text after each ID.
For 2,703 text tokens and 5,712 value tokens in the fixtures, raw delivery matched that
step exactly. Split scalars wait only for their remaining bytes. The name arrives at the
first definite separator, the key at value start and the close at the invocation's own end ID.

Known strings and valid strict JSON emit argument fragments immediately. An ambiguous
value exposes `data.raw` first and can delay JSON until string commitment or field end.
If a client accumulates 64 IDs before calling `feed`, the parser has to wait for that chunk.

### Synchronous JSON Lines

The same coding corpus ran through a standard-library Python client and a warm Lean
child process. Timing includes encoding, writes, flushes, parsing, serialization and reads.
Streaming uses `collect=false`. Throughput includes `start` and `finish`. Percentiles time
only `feed` round trips. Each batch request carries the full tool list and IDs and returns
the complete result.

| IDs/chunk | Tokens/s | p50 µs | p95 µs | p99 µs |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 52,592 | 18.62 | 19.65 | 23.45 |
| 16 | 552,398 | 26.67 | 30.94 | 38.56 |
| 64 | 1,109,143 | 48.99 | 60.17 | 76.82 |
| turn | 1,890,521 | 1,089.47 | 1,791.92 | 1,810.13 |

## Long inputs and peak memory

Linux `VmHWM` includes the runtime and roughly 1.42 MiB vocabulary. Repeat the five-byte
`hello` piece 10,000 or 1,000,000 times. Streams reuse one 16-ID array without input
history or latency arrays. The larger body or nested string is 5,000,000 bytes.
Tail time covers the last structure and `finish`.

| Workload | 10K peak MiB | 1M peak MiB | 1M tokens/s | 1M tail µs |
| --- | ---: | ---: | ---: | ---: |
| Text, events only | 11.62 | 11.67 | 10,761,805 | 4.53 |
| Known string, events only | 11.67 | 11.72 | 8,422,928 | 7.59 |
| Known array, events only | 11.67 | 11.55 | 4,874,496 | 9.80 |
| String/null, first character excludes null | 11.54 | 11.68 | 8,392,014 | 7.99 |
| Unknown, resolved to array at end | 13.65 | 21.72 | 4,296,964 | 13.71 |
| Unknown, final x forces string | 13.65 | 43.71 | 3,994,410 | 20,377.70 |
| Known string, collect | 15.55 | 31.75 | 7,889,460 | 9.03 |
| Known string, batch | 17.61 | 59.66 | 7,517,811 | — |

The parser can discard delivered text and closed calls. State includes the current chunk,
up to three pending UTF-8 bytes, the current name or key, a per-call key set and JSON stack.
It may retain **the entire undecided value**. Forcing a string on the last character can
require escaping and copying the whole prefix. Declare known large fields explicitly
as `"type":"string"` or `"type":"array"` and subscribe to raw events for previews.

Batch retains input and output. Collection stores the complete result and current raw
field. Repeatedly transmitting full snapshots adds copying. Costs depend on registry size,
per-member schema lookup, deduplication, required-key checks at close and JSON depth.
The list specification and full event histories are intended for verification.
