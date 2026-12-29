# DeepSeek V4.1 Flash latency, throughput and memory

[Integration](DEEPSEEK.md) · [Proof scope](DEEPSEEK-VERIFICATION.md) · [Raw measurements](deepseek-bench.json)

These figures measure parsing or the specified interprocess call on saved continuations
and stress inputs. Generation scheduling, concurrency, hardware, transport and chunking
also affect serving latency.

## Delivery delay

The [single-token test](../tests/deepseek/latency.py) computes when each scalar or tag
receives its final byte from independent messages and template text. It compares that
position to the actual event ID for both raw and JSON fragments. Counts show immediate
deliveries divided by total observations.

| Event or scalar | Short | Coding | Max extra IDs |
| --- | ---: | ---: | ---: |
| Reasoning | 232 / 232 | 481 / 481 | 0 |
| Content | 186 / 194 | 4,502 / 4,651 | 1 |
| Call name | 20 / 20 | 5 / 5 | 0 |
| Key and flag | 46 / 46 | 18 / 18 | 0 |
| String value | 558 / 558 | 14,820 / 14,826 | 1 |
| JSON value | 234 / 234 | 12,116 / 12,125 | 1 |
| Field end | 46 / 46 | 18 / 18 | 0 |
| Call close | 20 / 20 | 5 / 5 | 0 |
| Block close | 10 / 10 | 3 / 3 | 0 |

On coding turns, 26,936 of 26,951 argument scalars arrived immediately (**99.94%**).
A newline or `<` can start a delimiter. The measured maxima apply to these fixtures.
The [latency proof](../DeepSeek/Proof/Latency.lean) characterizes exactly the longest
candidate suffix withheld from live text and previews. Bounds are ten atoms in content,
13 in a value and three additional unfinished UTF-8 bytes. A dedicated DSML ID counts
as one atom. Incomplete tags require more input. A missing type flag may delay JSON
commitment until field close.

## Native Lean

The measurements used Linux x86-64, logical CPU 16, Lean 4.37.1 Release and
`LEAN_NUM_THREADS=1`. Columns report medians over three independent processes.
Each process loads the vocabulary, tools, fixtures and chunks and checks output byte counts.
Throughput includes parser creation, consumption and ending. Loading, chunking and
serialization are excluded. A separate latency pass times each `feed` or batch turn
including clock overhead. ID counts include end tokens.

- [Short](../tests/deepseek/turns.json) has 16 turns, 1,529 IDs and 20 calls in
  thinking and chat modes. Each process runs 1,000 passes.
- [Coding](../tests/deepseek/coding.json) has four turns, 11,115 IDs and five calls
  with patches, code, nested JSON and multilingual text. Each process runs 142 passes.
  Both sets use constructed conversations rendered by the checkpoint template and tokenizer.

| Corpus | API | IDs/chunk | Tokens/s | p50 µs | p95 µs | p99 µs |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Short | `feed` | 1 | 3,075,165 | 0.250 | 1.262 | 1.593 |
| Short | `feed` | 16 | 3,570,231 | 4.066 | 5.808 | 6.440 |
| Short | `parse` | turn | 3,846,703 | 23.325 | 69.455 | 72.460 |
| Coding | `feed` | 1 | 3,296,981 | 0.281 | 0.481 | 0.781 |
| Coding | `feed` | 8 | 4,901,004 | 1.563 | 2.494 | 4.166 |
| Coding | `feed` | 16 | 5,122,954 | 3.065 | 4.517 | 6.530 |
| Coding | `feed` | 64 | 5,453,713 | 11.418 | 16.605 | 21.062 |
| Coding | `feed` + `Output.consume` | 16 | 4,951,369 | 3.195 | 4.817 | 6.870 |
| Coding | `feedWith` | 16 | 3,348,168 | 4.787 | 7.151 | 8.293 |
| Coding | `parse` | turn | 4,873,160 | 200.123 | 1,402.767 | 1,457.460 |

`feed` includes creating the event array and counting each payload, including on-demand
escaping in `arguments`. `feedWith` invokes a custom function for fine-grained events.
`feed` and `parse` can combine ordinary UTF-8 runs that require no delimiter matching.
See the [equivalence proof](../DeepSeek/Proof/Runs.lean).

## Synchronous JSON Lines

A Python 3.12.3 client sends each coding chunk and waits for the decoded response.
Streams use `collect=false`. Throughput includes tool transfer, session creation and
finishing. Percentiles measure one feed or one full parse. Both processes use the same
CPU affinity as the native benchmark. Timing excludes startup and vocabulary loading.

| IDs/chunk | Tokens/s | p50 µs | p95 µs | p99 µs |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 51,651 | 18.97 | 20.04 | 24.15 |
| 16 | 538,932 | 27.79 | 34.04 | 40.30 |
| 64 | 1,051,662 | 54.28 | 72.11 | 88.43 |
| turn | 1,788,664 | 845.24 | 3,384.11 | 3,417.24 |

For earliest display feed each available ID immediately. If the engine already returns
a batch, forward the whole batch.

## Long inputs and memory

The [native driver](../DeepSeekBench.lean) repeats ID 19923 or 30594 in text, explicit
strings or long strings in explicit JSON arrays. Streaming reuses one 16-ID array and
also parses headers, fields, closing tags and EOS where applicable. Linux `VmHWM`
includes the runtime, vocabulary, driver and allocator. Dedicated stress processes
avoid storing the arrays used for latency percentiles.

| Workload | 10K peak MiB | 1M peak MiB | 1M tokens/s |
| --- | ---: | ---: | ---: |
| English content, deltas | 11.95 | 11.96 | 9,215,087 |
| Chinese content, deltas | 11.86 | 11.82 | 6,858,923 |
| String field, deltas | 11.98 | 11.95 | 6,220,118 |
| JSON field, deltas | 11.95 | 11.95 | 4,344,191 |
| String field, collect | 15.78 | 31.93 | 5,896,431 |
| String field, batch | 15.96 | 57.85 | 5,649,266 |

For canonical inputs at fixed depth, key count and tag length, a delta consumer can
release delivered values. The parser retains the active tag, distinct keys, JSON stack,
vocabulary and registry. A long unfinished header, deep nesting, many keys, an entire
field awaiting type inference or a large chunk can increase memory. Collection also
keeps text, arguments and the active preview. JSON Lines requires space for a complete line.

## Reproduce

```sh
lake build deepseek deepseek_bench
uv run python tests/deepseek/latency.py
LEAN_NUM_THREADS=1 taskset -c 16 uv run python scripts/bench_deepseek.py --json deepseek-bench.json
```

Adjust or remove `taskset -c 16` for your machine. The driver uses the standard library.
Pass `--pipe-rounds 0` to skip client tests. For individual scenarios, run

```sh
.lake/build/bin/deepseek_bench coding stream 1 142
.lake/build/bin/deepseek_bench string stream 16 1000000
.lake/build/bin/deepseek_bench json stream 16 1000000
```
