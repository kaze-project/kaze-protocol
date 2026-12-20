# Kaze Protocol

A Lean 4 experiment in verifying streaming parsers for model output. The first
case is a single Glimmer ATEM string parameter. It has no external dependencies.

## Run

With [Elan](https://github.com/leanprover/elan) on PATH, run the following
commands from the repository root. Elan selects the pinned Lean toolchain.

```sh
lake build
lake exe check
```

The native check tries every single split of a sample, including inside UTF-8
characters, then feeds it byte by byte. It also checks a truncated closing tag.
[Check.lean](Check.lean) prints the axioms used by the four public theorems.

## Policy

Start just after the opening tag. The first literal `</atem:parameter>`
closes the value. Return all following bytes to the caller. If the stream
ends early, return the raw value including any partial tag and mark it
incomplete. Never execute a tool based on a partial value.

For example, feeding `abc</atem:para` emits `abc`. The suffix could still
be a closing tag. Feeding `meter>next` closes the value and returns `next`
to the caller. Feeding `X` instead releases the buffered bytes as data.

This policy cannot recover the intended text if the model writes a literal
closing tag inside a value. It deliberately omits recovery for missing tags.

## Proven scope

[Kaze/Glimmer.lean](Kaze/Glimmer.lean) defines batch semantics in `reference`
and a streaming implementation in `feed` and `finish`. Start with
`State.pending []`. For all finite lists of byte chunks, including empty chunks:

- `chunk_invariance` proves that chunk boundaries change neither the accumulated
  output nor the resulting state.
- `parser_correct` proves agreement with the batch value, completion status
  and unconsumed suffix after finalization.
- `prefix_safe` proves that every emitted byte prefix remains valid for
  every possible continuation.
- `pending_bound` proves that the undecided buffer between chunks is a proper
  prefix of the delimiter, at most 16 bytes.

The bound excludes emitted data and the suffix returned after closing.
The proofs cover Lean definitions over raw bytes. Tokenization, UTF-8 decoding,
the enclosing tool grammar, SSE serialization and native runtime resource
limits are outside this first experiment.
