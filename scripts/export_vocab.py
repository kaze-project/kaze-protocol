#!/usr/bin/env python3
"""Reproduce the ID-to-byte table from Muse Glimmer 1.5 tokenizer.json.

No tokenizer library or access to a model server is needed. This file is not
part of the runtime. The parser itself only needs the table and the Lean code.
"""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "data" / "glimmer.bpe"
N = 200_000
MARKERS = {
    200000: "<|begin_of_text|>", 200001: "<|end_of_text|>",
    200007: "<|eom|>", 200008: "<|eot|>", 200018: "<|finetune_right_pad|>",
    200022: "<|start|>", 200023: "<|message|>",
}


def invert_bytelevel():
    direct = [*range(33, 127), *range(161, 173), *range(174, 256)]
    indirect = [b for b in range(256) if b not in direct]
    return {**{chr(b): b for b in direct},
            **{chr(256 + i): b for i, b in enumerate(indirect)}}


def pieces(source):
    obj = json.loads(source.read_bytes())
    assert obj["decoder"]["type"] == "ByteLevel"
    assert obj["model"]["type"] == "BPE"
    special = {t["id"]: t["content"] for t in obj["added_tokens"] if t["special"]}
    assert sorted(special) == list(range(N, N + 2048))
    assert {i: special[i] for i in MARKERS} == MARKERS
    inv = invert_bytelevel()
    vocab = obj["model"]["vocab"]
    assert sorted(vocab.values()) == list(range(N))
    result = [None] * N
    for s, i in vocab.items():
        result[i] = bytes(inv[ch] for ch in s)
    assert all(result)
    assert {x[0] for x in result if len(x) == 1} == set(range(256))
    return result


def pack(table):
    # N+1 little-endian 24-bit absolute offsets, followed by raw bytes.
    index = bytearray()
    data = bytearray()
    for token in [*table, b""]:
        index.extend((3 * (N + 1) + len(data)).to_bytes(3, "little"))
        data.extend(token)
    return bytes(index + data)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source", nargs="?", type=Path, default=Path("/models/glimmer/tokenizer.json"))
    ap.add_argument("--out", type=Path, default=DEFAULT)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    blob = pack(pieces(args.source))
    if args.check:
        if args.out.read_bytes() != blob:
            raise SystemExit(f"wrong table: {args.out}")
    else:
        args.out.write_bytes(blob)
    print(f"{len(blob)} bytes, SHA256 {hashlib.sha256(blob).hexdigest()}  {args.out}")


if __name__ == "__main__":
    main()
