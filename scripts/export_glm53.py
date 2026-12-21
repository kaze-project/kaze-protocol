#!/usr/bin/env python3
"""Build or check the GLM-5.3 byte vocabulary using only local tokenizer files."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from export_vocab import invert_bytelevel

ROOT = Path(__file__).resolve().parents[1]
COUNT = 154820
STOPS = [154820, 154827, 154829]
SPECIAL = [
    "<|endoftext|>", "[MASK]", "[gMASK]", "[sMASK]", "<sop>", "<eop>",
    "<|system|>", "<|user|>", "<|assistant|>", "<|observation|>",
    "<|begin_of_image|>", "<|end_of_image|>", "<|begin_of_video|>", "<|end_of_video|>",
    "<|begin_of_audio|>", "<|end_of_audio|>", "<|begin_of_transcription|>", "<|end_of_transcription|>",
]
ADDED = [
    "<|code_prefix|>", "<|code_middle|>", "<|code_suffix|>",
    "<think>", "</think>", "<tool_call>", "</tool_call>", "<tool_response>", "</tool_response>",
    "<arg_key>", "</arg_key>", "<arg_value>", "</arg_value>", "/nothink",
    "<|begin_of_box|>", "<|end_of_box|>", "<|image|>", "<|video|>",
]


def read(model):
    data = json.loads((model / "tokenizer.json").read_bytes())
    assert data["decoder"]["type"] == "ByteLevel"
    assert data["model"]["type"] == "BPE"
    assert data["normalizer"] is None
    added = sorted(data["added_tokens"], key=lambda x: x["id"])
    assert [(x["id"], x["content"], x["special"]) for x in added] == [
        (COUNT + j, s, j < len(SPECIAL)) for j, s in enumerate(SPECIAL + ADDED)]
    assert all(not x["lstrip"] and not x["rstrip"] for x in added)
    for file in ["config.json", "generation_config.json"]:
        assert json.loads((model / file).read_bytes())["eos_token_id"] == STOPS
    assert json.loads((model / "tokenizer_config.json").read_bytes())["extra_special_tokens"] == SPECIAL
    vocab = data["model"]["vocab"]
    assert sorted(vocab.values()) == list(range(COUNT))
    inverse = invert_bytelevel()
    pieces = [None] * COUNT
    for s, i in vocab.items():
        pieces[i] = bytes(inverse[c] for c in s)
    assert all(pieces) and max(map(len, pieces)) == 512
    assert {x[0] for x in pieces if len(x) == 1} == set(range(256))
    return pieces


def pack(pieces):
    # Packed 24-bit little-endian offsets, terminated by file size.
    offset = 3 * (COUNT + 1)
    result = bytearray()
    for bs in pieces:
        result.extend(offset.to_bytes(3, "little"))
        offset += len(bs)
    result.extend(offset.to_bytes(3, "little"))
    return bytes(result) + b"".join(pieces)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("model", nargs="?", type=Path, default=Path("/models/target"))
    ap.add_argument("--out", type=Path, default=ROOT / "data/glm53.bpe")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    blob = pack(read(args.model))
    if args.check:
        if args.out.read_bytes() != blob:
            raise SystemExit(f"vocabulary mismatch at {args.out}")
    else:
        args.out.write_bytes(blob)
    print(f"{len(blob)} bytes, SHA256 {sha256(blob).hexdigest()}  {args.out}")


if __name__ == "__main__":
    main()
