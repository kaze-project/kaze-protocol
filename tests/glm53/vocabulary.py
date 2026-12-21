#!/usr/bin/env python3
"""Exercise every ordinary GLM token through the compiled decoder.

Use single-byte vocabulary entries to complete partial UTF-8 words. Check
two distinct BPE segmentations and independent chunking of the same bytes.
"""
import argparse
import codecs
from collections import Counter
from pathlib import Path

from protocol import Client, ROOT, END, TOOLS, call, piece, raw


def surround(token):
    """Return UTF-8 context bytes, or None for a forbidden leading byte."""
    data = piece(token)
    n = 0
    while n < len(data) and data[n] & 0xc0 == 0x80:
        n += 1
    left = (b"", b"\xc2", b"\xe1", b"\xf1")[n]
    dec = codecs.getincrementaldecoder("utf-8")()
    try:
        dec.decode(left + data)
    except UnicodeDecodeError:
        return None
    rest, _ = dec.getstate()
    if not rest:
        return left, b""
    need = (2 if rest[0] < 0xe0 else 3 if rest[0] < 0xf0 else 4) - len(rest)
    # E0 and F0 have a lower bound on the first continuation.
    first = {b"\xe0": 0xa0, b"\xf0": 0x90}.get(rest, 0x80)
    right = bytes([first]) + b"\x80" * (need - 1)
    dec.decode(right, final=True)
    return left, right


def block(p, ids, tokenizer):
    data = b"".join(map(piece, ids))
    text = data.decode("utf-8")
    if tokenizer:
        assert tokenizer.decode(ids, skip_special_tokens=False) == text
    actual = p.parse([END] + ids)
    assert actual["status"]["fault"] is None
    assert actual["output"] == dict(content=text, reasoning="", calls=[])
    assert p.parse([END] + raw(data)) == actual
    # Stream the very same BPE bytes in a known string field.
    framed = call("f", [("s", ids)])
    p.start(TOOLS, collect=False)
    delivery = []
    for i in range(0, len(framed), 47):
        r = p.feed(framed[i:i+47])
        for e in r["events"]:
            if e["type"] == "data":
                assert e["delivery"] == "escaped"
                delivery.append(e["raw"])
    assert "".join(delivery) == text
    status = p.finish()["status"]
    assert status["fault"] is None and status["closed"] == 1


def fragment(p, left, token, right):
    p.start([], collect=False)
    dec = codecs.getincrementaldecoder("utf-8")()
    for i in [*raw(left), token, *raw(right)]:
        r = p.feed([i])
        expected = dec.decode(piece(i))
        assert r["events"] == ([dict(type="text", channel="reasoning", text=expected)]
                               if expected else [])
        assert not r["status"]["terminal"]
        assert r["status"]["heldBytes"] == len(dec.getstate()[0]) <= 3
    assert p.finish()["status"]["fault"] == "incompleteReasoning"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--model", type=Path, help="also compare the supplied Hugging Face tokenizer")
    args = ap.parse_args()
    tokenizer = None
    if args.model:
        from tokenizers import Tokenizer
        tokenizer = Tokenizer.from_file(str(args.model / "tokenizer.json"))
    p = Client(ROOT / ".lake/build/bin/glm53")
    counts = Counter()
    ids = []
    try:
        for i in range(154820):
            pads = surround(i)
            if pads is None:
                b, = piece(i)
                assert b in [192, 193] or b >= 245
                bad = p.parse([END, i])
                assert bad["status"]["fault"] == "invalidUtf8" and not bad["output"]["content"]
                counts["illegal"] += 1
                continue
            left, right = pads
            if left or right:
                fragment(p, left, i, right)
                counts["split"] += 1
            else:
                counts["whole"] += 1
            ids.extend([*raw(left), i, *raw(right)])
            if len(ids) >= 1024:
                block(p, ids, tokenizer)
                ids = []
        if ids:
            block(p, ids, tokenizer)
    finally:
        p.close()
    assert counts == dict(whole=153725, split=1082, illegal=13)
    print("GLM-5.3 vocabulary OK", dict(counts))


if __name__ == "__main__":
    main()
