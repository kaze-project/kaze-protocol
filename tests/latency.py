#!/usr/bin/env python3
"""Measure intrinsic lag in tokens, independently of wall time and transport."""
from bisect import bisect_left
from collections import Counter, deque
from itertools import accumulate
import json
import re

from protocol import BPE, CONTROLS, FIX, CODING, BINARY, Client, offset

SPECIAL = {i: s.encode() for s, i in CONTROLS.items()}
TEXT = re.compile(r" to=(self|user|commentary)<\|message\|>(.*?)(?=<\|eo[mt]\|>)", re.S)
TAG = re.compile(r'<atem:invoke name="[^"]*">|<atem:parameter name="[^"]*">(.*?)</atem:parameter>|'
                 r"</atem:invoke>|</atem:function_calls>", re.S)


def ready(case):
    """Source positions for these well-formed fixtures only. No recovery rules."""
    wire = case["wire"]
    pieces = [SPECIAL[i] if i in SPECIAL else BPE[offset(i):offset(i+1)] for i in case["tokens"]]
    assert b"".join(pieces) == wire.encode()
    ends = list(accumulate(map(len, pieces)))
    source = [bisect_left(ends, end) + 1 for end in accumulate(len(c.encode()) for c in wire)]
    marks = []

    def payload(ty, lo, hi):
        marks.extend((pos, ty, wire[pos]) for pos in range(lo, hi))

    for m in TEXT.finditer(wire):
        payload("reasoning" if m[1] == "self" else m[1], m.start(2), m.end(2))
    for m in TAG.finditer(wire):
        if m[0].startswith("<atem:invoke "):
            ty = "call"
        elif m[0].startswith("<atem:parameter "):
            marks.append((m.start(1)-1, "parameter", None))
            payload("data", *m.span(1))
            ty = "endParameter"
        elif m[0].startswith("</atem:invoke"):
            ty = "close"
        else:
            ty = "blockClosed"
        marks.append((m.end()-1, ty, None))
    return deque((source[pos], ty, ch) for pos, ty, ch in sorted(marks))


def measure(dataset, title):
    c = Client(BINARY)
    lag = {}
    try:
        for case in dataset["cases"]:
            queue = ready(case)
            c.send(op="start", tools=dataset["tools"], collect=False)
            stream = False
            prior = []
            for now, token in enumerate(case["tokens"], 1):
                for e in c.send(op="feed", tokens=[token])["events"]:
                    ty = e.get("channel", e["type"])
                    if ty == "parameter":
                        stream = e["streamString"]
                        prior.clear()
                    if ty == "commitString":
                        assert not stream
                        assert e["arguments"] == json.dumps("".join(prior), ensure_ascii=False)[:-1]
                        stream = True
                        continue
                    if ty == "data":
                        if not stream:
                            prior.append(e["raw"])
                        assert e["arguments"] == (json.dumps(e["raw"], ensure_ascii=False)[1:-1] if stream else "")
                    for ch in e.get("text", e.get("raw", [None])):
                        start, target, actual = queue.popleft()
                        assert (target, actual) == (ty, ch), (target, actual, ty, ch)
                        assert start <= now
                        lag.setdefault(ty, Counter())[now-start] += 1
            assert not queue, queue
            assert not c.send(op="finish")["events"]
    finally:
        c.close()
    print(f"Extra tokens after final byte of scalar/tag ({title}, chunk size 1)")
    for key, data in lag.items():
        n = sum(data.values())
        print(f"{key:15} {n:4} observations, {100*data[0]/n:6.2f}% immediate, lag counts {dict(data)}")
        if key in ("call", "close", "parameter", "endParameter", "blockClosed"):
            assert max(data) == 0
        else:
            assert max(data) <= 6  # budget for these fixtures, not a universal bound


if __name__ == "__main__":
    measure(FIX, "short")
    measure(CODING, "coding")
