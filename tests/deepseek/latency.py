#!/usr/bin/env python3
"""Measure extra tokens until delivery from independent source byte offsets."""
from bisect import bisect_left
from collections import defaultdict
import itertools
import json

from protocol import HERE, Client, OPEN, END, CLOSE, DONE, SPECIAL, END_THINK, EOS, invoke, parameter, piece, consume


def source(row):
    # Generate the expected writes from message fields and template literals.
    # Neither parser state nor the positions of its events are used here.
    expected = row["expected"]
    wire = bytearray()
    labels = []

    def add(s, label=None):
        wire.extend(s.encode())
        if label:
            labels.append((label, s, len(wire)))

    def text(s, channel):
        for char in s:
            add(char, channel)

    if row["mode"] == "thinking":
        text(expected["reasoning"], "reasoning")
        add(SPECIAL[END_THINK])
    text(expected["content"], "content")
    if expected["calls"]:
        add("\n\n" + OPEN + "\n")
        for call in expected["calls"]:
            ns = call["namespace"]
            qualified = (ns+"::" if ns else "") + call["name"]
            add(invoke(qualified), "call")
            add("\n")
            for k, v in call["arguments"].items():
                raw = isinstance(v, str)
                add(parameter(k, "true" if raw else "false"), "parameter")
                text(v if raw else json.dumps(v, ensure_ascii=False), "string" if raw else "json")
                add(DONE, "endParameter")
                add("\n")
            if not call["arguments"]:
                add("\n")
            add(CLOSE, "close")
            add("\n")
        add(END, "blockClosed")
    add(SPECIAL[EOS])
    assert bytes(wire) == row["wire"].encode() == b"".join(map(piece, row["tokens"]))
    ends = list(itertools.accumulate(len(piece(i)) for i in row["tokens"]))
    return [(label, s, bisect_left(ends, offset)) for label, s, offset in labels]


def measure(client, corpus):
    waits = defaultdict(list)
    for row in corpus["cases"]:
        expected = iter(source(row))
        log = []
        client(op="start", tools=corpus["tools"], mode=row["mode"])
        key = None
        for idx, token in enumerate(row["tokens"]):
            packet = client(op="feed", tokens=[token])
            log.extend(packet["events"])
            for e in packet["events"]:
                kind = e["type"]
                if kind == "parameter":
                    key = "string" if e["string"] else "json"
                if kind == "text":
                    kind, pieces = e["channel"], e["text"]
                elif kind == "data":
                    kind, pieces = key, e["raw"]
                    escaped = json.dumps(pieces, ensure_ascii=False)[1:-1] if key == "string" else pieces
                    assert e["arguments"] == escaped, "raw preview did not contribute its JSON delta"
                else:
                    pieces = [None]
                for p in pieces:
                    label, original, earliest = next(expected)
                    assert kind == label and (p is None or p == original), (e, label, original)
                    if label == "call":
                        assert original == invoke(e["qualifiedName"])
                    elif label == "parameter":
                        assert original == parameter(e["key"], "true" if e["string"] else "false")
                    assert idx >= earliest
                    waits[label].append(idx-earliest)
        assert next(expected, None) is None
        final = client(op="finish")
        assert not final["events"] and final["status"]["normalEnd"]
        consume(log, final["output"])
    return {k: {"immediate": v.count(0), "total": len(v), "maxExtraTokens": max(v)}
            for k,v in waits.items()}


def main():
    results = {}
    with Client() as client:
        for case in ["turns", "coding"]:
            corpus = json.loads((HERE/(case+".json")).read_text())
            report = results[case] = measure(client, corpus)
            for k, v in report.items():
                if k in ("content", "string", "json"):
                    assert v["maxExtraTokens"] <= 14
                else:
                    assert v["maxExtraTokens"] == 0
                assert v["immediate"] >= 0.9 * v["total"]
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
