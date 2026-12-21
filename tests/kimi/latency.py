"""An exact token-by-token delivery oracle for the official template fixtures.

Use only expected messages and the BPE bytes to schedule a deadline for
every event. All scalar and tag deadlines are enforced, including the raw
and escaped argument deltas. A latency of zero means no extra model tokens.
"""
from __future__ import annotations

import codecs
import json
from collections import Counter

from support import CLOSE, EOM, OPEN, SEP, Client, corpus, golden, replay, vocab


def quote(s):
    return json.dumps(s, ensure_ascii=False)


def attr(s):
    return s.replace("&", "&amp;").replace('"', "&quot;")


def fields(text):
    cursor = json.JSONDecoder()
    assert text.startswith("{") and text.endswith("}")
    i = 1
    kinds = {bool: "boolean", list: "array", dict: "object", str: "string",
             int: "number", float: "number", type(None): "null"}
    while i < len(text)-1:
        key, i = cursor.raw_decode(text, i)
        assert isinstance(key, str) and text[i] == ":"
        first = i + 1
        val, i = cursor.raw_decode(text, first)
        ty = kinds[type(val)]
        raw = val if ty == "string" else text[first:i]
        yield key, ty, raw, ("integer" if type(val) is int else ty)
        if i < len(text)-1:
            assert text[i] == ","
            i += 1


def timeline(row, ranks):
    ids = row["tokens"]
    expected = row["expected"]
    due = [[] for _ in ids]
    held = [0] * len(ids)
    i = 0

    def take(tid):
        nonlocal i
        assert ids[i] == tid, (row["label"], i, tid, ids[i])
        i += 1

    def span(s, make=None):
        nonlocal i
        bs = s.encode()
        j = 0
        decoder = codecs.getincrementaldecoder("utf8")()
        while j < len(bs):
            token = ranks[ids[i]]
            assert bs.startswith(token, j), (row["label"], i, token, bs[j:j+20])
            decoded = decoder.decode(token, final=False)
            if make and decoded:
                due[i].append(make(decoded))
            held[i] = len(decoder.getstate()[0])
            i += 1
            j += len(token)
        assert not decoder.decode(b"", final=True)

    def tag(mark, s, event=None):
        take(mark)
        span(s)
        take(SEP)
        if event:
            due[i-1].append(event)

    if row["thinking"]:
        span(expected["reasoning"], lambda s: dict(type="text", channel="reasoning", text=s))
        tag(CLOSE, "think")
        tag(OPEN, "response")
    span(expected["content"], lambda s: dict(type="text", channel="response", text=s))
    tag(CLOSE, "response")
    if expected["calls"]:
        tag(OPEN, "tools")
        for idx, c in enumerate(expected["calls"]):
            name, args = c["name"], c["arguments"]
            tag(OPEN, f'call tool="{attr(name)}" index="{idx+1}"',
                dict(type="call", name=name, index=idx, wireIndex=str(idx+1),
                     arguments="", registered=True, indexMatches=True))
            for j, (key, ty, raw, actual) in enumerate(fields(args)):
                p = ("{" if not j else ",") + quote(key) + ":"
                tail = '"' if ty == "string" else ""
                field = dict(index=idx, form="field", key=key, valueType=ty)
                tag(OPEN, f'argument key="{attr(key)}" type="{ty}"',
                    dict(type="value", arguments=p+tail, duplicate=False, **field))
                span(raw, lambda s: dict(type="data", raw=s, index=idx,
                                         arguments=quote(s)[1:-1] if tail else s))
                tag(CLOSE, "argument", dict(type="endValue", actual=actual, valid=True,
                                            arguments=tail, **field))
            tag(CLOSE, "call", dict(type="close", index=idx, complete=True, problem=None,
                                    arguments="{}" if args == "{}" else "}"))
        tag(CLOSE, "tools", dict(type="blockClosed", count=len(expected["calls"])))
    tag(CLOSE, "message")
    take(EOM)
    assert i == len(ids)
    return due, held


def verify(client, row, tools, ranks, totals):
    planned, held = timeline(row, ranks)
    client.send("start", prompt_tokens=row["prompt_tail"], tools=tools)
    log = []
    current, closed = None, 0
    data_kind = None
    for i, (tid, events) in enumerate(zip(row["tokens"], planned, strict=True)):
        res = client.send("feed", tokens=[tid])
        got = res["events"]
        assert got == events, (row["label"], i, events, got)
        log.extend(got)
        for e in events:
            t = e["type"]
            if t == "text":
                totals[e["channel"]] += len(e["text"])
            elif t == "data":
                totals[data_kind] += len(e["raw"])
                totals["escaped_or_literal"] += len(e["arguments"])
            else:
                totals[t] += 1
                if t == "call":
                    current = e["index"]
                if t == "value":
                    data_kind = "string" if e["valueType"] == "string" else "typed"
                if t == "close":
                    closed += 1
                    current = None
        status = res["status"]
        assert (status["current"], status["closed"]) == (current, closed)
        assert status["heldBytes"] == held[i] <= 3
        assert status["unresolved"] == 0 and status["fault"] is None
        assert status["terminal"] == (tid == EOM)
    result = client.send("finish")
    assert result["output"] == replay(log) and not result["events"]
    golden(row, result)


def main():
    ranks = vocab()
    with Client() as client:
        for name in ("turns", "coding"):
            data, totals = corpus(name), Counter()
            for row in data["cases"]:
                verify(client, row, data["tools"], ranks, totals)
            print(name, "0 additional tokens", dict(totals))


if __name__ == "__main__":
    main()
