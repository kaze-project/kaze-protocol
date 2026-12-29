#!/usr/bin/env python3
"""Black-box checks of the native GLM-5.3 JSON Lines transport (stdlib only)."""
import argparse
import codecs
from collections import Counter
import hashlib
import json
from pathlib import Path
import random
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
VOCAB = (ROOT / "data/glm53.bpe").read_bytes()
assert hashlib.sha256(VOCAB).hexdigest() == "bdd19e858bb0716ee7575804dce53c3910249dc904d7933ec6a3aea9bb8a00e5"
EXTRA = [
    "<|code_prefix|>", "<|code_middle|>", "<|code_suffix|>", "<think>", "</think>",
    "<tool_call>", "</tool_call>", "<tool_response>", "</tool_response>", "<arg_key>",
    "</arg_key>", "<arg_value>", "</arg_value>", "/nothink", "<|begin_of_box|>",
    "<|end_of_box|>", "<|image|>", "<|video|>",
]
STOPS = {154820: "eos", 154827: "user", 154829: "observation"}
THINK, END, OPEN, CLOSE, KEY, END_KEY, VALUE, END_VALUE = (154841, 154842, 154843, 154844,
                                                         154847, 154848, 154849, 154850)
ENDS = ["stop", "length", "cancelled", "user", "observation", "eof", "eos"]
RNG = random.Random(5300)
COUNTS = Counter()


def piece(i):
    if i >= 154838:
        return EXTRA[i - 154838].encode()
    assert 0 <= i < 154820
    return VOCAB[int.from_bytes(VOCAB[i*3:i*3+3], "little"):
                 int.from_bytes(VOCAB[i*3+3:i*3+6], "little")]


BYTE = {bs[0]: i for i in range(154820) if len(bs := piece(i)) == 1}
assert len(BYTE) == 256


def raw(s):
    """Force the ordinary single-byte spelling, even for control tags."""
    return [BYTE[b] for b in (s.encode() if isinstance(s, str) else s)]


def field(k, v):
    return [KEY, *raw(k), END_KEY, VALUE, *(raw(v) if isinstance(v, str) else v), END_VALUE]


def call(name, pairs=()):
    return [OPEN, *raw(name), *(i for k, v in pairs for i in field(k, v)), CLOSE]


def batches(xs):
    parts, offset = [[]], 0
    while offset < len(xs):
        width = RNG.choice([1, 2, 3, 4, 8, 16, 32, 63])
        parts.append(xs[offset:offset+width])
        offset += width
    return parts + [[]]


def canonical(v):
    # JSON equality that distinguishes strings, booleans, ints and floats.
    return json.dumps(v, ensure_ascii=False, allow_nan=False)


class Client:
    def __init__(self, exe):
        self.p = subprocess.Popen([exe], cwd=ROOT, stdin=-1, stdout=-1, text=True, encoding="utf-8")

    def send(self, req, error=False):
        COUNTS["requests"] += 1
        self.p.stdin.write((req if isinstance(req, str) else canonical(req)) + "\n")
        self.p.stdin.flush()
        line = self.p.stdout.readline()
        assert line, ("native parser exited", self.p.poll())
        r = json.loads(line)
        assert ("error" in r) == error, (str(req)[:400], str(r)[:400])
        return r

    def close(self):
        self.p.stdin.close()
        self.p.stdout.close()
        assert self.p.wait(timeout=10) == 0

    def parse(self, ids, tools=(), end="eof"):
        return self.send(dict(tokens=ids, tools=tools, end=end))

    def start(self, tools, collect=True):
        r = self.send(dict(op="start", tools=tools, collect=collect))
        assert r["events"] == [] and r["status"]["zone"] == "reasoning"
        return r

    def feed(self, ids):
        return self.send(dict(op="feed", tokens=ids))

    def finish(self, end="eof"):
        return self.send(dict(op="finish", end=end))


def events_normalized(events):
    """Ignore only grouping of adjacent text / raw data of the same kind."""
    out = []
    for e in events:
        kind = e["type"]
        if kind == "text":
            key, s, args = (kind, e["channel"]), e["text"], ""
        elif kind == "data":
            key, s, args = (kind, e["index"], e["delivery"]), e["raw"], e["arguments"]
        else:
            out.append(e)
            continue
        assert s
        if out and isinstance(out[-1], list) and out[-1][0] == key:
            out[-1][1] += s
            out[-1][2] += args
        else:
            out.append([key, s, args])
    return out


def replay(events, status):
    """Independent consumer, using only documented on-the-wire events."""
    out = dict(reasoning="", content="", calls=[])
    calls = out["calls"]
    for e in events:
        kind = e["type"]
        if kind == "text":
            out[e["channel"]] += e["text"]
            continue
        i = e["index"]
        if kind == "call":
            assert i == len(calls) and e["arguments"] == "{"
            assert not calls or calls[-1]["complete"]
            calls.append(dict(index=i, name=e["name"], registered=e["registered"],
                              complete=False, clean=False, arguments="", preview=None,
                              issues=[] if e["registered"] else [dict(type="unknownTool")]))
        c = calls[i]
        assert i == len(calls) - 1 and not c["complete"]
        c["arguments"] += e["arguments"]
        if kind == "parameter":
            assert c["preview"] is None
            c["preview"] = dict(key=e["key"], raw="")
            if e["unexpected"]:
                c["issues"].append(dict(type="unexpected", key=e["key"]))
        elif kind == "data":
            s = e["raw"]
            d = e["delivery"]
            assert d in ("json", "escaped", "preview")
            if d == "json":
                assert s == e["arguments"]
            elif d == "escaped":
                assert json.loads('"' + e["arguments"] + '"') == s
            else:
                assert not e["arguments"]
            c["preview"]["raw"] += s
        elif kind == "commitString":
            assert json.loads(e["arguments"] + '"') == c["preview"]["raw"]
        elif kind == "endParameter":
            assert c["preview"]["key"] == e["key"]
            if e["mismatch"]:
                c["issues"].append(dict(type="typeMismatch", key=e["key"]))
            c["preview"] = None
        elif kind == "duplicate":
            assert e["arguments"] == "" and c["preview"] is None
            c["issues"].append(dict(type="duplicate", key=e["key"]))
        elif kind == "close":
            assert c["preview"] is None and e["arguments"] == "}"
            assert isinstance(json.loads(c["arguments"]), dict)
            c["complete"] = True
            c["issues"].extend(dict(type="missing", key=k) for k in e["missing"])
            c["clean"] = c["registered"] and not c["issues"]
        else:
            assert kind == "call"
    closed = sum(c["complete"] for c in calls)
    assert closed == status["closed"]
    assert status["current"] == (closed if len(calls) > closed else None)
    return out


def stream(p, tools, parts, end, expected, log=None, *, collect=True, check_stopped=False):
    p.start(tools, collect)
    es = []
    terminal = None
    for block in parts:
        r = p.feed(block)
        if not block or terminal:
            assert not r["events"]
        if terminal:
            assert terminal == r["status"]
        if r["status"]["terminal"]:
            terminal = r["status"]
        es.extend(r["events"])
    final = p.finish(end)
    assert final["status"]["terminal"] and final["events"] == []
    if terminal:
        assert terminal == final["status"]
    if collect:
        assert final["output"] == expected["output"]
    else:
        assert "output" not in final
    assert final["status"] == expected["status"]
    assert replay(es, final["status"]) == expected["output"]
    normal = events_normalized(es)
    if log is not None:
        assert normal == log
    if check_stopped:
        assert p.feed([THINK, 0, OPEN, 999999]) == dict(events=[], status=final["status"])
        assert p.finish("cancelled") == final
    COUNTS["streams"] += 1
    return normal


def assert_stable(x, y):
    for k in ["reasoning", "content"]:
        assert y[k].startswith(x[k])
    assert len(x["calls"]) <= len(y["calls"])
    for i, c in enumerate(x["calls"]):
        d = y["calls"][i]
        for k in ["name", "index", "registered"]:
            assert c[k] == d[k]
        assert d["arguments"].startswith(c["arguments"])
        assert d["issues"][:len(c["issues"])] == c["issues"]
        if c["complete"]:
            assert c == d
        if c["preview"] and d["preview"] and c["preview"]["key"] == d["preview"]["key"]:
            assert d["preview"]["raw"].startswith(c["preview"]["raw"])


def progress(p, tools, row, final, all_cuts):
    """Check the earliest token carrying every UTF-8 scalar and raw value.

    This uses the packed ordinary bytes and Python's incremental UTF-8 codec,
    plus the known boundaries of canonical template turns.
    """
    ids = row["tokens"]
    p.start(tools, collect=False)
    decode = codecs.getincrementaldecoder("utf-8")()
    events = []
    zone, count = "reasoning", 0
    prev = dict(reasoning="", content="", calls=[])
    for pos, i in enumerate(ids, 1):
        r = p.feed([i])
        status, now = r["status"], r["events"]
        assert not status["terminal"] and status["fault"] is None
        text = decode.decode(piece(i))
        assert status["heldBytes"] == len(decode.getstate()[0]) <= 3
        emitted = "".join(e["text"] for e in now if e["type"] == "text")
        raw_text = "".join(e["raw"] for e in now if e["type"] == "data")
        types = [e["type"] for e in now]
        if zone in ("reasoning", "content") and i not in (END, OPEN):
            assert emitted == text and not raw_text
            assert all(e["channel"] == zone for e in now)
            COUNTS["text_tokens"] += 1
        elif zone == "value" and i != END_VALUE:
            assert not emitted and raw_text == text
            COUNTS["value_tokens"] += 1
        else:
            assert not emitted and not raw_text
            if i == END and zone == "reasoning":
                zone = "content"
            elif i == OPEN and zone in ("content", "afterCall"):
                zone = "name"
            elif i == KEY and zone in ("name", "arguments"):
                assert types == (["call"] if zone == "name" else [])
                zone = "key"
            elif i == END_KEY and zone == "key":
                zone = "beforeValue"
            elif i == VALUE and zone == "beforeValue":
                assert types == ["parameter"]
                zone = "value"
            elif i == END_VALUE and zone == "value":
                assert types == ["endParameter"]
                zone = "arguments"
            elif i == CLOSE and zone in ("name", "arguments"):
                assert types == (["call", "close"] if zone == "name" else ["close"])
                zone = "afterCall"
                count += 1
            else:
                assert zone in ("name", "key") and not now, (pos, i, text, zone)
        assert status["zone"] == zone and status["closed"] == count
        events.extend(now)
        if all_cuts or pos % 251 == 0 or pos == len(ids):
            out = replay(events, status)
            assert_stable(prev, out)
            assert_stable(out, final["output"])
            prev = out
            # An independent one-shot operation must not reset the active session.
            cut = p.parse(ids[:pos], tools, "length")
            assert cut["output"] == out
            assert cut["status"]["zone"] == zone
            assert cut["status"]["reason"] == "length"
            fault = ("incompleteUtf8" if status["heldBytes"] else
                     "incompleteReasoning" if zone == "reasoning" else
                     None if zone in ("content", "afterCall") else "incompleteTool")
            assert cut["status"]["fault"] == fault
            COUNTS["prefixes"] += 1
    assert decode.decode(b"", final=True) == ""
    assert p.finish() == dict(events=[], status=final["status"])
    return events_normalized(events)


def corpus(p, full):
    for name in ("turns", "coding"):
        data = json.loads((HERE / f"{name}.json").read_bytes())
        for row in data["cases"]:
            ids = row["tokens"]
            assert b"".join(map(piece, ids)).decode() == row["wire"]
            tools = row.get("tools", data["tools"])
            final = p.parse(ids, tools)
            assert final["status"]["fault"] is None, row["case"]
            out = final["output"]
            assert final["status"]["closed"] == len(out["calls"])
            result = dict(reasoning=out["reasoning"], content=out["content"], calls=[])
            for i, c in enumerate(out["calls"]):
                assert c["complete"] and c["clean"] and c["index"] == i
                result["calls"].append(dict(name=c["name"], arguments=json.loads(c["arguments"])))
            assert canonical(result) == canonical(row["expected"]), row["case"]
            COUNTS["turns"] += 1
            COUNTS["calls"] += len(out["calls"])
            short = len(ids) <= 180
            log = progress(p, tools, row, final, short)
            stream(p, tools, [ids], "eof", final, log, check_stopped=True)
            for e in ENDS:
                answer = p.parse(ids, tools, e)
                assert answer == dict(output=out, status={**final["status"], "reason": e})
                stream(p, tools, batches(ids), e, answer, log, collect=e != "length")
            for i, r in STOPS.items():
                combined = ids + [i, 154828, THINK, END, OPEN, *raw(b"\xff"), 999999]
                stopped = p.parse(combined, tools, "length")
                assert stopped == dict(output=out, status={**final["status"], "reason": r})
                stream(p, tools, batches(combined), "stop", stopped, log)
            positions = (range(len(ids) + 1) if full and short else
                         sorted({0, 1, len(ids) // 2, len(ids) - 1, len(ids)}))
            for k in positions:
                stream(p, tools, [ids[:k], [], ids[k:]], "eof", final, log)
                e = ENDS[k % len(ENDS)]
                stream(p, tools, batches(ids[:k]), e, p.parse(ids[:k], tools, e))
                COUNTS["splits"] += 1


def envelope(p):
    p.send(dict(op="feed", tokens=[]), error=True)
    p.start([])
    p.feed(raw("previous"))
    for bad in ("{bad", "null", {}, {"tokens": [-1]}, {"tokens": [True]},
                {"op": "start", "tokens": []}, {"op": "feed", "tokens": [1, "s"]},
                {"op": "finish", "tokens": []}, {"op": "finish", "end": "unknown"},
                {"op": "start", "tools": [{"name": "a"}, {"name": "a"}]},
                {"op": "start", "tools": [{"name": ""}]}, {"op": "oops"}):
        p.send(bad, error=True)
    assert p.parse([END])["output"]["reasoning"] == ""
    assert p.finish()["output"]["reasoning"] == "previous"
    assert p.finish()["status"]["fault"] == "incompleteReasoning"


TOOLS = [
    {"name": "f", "parameters": {
        "properties": {"s": {"type": "string"}, "i": {"type": "integer"},
                       "a": {"type": "array"}, "n": {"type": "number"},
                       "b": {"type": "boolean"}, "o": {"type": "object"}, "x": {},
                       "u": {"type": ["integer", "string"]}, "z": {"type": "null"},
                       "v": {"type": ["null", "string"]}, "t": {"type": ["number", "string"]}},
        "additionalProperties": False}},
    {"name": "g", "parameters": {"required": ["a", "q"], "properties": {"a": {"type": "string"}}}},
    {"name": "k", "parameters": {"additionalProperties": {"type": "string"}}},
    {"name": "f.alias", "parameters": {"properties": {"s": {"type": "integer"}}}},
    {"name": "rec", "parameters": {"properties": {"x": {"$ref": "#/properties/x"}}}},
]


def check(p, ids, fault=None, tools=TOOLS, reason=None, end="stop"):
    result = p.parse(ids, tools, end)
    status = result["status"]
    assert status["terminal"] and status["fault"] == fault, (status, ids[:40])
    if reason is not None:
        assert status["reason"] == reason
    assert status["heldBytes"] <= 3
    log = stream(p, tools, [ids], end, result, check_stopped=True)
    stream(p, tools, [[]] + [[i] for i in ids], end, result, log, collect=False)
    stream(p, tools, batches(ids), end, result, log)
    return result["output"], status


def malformed(p):
    values = [END, OPEN, *raw("f"), KEY, *raw("s"), END_KEY, VALUE]
    first = call("f", [("s", "ok")])
    for ids, fault, zone, pending in [
        ([], "incompleteReasoning", "reasoning", ""),
        ([THINK, *raw("private")], "incompleteReasoning", "reasoning", ""),
        ([OPEN, CLOSE], "invalidName", "name", ""),
        ([OPEN, KEY], "invalidName", "name", ""),
        ([OPEN, *raw("  \n ")], "incompleteTool", "name", ""),
        ([OPEN, *raw("名")], "incompleteTool", "name", "名"),
        ([OPEN, *raw("a<")], "invalidName", "name", "a"),
        ([OPEN, *raw("f"), VALUE], "invalidName", "name", "f"),
        ([OPEN, *raw("f\t")], "incompleteTool", "arguments", ""),
        ([OPEN, *raw("f  extra")], "expectedKeyOrClose", "arguments", ""),
        ([OPEN, *raw("f "), VALUE], "expectedKeyOrClose", "arguments", ""),
        (values[:-2], "incompleteTool", "key", "s"),
        (values[:-1], "incompleteTool", "beforeValue", "s"),
        (values[:-1] + [CLOSE], "expectedValue", "beforeValue", "s"),
        (values[:-1] + raw(" bad"), "expectedValue", "beforeValue", "s"),
        (values, "incompleteTool", "value", ""),
        (values + raw("part") + [CLOSE], "incompleteTool", "value", ""),
        (values + [END_VALUE], "incompleteTool", "arguments", ""),
        (first + [END], "trailingText", "afterCall", ""),
        (first + raw("\ntrailing text"), "trailingText", "afterCall", ""),
        (first + [OPEN] + raw("g"), "incompleteTool", "name", "g"),
        (first + call("g", [("a", "ok")])[:-2], "incompleteTool", "value", ""),
    ]:
        out, s = check(p, ids, fault)
        assert s["zone"] == zone and s["pending"] == pending
        if ids[:len(first)] == first:
            assert s["closed"] == 1 and out["calls"][0]["clean"]
        if fault.startswith("incomplete"):
            assert s["reason"] == "stop"
        else:
            assert s["reason"] is None
    out, _ = check(p, first + call("g", [("a", "partial")])[:-2] + [154829, CLOSE],
                   "incompleteTool", reason="observation")
    assert [c["complete"] for c in out["calls"]] == [True, False]
    assert out["calls"][1]["preview"] == dict(key="a", raw="partial")
    assert out["calls"][1]["arguments"] == '{"a": "partial'
    out, _ = check(p, [THINK] + raw("one") + [END, END] + raw("two") +
                   [THINK] + raw("three") + [END] + raw("four"))
    assert out["reasoning"] == "onethree" and out["content"] == "twofour"
    # Structural whitespace, implicit reasoning end and multiple calls.
    ids = [*raw("reasoning"), OPEN, *raw(" \r\nf\t"), KEY, *raw("s"), END_KEY,
           *raw(" \t"), VALUE, *raw(" verbatim\n"), END_VALUE, *raw(" \r"), CLOSE,
           *raw(" \n"), *call("f"), *raw("\t")]
    out, _ = check(p, ids)
    assert out["reasoning"] == "reasoning" and out["content"] == ""
    assert [json.loads(c["arguments"]) for c in out["calls"]] == [{"s": " verbatim\n"}, {}]


def controls(p):
    literal = "".join(EXTRA) + "<|user|><|endoftext|><|observation|>"
    out, _ = check(p, [*raw(literal), END, *raw(literal)])
    assert out == dict(reasoning=literal, content=literal, calls=[])
    for i in range(154820, 154838):
        if i in STOPS:
            out, _ = check(p, [END, 0, i, OPEN, 999999], reason=STOPS[i])
            assert out["content"] == "!"
            check(p, [i], "incompleteReasoning", reason=STOPS[i])
        else:
            _, s = check(p, [END, i, *call("f")], "invalidToken")
            assert s["invalidToken"] == i and s["reason"] is None
    for i in [154856, 154879, 154880, 2**120 + 24]:
        _, s = check(p, [*call("f"), i], "invalidToken")
        assert s["invalidToken"] == i and s["closed"] == 1
    lit = [i for i in range(154838, 154856) if i not in (THINK, END, OPEN)]
    out, _ = check(p, [END] + lit)
    assert out["content"] == "".join(EXTRA[i-154838] for i in lit)
    # Every non-own marker is literal inside a name/value payload.
    vk = [i for i in range(154838, 154856) if i != END_KEY]
    vv = [i for i in range(154838, 154856) if i != END_VALUE]
    ids = [OPEN, *raw("k"), KEY, *vk, END_KEY, VALUE, *vv, *raw("</arg_value>"), END_VALUE, CLOSE]
    out, _ = check(p, ids)
    assert json.loads(out["calls"][0]["arguments"]) == {
        b"".join(map(piece, vk)).decode(): b"".join(map(piece, vv)).decode() + "</arg_value>"}
    # A real own delimiter wins at its earliest occurrence.
    out, _ = check(p, call("f", [("s", [0, END_VALUE, 1])]), "expectedKeyOrClose")
    assert out["calls"][0]["arguments"] == '{"s": "!"' and not out["calls"][0]["complete"]
    out, _ = check(p, call("f", [("s", [*raw("x"), CLOSE, OPEN, THINK, END])]))
    assert json.loads(out["calls"][0]["arguments"]) == {"s": "x</tool_call><tool_call><think></think>"}


def utf8(p):
    for scalar in ["€", "𐀀", "é", "猫", "\ud7ff", "\ue000", "\U0010ffff", "⚙", "🧑"]:
        ids = raw(scalar)
        for k in range(1, len(ids)):
            out, s = check(p, [END, *ids[:k]], "incompleteUtf8")
            assert s["heldBytes"] == k and not out["content"]
            out, s = check(p, [END, *ids[:k], 154820, *ids[k:]], "incompleteUtf8", reason="eos")
            assert s["heldBytes"] == k and not out["content"]
            check(p, [END, *ids[:k], OPEN], "invalidUtf8")
        out, _ = check(p, [END, *ids])
        assert out["content"] == scalar
    for malformed in ["80", "c0af", "c2ff", "e08080", "eda080", "edbfbf", "f0808080",
                      "f4908080", "f5808080", "ff", "e28241"]:
        out, _ = check(p, [END, *raw("✓"), *raw(bytes.fromhex(malformed)), *call("f")], "invalidUtf8")
        assert out["content"] == "✓" and not out["calls"]
    # Extreme byte lengths also cross token boundaries.
    longest = max(range(154820), key=lambda i: len(piece(i)))
    assert len(piece(longest)) == 512
    out, _ = check(p, [END, longest])
    assert out["content"].encode() == piece(longest)


def parameters(p):
    def inspect(name, pairs, expected, issues=(), tools=TOOLS):
        out, _ = check(p, [END] + call(name, pairs), tools=tools)
        c, = out["calls"]
        assert c["complete"] and c["clean"] == (not issues)
        assert c["name"] == name and canonical(json.loads(c["arguments"])) == canonical(expected)
        assert [(i["type"], i.get("key")) for i in c["issues"]] == list(issues)
        return c

    inspect("f", [("s", "first"), ("s", "second"), ("i", "3"), ("i", "ignored!")],
            {"s": "first", "i": 3}, [("duplicate", "s"), ("duplicate", "i")])
    inspect("f", [("bad", "3"), ("b", "0"), ("i", "1e0"), ("o", "[]")],
            {"bad": 3, "b": 0, "i": 1.0, "o": []},
            [("unexpected", "bad"), ("typeMismatch", "b"),
             ("typeMismatch", "i"), ("typeMismatch", "o")])
    inspect("g", [], {}, [("missing", "a"), ("missing", "q")])
    inspect("g", [("q", "false")], {"q": False}, [("missing", "a")])
    inspect("f", [("s", "01.10")], {"s": "01.10"})
    inspect("f.alias", [("s", "7")], {"s": 7})
    inspect("f.f", [("s", "true")], {"s": True}, [("unknownTool", None)])
    inspect("f", [("s", "true")], {"s": True}, [("unknownTool", None)], tools=[])
    inspect("rec", [("x", "7")], {"x": 7})
    inspect("k", [("", "00"), (" x ", " null "), ("\r\n", "💻\t"), ("__proto__", "{}")],
            {"": "00", " x ": " null ", "\r\n": "💻\t", "__proto__": "{}"})
    for key, raw_value, expected in [
        ("s", "true", "true"), ("v", "true", "true"), ("v", "null", None),
        ("v", "  null ", None), ("u", "12", 12), ("u", "12.3", "12.3"),
        ("u", "-0", "-0"), ("u", " 12 ", " 12 "), ("u", "-12", -12),
        ("i", " 12 ", 12), ("x", " 12 ", 12),
        ("u", "-2e+3", "-2e+3"), ("u", "true", "true"), ("u", "000", "000"),
        ("t", "1e2", 100.0), ("s", "", ""), ("x", "", ""), ("x", " ", " "),
        ("x", '"quoted"', '"quoted"'), ("x", "null", None), ("x", "012", "012"),
        ("x", "[{}]", [{}]), ("x", '{"n":5}', {"n": 5}), ("x", "TRUE", "TRUE"),
        ("x", "0%", "0%"), ("x", "5\n", 5), ("x", "['a']", "['a']"),
        ("a", '[1,{"x":"\\ud83d\\ude00"}]', [1, {"x": "😀"}]),
        ("z", "null", None), ("o", '{ "\\u0000": true }', {"\x00": True}),
    ]:
        inspect("f", [(key, raw_value)], {key: expected})
    c = inspect("f", [("n", "  -0.000100E+008\t")], {"n": -10000.0})
    assert c["arguments"] == '{"n":   -0.000100E+008\t}'
    # Same prefix with different legal endings. Raw data always arrives immediately.
    ids = call("f", [("u", "12")])[:-2]
    p.start(TOOLS)
    events = p.feed(ids)["events"]
    assert events[-1]["delivery"] == "preview" and events[-1]["raw"] == "12"
    assert events[-1]["arguments"] == ""
    assert p.feed(raw("s"))["events"] == [
        dict(type="commitString", index=0, arguments='"12'),
        dict(type="data", index=0, arguments="s", raw="s", delivery="escaped")]
    p.feed([END_VALUE, CLOSE])
    assert json.loads(p.finish()["output"]["calls"][0]["arguments"]) == {"u": "12s"}
    assert json.loads(p.parse(ids+[END_VALUE, CLOSE], TOOLS)["output"]["calls"][0]["arguments"]) == {"u": 12}
    for bad in ["", " ", "+1", "00", ".1", "1.", "1e", "1e+", "-",
                "NaN", "Infinity", "tru", "true false", "[1,]", "{x:3}",
                '{"z":01}', '"\\x"', '"\\uDC00"', '"\\uD800"', '"\\uDBFF\\uDBFF"', '"\x00"']:
        out, s = check(p, call("f", [("i", bad)]), "invalidJson")
        assert s["closed"] == 0 and not out["calls"][0]["complete"]
    for bad, keep in [('["\\uDC', '["\\uD'), ('["\\uD800\\u1', '["\\uD800\\u'),
                      ('["\\uD800\\uDA', '["\\uD800\\uD'), ("[1,]", "[1,"),
                      ("[truX]", "[tru"), ("01", "0")]:
        out, _ = check(p, call("f", [("a", bad)]), "invalidJson")
        c = out["calls"][0]
        assert c["arguments"] == '{"a": ' + keep and c["preview"] == dict(key="a", raw=keep)


def generation(p):
    schema = dict(type="object", properties={"path": {"type": "string"}}, required=["path"])
    tools = [dict(name="read", parameters=schema)]
    grammar = p.send(dict(op="grammar", tools=tools))
    equivalent = [dict(name="read", parameters=dict(schema, allOf=[{}]))]
    assert p.send(dict(op="grammar", tools=equivalent)) == grammar
    for unsupported in [dict(schema, required=[]), dict(schema, allOf=[{"maxProperties": 0}]),
                        dict(schema, properties={"path": {"type": "string", "enum": ["a"]}})]:
        p.send(dict(op="grammar", tools=[dict(name="read", parameters=unsupported)]), error=True)

    def mask(ids):
        return p.send(dict(op="mask", tools=tools, tokens=ids))["allowed"]

    # The four ordinary pieces spell <arg_key> but cannot open a key.
    start = [OPEN, 878]
    spelling = [27, 858, 3097, 29]
    assert b"".join(map(piece, spelling)) == piece(KEY)
    assert mask(start) == [KEY]
    for wrong in [spelling, raw(":"), [CLOSE], [154820]]:
        p.send(dict(op="mask", tools=tools, tokens=start + wrong), error=True)
    before = start + [KEY, 2343, END_KEY]
    assert mask(before) == [VALUE]
    data = before + [VALUE]
    allowed = mask(data)
    assert 25 in allowed and END_VALUE in allowed and KEY not in allowed
    assert END_VALUE not in mask(data + raw(b"\xe0"))
    assert mask(data + [END_VALUE, CLOSE]) == list(STOPS)


def fuzz(p, full):
    chars = ["a", "/", "\n", "\x00", " ", "漢", "🚀", "\\", '"', "é", "<", "∑", ".", "\t", ">"]
    alphabet = [0, 1, 2, 7, 8, 13, 32, 58, 220, 256, 999999, *STOPS,
                *range(154838, 154856), *range(154841, 154851)]
    for j in range(800 if full else 100):
        text = "".join(RNG.choices(chars, k=RNG.randrange(40)))
        obj = {"v": [j, -j, None, True, False, text, {text: []}]}
        s = json.dumps(obj, ensure_ascii=j % 2 == 0, separators=(",", ":"))
        items = [("s", text), ("i", str(j)), ("o", s), ("u", str(j) + "ms"), ("b", "true")]
        RNG.shuffle(items)
        ids = [*raw(text), END, *raw(text), *call("f", items), *call("k", [(text, text)])]
        if j % 4 == 1:
            ids = ids[:RNG.randrange(len(ids)+1)] + RNG.choices(alphabet, k=RNG.randrange(25))
        elif j % 4 == 2:
            for _ in range(RNG.randrange(1, 5)):
                ids[RNG.randrange(len(ids))] = RNG.choice(alphabet + [RNG.randrange(154880)])
        elif j % 4 == 3:
            ids = [RNG.choice(alphabet + [RNG.randrange(154880)]) for _ in range(RNG.randrange(64))]
        e = RNG.choice(ENDS)
        r = p.parse(ids, TOOLS, e)
        if j % 4 == 0:
            out = r["output"]
            a, b = out["calls"]
            assert a["clean"] and b["clean"]
            assert out["content"] == text == out["reasoning"]
            assert json.loads(a["arguments"]) == dict(s=text, i=j, o=obj, u=f"{j}ms", b=True)
            assert json.loads(b["arguments"]) == {text: text}
        log = stream(p, TOOLS, [ids], e, r)
        stream(p, TOOLS, batches(ids), e, r, log, collect=j % 2 == 0)
        k = RNG.randrange(len(ids) + 1)
        cut = p.parse(ids[:k], TOOLS, "cancelled")
        assert_stable(cut["output"], r["output"])
        stream(p, TOOLS, [ids[:k//2], ids[k//2:k]], "cancelled", cut)
        COUNTS["fuzz"] += 1


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--exe", type=Path, default=ROOT/".lake/build/bin/glm53")
    ap.add_argument("--full", action="store_true", help="every short split, more random cases")
    args = ap.parse_args()
    p = Client(args.exe.resolve())
    try:
        envelope(p)
        corpus(p, args.full)
        malformed(p)
        controls(p)
        utf8(p)
        parameters(p)
        generation(p)
        fuzz(p, args.full)
    finally:
        p.close()
    print("GLM-5.3 protocol OK", dict(COUNTS))


if __name__ == "__main__":
    main()
