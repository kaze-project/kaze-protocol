#!/usr/bin/env python3
"""Black-box JSONL checks. Only Python's standard library is required."""
import argparse
import json
import random
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / ".lake/build/bin/glimmer"
if not BINARY.is_file():
    BINARY = ROOT / "bin/glimmer"
FIX = json.loads((ROOT / "tests" / "turns.json").read_text())
CODING = json.loads((ROOT / "tests" / "coding.json").read_text())
BPE = (ROOT / "data" / "glimmer.bpe").read_bytes()
CONTROLS = {"<|start|>": 200022, "<|message|>": 200023, "<|eom|>": 200007,
            "<|eot|>": 200008, "<|end_of_text|>": 200001}
CTRL_RE = re.compile("(" + "|".join(map(re.escape, CONTROLS)) + ")")
M, E, S, T = "<|message|>", "<|eom|>", "<|start|>assistant", "<|eot|>"
BO, BC = "<atem:function_calls>", "</atem:function_calls>"
PC, IC = "</atem:parameter>", "</atem:invoke>"


def offset(i):
    return int.from_bytes(BPE[3*i:3*i+3], "little")


SINGLE = {BPE[offset(i)]: i for i in range(200000) if offset(i+1) == offset(i)+1}
assert len(SINGLE) == 256


def raw(s):
    return [SINGLE[b] for b in s.encode()]


def ids(wire):
    # Deliberately maximally fragmented *valid* tokenization (one ID/byte).
    return [i for p in CTRL_RE.split(wire) for i in ([CONTROLS[p]] if p in CONTROLS else raw(p))]


def tool(name, props=None, **args):
    return {"name": name, "parameters": {"properties": props or {}, **args}}


def call_open(name):
    return f'<atem:invoke name="{name}">'


def field(k):
    return f'<atem:parameter name="{k}">'


def invoke(name, pairs=()):
    return call_open(name) + "".join(field(k) + v + PC for k, v in pairs) + IC


def block(name, pairs=()):
    return f" to={name}{M}{BO}{invoke(name, pairs)}{BC}"


def norm(events):
    out = []
    for event in events:
        e = dict(event)
        if out and e["type"] == out[-1]["type"] == "text" and e["channel"] == out[-1]["channel"]:
            out[-1]["text"] += e["text"]
        elif out and e["type"] == out[-1]["type"] == "data" and e["index"] == out[-1]["index"]:
            out[-1]["raw"] += e["raw"]
            out[-1]["arguments"] += e["arguments"]
        else:
            out.append(e)
    return out


def verify_events(events, result):
    o, s = result["output"], result["status"]
    get = lambda channels: "".join(e["text"] for e in events if e.get("channel") in channels)
    assert get(["reasoning"]) == o["reasoning"]
    assert get(["user", "commentary", "plain"]) == o["content"]
    assert get(["user", "plain"]) == o["answer"]
    assert get(["commentary"]) == o["commentary"]
    starts = [e for e in events if e["type"] == "call"]
    closes = [e for e in events if e["type"] == "close"]
    seals = [e["count"] for e in events if e["type"] == "blockClosed"]
    assert s["terminal"]
    assert s["closed"] == len(closes)
    assert o["sealedCount"] == (seals[-1] if seals else 0)
    assert len(starts) == len(o["calls"])
    assert s["current"] == (len(closes) if len(starts) > len(closes) else None)
    for i, c in enumerate(o["calls"]):
        assert c["index"] == starts[i]["index"] == i
        assert c["name"] == starts[i]["name"]
        assert c["arguments"] == "".join(e["arguments"] for e in events if e.get("index") == i)
        assert c["complete"] == (i < len(closes))
        assert c["blockClosed"] == (i < o["sealedCount"])
        if c["complete"]:
            assert c["preview"] is None
            assert isinstance(json.loads(c["arguments"]), dict)
        else:
            assert not c["clean"]


class Client:
    count = 0

    def __init__(self, binary):
        self.p = subprocess.Popen([binary, "--vocab", ROOT / "data" / "glimmer.bpe"],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def send(self, expect_error=False, ensure_ascii=False, **kw):
        return self.line(json.dumps(kw, ensure_ascii=ensure_ascii).encode(), expect_error)

    def line(self, request, expect_error=False):
        self.count += 1
        self.p.stdin.write(request + b"\n")
        self.p.stdin.flush()
        line = self.p.stdout.readline()
        assert line, (request, self.p.poll())
        r = json.loads(line)
        assert ("error" in r) == expect_error, (request, r)
        return r

    def close(self):
        self.p.stdin.close()
        assert self.p.wait(10) == 0

    def batch(self, xs, tools=(), end="eof"):
        return self.send(tokens=xs, tools=tools, end=end)

    def wire(self, s, tools=(), end="eof"):
        return self.batch(ids(s), tools, end)

    def stream(self, chunks, tools=(), end="eof", collect=True):
        self.send(op="start", tools=tools, collect=collect)
        events = []
        for xs in chunks:
            events.extend(self.send(op="feed", tokens=xs)["events"])
        result = self.send(op="finish", end=end)
        events.extend(result.pop("events"))
        if collect:
            verify_events(events, result)
        else:
            assert "output" not in result
        return result, norm(events)


def check_turns(c, exhaustive):
    rng = random.Random(855)
    count = 0
    for case in FIX["cases"]:
        xs, tools = case["tokens"], FIX["tools"]
        ref = c.batch(xs, tools)
        o, expected = ref["output"], case["expected"]
        assert o["reasoning"] == expected["reasoning"] and o["content"] == expected["content"]
        assert [dict(name=x["name"], arguments=json.loads(x["arguments"])) for x in o["calls"]] == expected["calls"]
        assert all(x["clean"] and x["complete"] for x in o["calls"])
        assert ref["status"]["reason"] == "eot" and ref["status"]["fault"] is None
        assert c.batch(ids(case["wire"]), tools) == ref  # all bytes split
        full, events = c.stream([xs], tools)
        assert full == ref
        for size in [1, 2, 3, 7, 32, 128]:
            parts = [xs[i:i+size] for i in range(0, len(xs), size)]
            assert c.stream(parts, tools) == (ref, events)
            lean, es = c.stream(parts, tools, collect=False)
            assert lean["status"] == ref["status"] and es == events
        for i in range(len(xs)+1):
            assert c.stream([xs[:i], [], xs[i:]], tools) == (ref, events)
            ends = ["length", "eof", "stop", "cancelled"]
            for end in (ends if exhaustive else [ends[i % 4]]):
                j = rng.randrange(i+1)
                pre = c.batch(xs[:i], tools, end)
                out, partial_events = c.stream([[], xs[:j], xs[j:i]], tools, end)
                assert out == pre, (i, end, out, pre)
                for call in pre["output"]["calls"]:
                    whole = o["calls"][call["index"]]
                    assert whole["arguments"].startswith(call["arguments"])
                    if call["complete"]:
                        assert call["arguments"] == whole["arguments"]
                if exhaustive:
                    assert c.stream([xs[:i]], tools, end) == (pre, partial_events)
                count += 1
    print(f"Template continuations, every two-way split, every cutoff ({count} ending checks)")


def check_coding(c, exhaustive):
    rng = random.Random(905)
    total = 0
    tools = CODING["tools"]
    for case in CODING["cases"]:
        xs, expected = case["tokens"], case["expected"]
        total += len(xs)
        result = c.batch(xs, tools)
        o = result["output"]
        assert not result["status"]["fault"] and result["status"]["reason"] == "eot"
        assert o["reasoning"] == expected["reasoning"] and o["content"] == expected["content"]
        assert all(x["clean"] for x in o["calls"])
        got = [dict(name=x["name"], arguments=json.loads(x["arguments"])) for x in o["calls"]]
        assert got == expected["calls"]
        size = 1 if exhaustive else 11
        full, log = c.stream([xs[i:i+size] for i in range(0, len(xs), size)], tools)
        assert full == result
        assert c.stream([xs], tools) == (result, log)
        for _ in range(32 if exhaustive else 3):
            cut = rng.randrange(len(xs)+1)
            end = rng.choice(["eof", "length", "cancelled", "stop"])
            i = rng.randrange(cut+1)
            j = rng.randrange(i, cut+1)
            short = c.batch(xs[:cut], tools, end)
            assert c.stream([xs[:i], xs[i:j], xs[j:cut]], tools, end)[0] == short
    print(f"Long source-code and nested tool inputs ({total} tokens)")


def check_boundaries(c):
    odd = json.loads((ROOT / "tests" / "boundaries.json").read_text())
    for case in odd["cases"]:
        xs, expect = case["tokens"], case["expected"]
        c.send(op="start", tools=odd["tools"])
        live = c.send(op="feed", tokens=xs)
        status = live["status"]
        assert status["terminal"] == (xs[-1] == 200008)
        assert status["fault"] is None and status["heldChars"] == status["heldBytes"] == 0
        events = live["events"]
        content = "".join(e["text"] for e in events if e.get("channel") != "reasoning")
        private = "".join(e["text"] for e in events if e.get("channel") == "reasoning")
        assert content == expect["content"] and private == expect["reasoning"]
        assert c.send(op="finish")["events"] == []
        for end in ["eof", "length", "eot", "eos", "stop", "cancelled"]:
            got, more = c.stream([[x] for x in xs], odd["tools"], end)
            assert got == c.batch(xs, odd["tools"], end) and more == norm(events)
            assert got["status"]["reason"] == ("eot" if xs[-1] == 200008 else end)
    count = 0
    for data in [FIX, CODING]:
        for case in data["cases"]:
            xs = case["tokens"]
            sent = 0
            events = []
            c.send(op="start", tools=data["tools"], collect=False)
            for end, token in enumerate(xs, 1):
                if token not in [200007, 200008]:
                    continue
                live = c.send(op="feed", tokens=xs[sent:end])
                sent = end
                events.extend(live["events"])
                status = live["status"]
                assert not status["fault"] and status["current"] is None
                assert status["terminal"] == (token == 200008)
                assert status["heldChars"] == status["heldBytes"] == 0
                cut = c.batch(xs[:end], data["tools"], "cancelled")
                verify_events(events, cut)
                assert cut["output"]["sealedCount"] == status["closed"]
                count += 1
    print(f"Three boundary continuations, {count} message ends with all preceding results live")


def check_routing(c):
    def check(w, think, visible, r="eot"):
        res = c.wire(w)
        o, s = res["output"], res["status"]
        assert o["reasoning"] == think and o["content"] == visible, (w, res)
        assert s["fault"] is None and s["reason"] == r, (w, res)
        return o

    check(f" to=self{M}private{E}{S} to=commentary{M}update{E}{S} to=user{M}reply{T}",
          "private", "updatereply")
    check(f"{M}first{M}second{S} to=developer{M}hidden{E}{S} to=user{M}ok{T}", "firstsecond", "ok")
    check(f"{S} to=self{M}a to=user later, to=tto=commentary{M}Uto=user{M}V{T}", "a to=user later, to=t", "UV")
    check(f"{M}🤖\n{E}{T}leaked{M}no{T}", "🤖\n", "")
    check(f" to=user{M}auto to=x{T}no", "", "auto to=x")
    check(f" to=user{M}a to={M}b{T}", "b", "a to=")
    check(f" to=self{M}a to=x", "a to=x", "", "eof")
    check("plain answer", "", "plain answer", "eof")
    check(f" to=user{M}{BO}{invoke('shell')}{BC}<|end_of_text|>junk", "", BO + invoke('shell') + BC, "eos")
    check(f" to=self{M}plan {BO}{invoke('x')}{BC}{T}", "plan " + BO + invoke('x') + BC, "")
    for h in [" t", " to", " to=", " to=self", S, f"{S} to=commenta"]:
        result = c.wire(h, end="length")
        assert not result["output"]["content"] and result["status"]["fault"] == "incompleteHeader"
    for h in [" garbage", "<|start|>user", " to=this has spaces", " to="]:
        result = c.wire(h + M + "hidden" + T)
        assert not result["output"]["content"] and result["status"]["fault"] == "invalidHeader"
    actual = f"literal {M} {E} <|start|> {T} <|end_of_text|>"
    out = c.batch(ids(" to=user" + M) + raw(actual) + [200008])
    assert out["output"]["content"] == actual
    print("Routing, inline recovery, overlapping candidates, literal controls, private segments")


def check_bytes(c):
    head = ids(" to=user" + M)
    for text in ["\x00", "é", "界", "🌌", "\u007f\u0080\u07ff\u0800\ud7ff\ue000\uffff\U00010000\U0010ffff"]:
        xs = head + raw(text) + [200008]
        result, _ = c.stream([[i] for i in xs])
        assert result["output"]["content"] == text and result["status"]["fault"] is None
    for n in range(1, 4):
        result = c.batch(head + raw("🌌")[:n], end="length")
        assert result["status"]["fault"] == "incompleteUtf8"
        assert result["status"]["heldBytes"] == n and result["output"]["content"] == ""
    for bs in [b"\xff", b"\x80", b"\xc0\x80", b"\xe0\x80\x80", b"\xf4\x90\x80\x80",
               b"\xed\xa0\x80", b"\xc2a", b"\xf0\x8f", b"\xf8"]:
        r = c.batch(head + [SINGLE[b] for b in bs] + raw("not visible") + [200008])
        assert r["status"]["fault"] == "invalidUtf8" and not r["output"]["content"]
    for invalid in [200000, 200018, 200092, 202047, 202048, 4294967295, 10**40]:
        r = c.batch(head + [invalid] + raw("junk") + [200008])
        assert r["status"]["invalidToken"] == invalid
        assert r["status"]["fault"] == "invalidToken" and not r["output"]["content"]
    print("UTF-8 boundaries, invalid scalars, incomplete byte sequences and invalid IDs")


def check_calls(c):
    tools = [tool("shell", {"command": {"type": "string"}, "n": {"type": "integer"}},
                  required=["command"]), tool("repo.read"), tool("get"),
             tool("x"), tool("x.a"), tool("y"), tool("y.y")]
    names = ["shell.shell", "shell.command", "shell.", "repo.read", "other.get", "x.z", "x.x", "x.a", "y.y", ".get"]
    normal = ["shell", "shell", "shell", "repo.read", "other.get", "x.z", "x", "x.a", "y.y", ".get"]
    w = " to=tool" + M + BO + "".join(invoke(s) for s in names) + BC + T
    r = c.wire(w, tools)
    assert [a["name"] for a in r["output"]["calls"]] == normal
    assert [a["clean"] for a in r["output"]["calls"]] == [False,False,False,True,False,False,True,True,True,False]
    head = " to=shell" + M + BO + call_open("shell") + field("command")
    payload = '  echo "hi"\n\\\t\x00<atem:parameter name="value">' + BC + "</atem:invok\n\n"
    s = head + payload + PC + field("n") + "42" + PC + field("command") + "bad" + PC + IC + BC
    r = c.wire(s, tools)
    call = r["output"]["calls"][0]
    assert json.loads(call["arguments"]) == {"command": payload, "n": 42}
    assert call["issues"] == [{"type":"duplicate","key":"command"}]
    assert call["complete"] and call["blockClosed"] and not call["clean"]
    s = head + "abc\n\n" + IC + invoke("get", [("a", "1.0")]) + BC + E + S + " to=user" + M + "ok" + T
    r = c.wire(s, tools)
    assert r["output"]["content"] == "ok"
    first, second = r["output"]["calls"]
    assert json.loads(first["arguments"]) == {"command": "abc\n"}
    assert first["issues"] == [{"type":"recovered","key":"command"}]
    assert second["arguments"] == '{"a": 1.0}' and not second["aligned"]
    assert all(q["complete"] for q in r["output"]["calls"])
    assert c.stream([[i] for i in ids(s)], tools)[0] == r
    s = f" to=self{M}plan. to=get{M}{BO}\n<atem:invoke name=get>\t<atem:parameter name='k'>[1,2]\n{IC}{BC}{T}"
    r = c.wire(s, tools)
    assert r["output"]["reasoning"] == "plan. "
    assert json.loads(r["output"]["calls"][0]["arguments"]) == {"k":[1,2]}
    for bad in ["garbage", BO + BC, BO + "<wrong>", BO + call_open("shell") + "<bad>"]:
        r = c.wire(" to=shell" + M + bad + "leak" + T, tools)
        assert r["status"]["fault"] == "invalidTag" and r["output"]["content"] == ""
    escaped = "项目 &amp;lt; &amp; &#39; &quot; &lt; &gt; 🐈"
    key = "项目 &lt; & ' \" < > 🐈"
    text = block("get", [(escaped, "  1.0"), ("", "false"), ("&amp;quot;", "true")])
    schema = [tool("get", {key:{"type":"string"}, "":{}, "&quot;":{}}, required=[key])]
    recovered = c.wire(text+T, schema)["output"]["calls"][0]
    assert recovered["clean"] and json.loads(recovered["arguments"]) == {key:"  1.0","":False,"&quot;":True}
    base = block("get") + E + S + head + "ls"
    for tail, closed, fault in [("", False, "incompleteTool"), (PC, False, "incompleteTool"),
                                 (PC + IC, True, "incompleteTool"), (PC + IC + BC, True, None),
                                 (PC + IC + "<oops>", True, "invalidTag"),
                                 (T, False, "incompleteTool"), (E, False, "interruptedTool")]:
        r = c.wire(base + tail, tools, end="cancelled")
        x,y = r["output"]["calls"]
        assert x["complete"] and x["blockClosed"] and x["clean"]
        assert y["complete"] == closed and y["blockClosed"] == (fault is None)
        assert r["status"]["fault"] == fault
    print("Parallel calls, aliases, repeats, missing parameter closes, truncated and broken blocks")

def check_types(c):
    string = {"type":"string"}
    integer = {"type":"integer"}
    nullable = {"anyOf":[string,{"type":"null"}]}
    cases = [
        (string, "1.10", "1.10"), (string, " 25 ", " 25 "), (string, "", ""),
        (nullable, "1984", "1984"), (nullable, '{"v":1}', '{"v":1}'),
        (nullable, '"q"', '"q"'), (nullable, " null ", None),
        ({"oneOf":[string, {"type":"null"}]}, "true", "true"),
        ({"type":["string","null"]}, "1984", "1984"),
        ({"enum":["1.10","2.0"]}, "1.10", "1.10"), ({"const":"1.10"}, "1.10", "1.10"),
        ({"$ref":"#/$defs/S"}, "1984", "1984"),
        ({"allOf":[{"$ref":"#/$defs/S"},{"description":"note"}]}, "1.10", "1.10"),
        ({"allOf":[nullable,string]}, "null", "null"),
        ({"anyOf":[integer,string]}, "1.10", "1.10"),
        ({"type":["number","string"]}, "true", "true"),
        ({"anyOf":[integer,string]}, "25", 25), ({"type":["number","string"]}, "25", 25),
        ({"enum":[1,"a"]}, "1", 1), ({"type":["number","string"],"enum":[1,"x"]}, "1", 1),
        ({"allOf":[{"type":["integer","string"]},{"type":["number","string"]}]}, "5", 5),
        (integer, "1.10", 1.1), ({"description":"untyped"}, "25", 25),
        ({"anyOf":[string,{}]}, '"q"', "q"), ({"type":"integer","enum":["1"]}, "1", 1),
        ({"$ref":"#/$defs/A~1B~0C"}, "3", "3"), ({"$ref":"#/$defs/loop"}, "false", False),
        ({"type":"string","nullable":True}, "null", None), ({"type":["array","string"]}, "[1]", [1])
    ]
    for schema, value, expected in cases:
        tools = [tool("f", {"v":schema}, additionalProperties=schema,
                      **{"$defs":{"S":string, "A/B~C":string, "loop":{"$ref":"#/$defs/loop"}}})]
        r = c.wire(block("f", [("v",value),("other",value)])+T, tools)
        call = r["output"]["calls"][0]
        assert json.loads(call["arguments"]) == {"v":expected, "other":expected}, (schema, value, r)
    rng = random.Random(1746)
    vals = [None, True, False, -1234, 123.0, 1.7e-83, "你好🌌", {}, [], "\r\n\b\t\x00\x1f", "漢字"]
    for _ in range(80):
        vals.append({str(i): rng.choice(vals[:19]) for i in range(4)})
    raw_json = [json.dumps(x, ensure_ascii=False, indent=1) for x in vals]
    raw_json += ['"\\uD83D\\uDE00"', "-0", " 0.300e+2\r\n", " -200.0001E-2 "]
    invalid = ["", " ", "truee", " t r u e", "null,", "01", "-", "+1", "0x12", "-01", "4.", "1E",
               "1e +2", "1.1.0", "[01]", "[0,]", "[,]", "[ 1, , 2 ]", "{", "{'k':1}", '{"a" 1}',
               "{,}", '{"x": null,}', '"text', '"a\nb"', '"\\x01"', '"\\uDA00"', '"\\uDC00"', "NaN"]
    pairs = [(str(i), s) for i,s in enumerate(raw_json + invalid)]
    x = c.wire(block("f", pairs))["output"]["calls"][0]
    got = json.loads(x["arguments"])
    assert list(got) == [k for k,_ in pairs]
    for i, text in enumerate(raw_json + invalid):
        expected = json.loads(text) if i < len(raw_json) else text
        assert got[str(i)] == expected, (text, got[str(i)], expected)
    print(f"{len(cases)} schema cases and {len(pairs)} JSON, Unicode escape and raw spelling cases")


def check_progress(c):
    tools = [tool("shell", {"command":{"type":"string"}, "timeout":{"type":"integer"}})]
    c.send(op="start", tools=tools)
    feed = lambda s: c.send(op="feed", tokens=ids(s))
    assert feed(" to=shell" + M + BO)["events"] == []
    assert feed(call_open("shell"))["events"][0]["name"] == "shell"
    ev = feed(field("command") + 'ls "a')["events"]
    assert "".join(e["arguments"] for e in ev) == '{"command": "ls \\"a'
    assert ev[-1]["raw"] == 'ls "a'
    r = feed(' b"</atem:para')
    assert r["events"][0]["raw"] == ' b"' and r["status"]["heldChars"] == len("</atem:para")
    ev = feed("meter>" + field("timeout") + "3")["events"]
    assert ev[-1]["raw"] == "3" and ev[-1]["arguments"] == ""
    assert feed("0"+PC)["events"][-1]["arguments"] == "30"
    assert feed(IC)["status"]["closed"] == 1
    assert feed(BC)["events"] == [{"type":"blockClosed","count":1}]
    result = c.send(op="finish", end="stop")
    assert json.loads(result["output"]["calls"][0]["arguments"]) == {"command":'ls "a b"',"timeout":30}
    assert feed("late junk"+T)["events"] == []
    assert c.send(op="finish",end="length") == result
    c.send(op="start")
    assert feed(" to=user"+M+"Hel")["events"][0]["text"] == "Hel"
    c.send(expect_error=True,op="feed",tokens=[-2])
    c.send(expect_error=True,op="start",tools=tools+tools)
    assert feed("lo to=xyz")["events"][0]["text"] == "lo "
    final = c.send(op="finish",end="length")
    assert final["output"]["answer"] == "Hello to=xyz"
    # A value may become unambiguously a string before its closing tag.
    c.send(op="start", tools=tools)
    feed(" to=shell" + M + BO + call_open("shell") + field("timeout"))
    watched = feed("  -30")["events"]
    assert watched == [{"type":"data", "index":0, "raw":"  -30", "arguments":""}]
    committed = feed("s")["events"]
    assert [e["type"] for e in committed] == ["commitString","data"]
    assert "".join(e["arguments"] for e in committed) == '"  -30s'
    assert feed(" more")["events"][0]["arguments"] == " more"
    feed(PC + IC + BC + T)
    result = c.send(op="finish")
    call = result["output"]["calls"][0]
    assert json.loads(call["arguments"]) == {"timeout":"  -30s more"}
    assert call["issues"] == [{"type":"typeMismatch","key":"timeout"}]
    print("Live deltas, early string commitment, deadline cuts, terminal feeds, transport errors")


def check_mixed_commit(c):
    # First character at which no other admitted type can ever match.
    scenarios = [
        ("null", '  {"x": [1, true]}', 2),
        ("null", "nux", 2),
        ("null", " null  ", None),
        ("array", " [1, 2] ", None),
        ("array", "false", 0),
        ("object", '{"x": [1, true]}', None),
        ("integer", "-38", None),
        ("integer", "3.5", 1),
        ("integer", "3e2", 1),
        ("number", "3.5", None),
        ("number", "3e2", None),
        ("number", "3e+2x", 4),
        ("boolean", "true", None),
        ("boolean", '  "true"', 2),
        ("boolean", "false 1", 6),
    ]
    for alt, value, when in scenarios:
        tools = [tool("f", {"v": {"type": ["string", alt]}})]
        c.send(op="start", tools=tools)
        head = f" to=f{M}{BO}{call_open('f')}{field('v')}"
        first = c.send(op="feed", tokens=ids(head))["events"]
        assert first[-1]["streamString"] is False
        seen = ""
        for i, char in enumerate(value):
            part = c.send(op="feed", tokens=ids(char))["events"]
            assert part[-1]["type"] == "data" and part[-1]["raw"] == char
            if when == i:
                assert [x["type"] for x in part] == ["commitString", "data"]
            else:
                assert len(part) == 1
            seen += "".join(x["arguments"] for x in part)
            expected = "" if when is None or i < when else json.dumps(value[:i+1])[:-1]
            assert seen == expected, (alt, value, i, seen, expected)
        final = PC + IC + BC + T
        c.send(op="feed", tokens=ids(final))
        result = c.send(op="finish")
        result.pop("events")
        assert result == c.wire(head + value + final, tools)
        call = result["output"]["calls"][0]
        expected = json.loads(value) if when is None else value
        assert call["clean"] and json.loads(call["arguments"]) == {"v": expected}
    print(f"{len(scenarios)} early or deferred string decisions for mixed schemas")


def check_transport(c):
    # The CLI accepts both UTF-8 and UTF-16 surrogate pairs escaped by clients.
    key = '😅/表\t\n\\\b\f\x00'
    value = '  0003 '
    registry = [tool("echo", {key: {"type": "string"}}, required=[key])]
    xs = ids(block("echo", [(key, value)]) + T)
    wide = c.send(tokens=xs, tools=registry, ensure_ascii=True)
    assert wide == c.batch(xs, registry)
    call = wide["output"]["calls"][0]
    assert call["clean"] and json.loads(call["arguments"]) == {key: value}
    c.send(op="start")
    c.send(op="feed", tokens=ids(f" to=user{M}a"))
    # A nested batch request and invalid envelopes leave the stream intact.
    assert c.batch(xs, registry) == wide
    for bad in [b'{', b'{"op":"feed","tokens":[123,]}', b'{"tokens":[1.2]}',
                b'{"op":"feed","tokens":[true]}', b'{"tokens":"text"}',
                b'{"op":"finish","end":"unknown"}', b'{"op":"finish","tokens":[]}',
                b'{"op":"start","tools":[{"name":"\\ud83d"}]}',
                b'{"op":"start","tools":[{"name":"\\udf00"}]}']:
        c.line(bad, expect_error=True)
    c.send(op="feed", tokens=ids("b"))
    assert c.send(op="finish")["output"]["content"] == "ab"
    print("Escaped Unicode in schemas, invalid request envelopes and stream isolation")


def check_fuzz(c, n):
    rng = random.Random(730201)
    alphabet = [*CONTROLS, M, " to=", "self", " to=user", "to=f", " to=commentary", S, " ", "x", "😀",
                "to=", "t", "o=t", "\n", BO, BC, IC, PC, field("a"), call_open("f"), "</atem:invok", "🎯\r\n"]
    tools = [tool("f",{"a":{"type":"string"}})]
    for _ in range(n):
        prefix = rng.choice(["", f" to=self{M}", f" to=user{M}", f" to=f{M}{BO}{call_open('f')}{field('a')}"])
        xs = ids(prefix + "".join(rng.choices(alphabet, k=rng.randrange(30))))
        for j in range(rng.randrange(5)):
            xs.insert(rng.randrange(len(xs)+1), rng.randrange(205000))
        end = rng.choice(["eof","stop","cancelled","length"])
        r = c.batch(xs, tools, end)
        cuts = sorted([0, len(xs), *(rng.randrange(len(xs)+1) for _ in range(rng.randrange(10)))])
        pieces = [xs[l:h] for l,h in zip(cuts, cuts[1:])]
        stream, log = c.stream(pieces, tools, end)
        assert stream == r, (xs, stream, r)
        assert c.stream([xs], tools, end) == (r, log)
    print(f"{n} deterministic malformed and mixed token fuzz cases")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", type=Path, default=BINARY)
    ap.add_argument("--full", action="store_true")
    args = ap.parse_args()
    c = Client(args.binary)
    try:
        check_turns(c, args.full)
        check_coding(c, args.full)
        check_boundaries(c)
        check_routing(c)
        check_bytes(c)
        check_calls(c)
        check_types(c)
        check_progress(c)
        check_mixed_commit(c)
        check_transport(c)
        check_fuzz(c, 2000 if args.full else 200)
    finally:
        c.close()
    print(f"OK, {c.count} JSONL requests")


if __name__ == "__main__":
    main()
