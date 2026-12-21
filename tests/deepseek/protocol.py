#!/usr/bin/env python3
"""Black-box tests using the native JSONL API, with no model dependencies."""
import argparse
import json
from pathlib import Path
import random
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BINARY = ROOT / ".lake/build/bin/deepseek"
BPE = (ROOT / "data/deepseek-v41.bpe").read_bytes()
SPECIAL = {1: "<｜end▁of▁sentence｜>", 128821: "<think>", 128822: "</think>", 128825: "｜DSML｜"}
EOS, THINK, END_THINK, DSML = SPECIAL
D = SPECIAL[DSML]
OPEN, END = f"<{D} calls>", f"</{D} calls>"
CLOSE, DONE = f"</{D} invoke>", f"</{D} parameter>"


def offset(i):
    return int.from_bytes(BPE[3*i:3*i+3], "little")


def piece(i):
    if i in SPECIAL:
        return SPECIAL[i].encode()
    return BPE[offset(i):offset(i+1)]


SINGLE = {piece(i)[0]: i for i in range(3, 259)}
assert len(SINGLE) == 256


def ordinary(text):
    return [SINGLE[b] for b in text.encode()]


def marked(text):
    """Exercise arbitrary retokenization with one ordinary ID per byte."""
    ids = []
    for n, part in enumerate(text.split(D)):
        if n:
            ids.append(DSML)
        ids.extend(ordinary(part))
    return ids


def invoke(name):
    return f'<{D} invoke name="{name}">'


def parameter(key, flag):
    tail = "" if flag is None else f' string="{flag}"'
    return f'<{D} parameter name="{key}"{tail}>'


def block(*calls):
    return "\n\n" + OPEN + "\n" + "\n".join(calls) + "\n" + END


def call(name, *fields):
    values = [parameter(key, flag) + value + DONE for key, flag, value in fields]
    return invoke(name) + "\n" + "\n".join(values) + "\n" + CLOSE


class Client:
    def __init__(self, binary=BINARY):
        self.process = subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        text=True, encoding="utf-8", bufsize=1)

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, tb):
        self.process.stdin.close()
        assert self.process.wait(timeout=10) == 0

    def send(self, **req):
        self.process.stdin.write(json.dumps(req, ensure_ascii=False) + "\n")
        line = self.process.stdout.readline()
        assert line, ("unexpected EOF", self.process.poll())
        return json.loads(line)

    def __call__(self, **req):
        result = self.send(**req)
        assert "error" not in result, (req, result)
        return result

    def parse(self, text, tools=(), mode="chat", **extra):
        return self(tokens=[*marked(text), EOS], mode=mode, tools=tools, **extra)


def normalize(events):
    """Erase only adjacent packet boundaries. All other metadata stays exact."""
    ret = []
    for e in events:
        same = ret and e["type"] == ret[-1]["type"]
        if same and e["type"] == "text" and e["channel"] == ret[-1]["channel"]:
            ret[-1]["text"] += e["text"]
        elif same and e["type"] == "data" and e["index"] == ret[-1]["index"]:
            ret[-1]["raw"] += e["raw"]
            ret[-1]["arguments"] += e["arguments"]
        else:
            ret.append(e.copy())
    return ret


def consume(events, output):
    text = {"content": "", "reasoning": ""}
    calls = []
    sealed = 0
    for e in events:
        ty = e["type"]
        if ty == "text":
            text[e["channel"]] += e["text"]
        elif ty == "blockClosed":
            assert sealed == 0 and e["count"] == len(calls) and all(c["closed"] for c in calls)
            sealed = e["count"]
        else:
            if ty == "call":
                assert e["index"] == len(calls) and (not calls or calls[-1]["closed"])
                calls.append({**{k: e[k] for k in ("index", "name", "namespace", "qualifiedName",
                                                   "registered", "validName")},
                              "closed": False, "complete": False, "arguments": "", "issues": [],
                              "preview": None})
            assert calls and e["index"] == len(calls)-1 and not calls[-1]["closed"]
            c = calls[-1]
            c["arguments"] += e["arguments"]
            c["issues"] += e.get("issues", [])
            if ty == "parameter":
                assert c["preview"] is None
                c["preview"] = {"key": e["key"], "string": e["string"], "raw": ""}
            elif ty == "data":
                c["preview"]["raw"] += e["raw"]
            elif ty == "endParameter":
                assert e["key"] == c["preview"]["key"]
                c["preview"] = None
            elif ty == "close":
                assert c["preview"] is None
                c.update(closed=True, complete=e["complete"])
                if e["complete"]:
                    assert isinstance(json.loads(c["arguments"]), dict)
            elif ty not in ("call", "duplicate"):
                raise AssertionError(ty)
    assert all(output[key] == t for key, t in text.items())
    assert sealed == output["sealedCount"] and len(calls) == len(output["calls"])
    for i, (c, full) in enumerate(zip(calls, output["calls"])):
        assert all(full[k] == val for k, val in c.items()), (c, full)
        assert full["blockClosed"] == (i < sealed)


def chunks(xs, width, rng):
    if width == 0:
        return [xs]
    parts = [[]]
    i = 0
    while i < len(xs):
        w = width if width > 0 else rng.randrange(1, 16)
        parts.append(xs[i:i+w])
        i += w
    return [*parts, []]


def stream(client, tools, mode, parts, end, collect=True):
    client(op="start", tools=tools, mode=mode, collect=collect)
    events = []
    terminal = None
    for part in parts:
        packet = client(op="feed", tokens=part)
        if terminal:
            assert packet["status"] == terminal and not packet["events"]
        if packet["status"]["terminal"]:
            terminal = packet["status"]
        events += packet["events"]
    if end == "live":
        return events, client(op="snapshot")
    reply = client(op="finish", end=end)
    events.extend(reply.pop("events"))
    if terminal:
        assert terminal == reply["status"]
    for req in ({"op": "feed", "tokens": [67, 1]}, {"op": "finish", "end": "stop"}):
        late = client(**req)
        assert not late["events"] and late["status"] == reply["status"]
        if collect and req["op"] == "finish":
            assert late["output"] == reply["output"]
    return events, reply


def partitions(client, ids, tools, mode, end, rng, widths=(0, 1, -1)):
    y = client(tokens=ids, tools=tools, mode=mode, end=end)
    base = None
    for w in widths:
        keep = w != -1 or end == "live"
        events, got = stream(client, tools, mode, chunks(ids, w, rng), end, keep)
        assert got["status"] == y["status"]
        if keep:
            assert got == y
        else:
            assert "output" not in got
        consume(events, y["output"])
        log = normalize(events)
        if base is not None:
            assert base == log
        base = log
    return y


def test_transport(c):
    assert "error" in c.send(op="feed", tokens=[])
    for table in (["a::b::x"], ["a::x", {"namespace": "a", "name": "x"}],
                  [{"namespace": "Z", "function": {"name": "A::x"}}], [""], ["x", "x"]):
        assert "error" in c.send(op="start", tools=table)
    c(op="start", prompt_tokens=[128803, 128804, THINK])
    c(op="feed", tokens=ordinary("r"))
    for bad in (dict(op="feed", tokens=[-1]), dict(op="start", mode="yes"),
                dict(op="feed", tokens=[1.2]), dict(op="finish", tokens=[]),
                dict(op="start", mode="chat", prompt_tokens=[THINK]), dict(op="bad")):
        assert "error" in c.send(**bad)
    assert c(tokens=ordinary("chat"), prompt_tokens=[END_THINK])["output"]["content"] == "chat"
    for task in [128829, 128830, 128831, 128832, 128836, 128845]:
        out = c(tokens=ordinary("ok") + [EOS], prompt_tokens=[THINK, task])
        assert out["output"]["content"] == "ok" and out["status"]["normalEnd"]
    for prompt in [[], [THINK, 123], [128833], [128804]]:
        assert "error" in c.send(op="start", prompt_tokens=prompt)
    assert c(op="snapshot")["output"]["reasoning"] == "r"
    c(op="feed", tokens=[END_THINK, *ordinary("after"), EOS])
    y = c(op="finish")
    assert y["output"]["reasoning"] == "r" and y["output"]["content"] == "after"
    assert y["status"]["reason"] == "eos"


def test_boundaries(c, rng):
    for s in ("", "\n", "\n\n<", " <\n\n<", "🌏\x00\n", "<｜DSML｜tool_calls>", "a<｜DSML｜ caX",
              "<｜DSML｜ callsX>", "a<<<\n\n\n\n\nb", "x"+END, "hi<|EOT|>"):
        out = c.parse(s)
        assert out["output"]["content"] == s and out["status"]["normalEnd"], out
    fake = "<think>not a control</think>" + block(call("run")) + SPECIAL[EOS]
    assert c(mode="chat", tokens=ordinary(fake)+[EOS])["output"]["content"] == fake
    private = ordinary("</think>") + marked(block(call("run")))
    y = partitions(c, [THINK] + private + [END_THINK, 23166, EOS], ["run"], "thinking", "eof", rng)
    assert not y["output"]["calls"] and y["output"]["content"] == "Hi"
    assert y["output"]["reasoning"] == "</think>" + block(call("run"))
    for seq in (b"\xc0\x80", b"\xed\xa0\x80", b"\xe0\x9f", b"\xf0\x8f", b"\xf4\x90",
                b"\x80", b"\xff", b"\xf5", b"\xe1\x80A"):
        ids = [SINGLE[b] for b in seq]
        y = c(mode="chat", tokens=ordinary("ok") + ids + [EOS])
        assert y["status"]["fault"] == "invalidUtf8" and y["output"]["content"] == "ok"
    for n in (1, 2, 3):
        ids = ordinary("🚀")[:n]
        for end in ([], [EOS]):
            status = c(mode="chat", tokens=ids+end)["status"]
            assert status["fault"] == "incompleteUtf8" and status["heldBytes"] == n
        assert c(tokens=ids+[END_THINK])["status"]["fault"] == "invalidUtf8"
    for i in (0, 2, 128000, 128846, 129279, 129280, 2**80):
        st = c(tokens=[i, 1])["status"]
        assert st["fault"] == "invalidToken" and st["invalidToken"] == i


def test_separation(c):
    # A literal spelling of the reasoning terminator and a real DSML call
    # both occur privately. Only the dedicated terminator opens the reply.
    decoy = block(call("read", ("x", "true", "private")))
    hidden = ordinary("📝</think>") + marked(decoy)
    reasoning = "📝</think>" + decoy
    tools = ["read"]
    for suffix in ([], [EOS], [0, END_THINK], [21716], marked("Hi\n\n<"),
                   marked("Hi" + block(call("read", ("x", "true", "visible")))) + [EOS],
                   marked(OPEN + invoke("read") + parameter("x", "false") + "12")):
        initial = c(op="start", tools=tools, mode="chat")
        for end in ("live", "length", "stop"):
            plain = c(tokens=suffix, mode="chat", tools=tools, end=end)
            assert plain["output"]["reasoning"] == ""
            c(op="start", tools=tools, mode="thinking")
            for i in range(0, len(hidden), 7):
                packet = c(op="feed", tokens=hidden[i:i+7])
                assert all(e["type"] == "text" and e["channel"] == "reasoning"
                           for e in packet["events"])
            assert c(op="snapshot")["output"] == {
                "reasoning": reasoning, "content": "", "calls": [], "sealedCount": 0}
            assert c(op="feed", tokens=[END_THINK]) == initial
            c(op="feed", tokens=suffix)
            if end == "live":
                got = c(op="snapshot")
            else:
                got = c(op="finish", end=end)
                got.pop("events")
            plain["output"]["reasoning"] = reasoning
            assert got == plain == c(tokens=hidden + [END_THINK] + suffix, tools=tools, end=end)
    for tail in ([EOS], [0], [21716], [240], [21716, END_THINK]):
        events, y = stream(c, tools, "thinking", [hidden, tail], "length")
        assert all(e["type"] == "text" and e["channel"] == "reasoning" for e in events)
        assert not y["output"]["calls"] and not y["output"]["content"]
        assert y["status"]["fault"] and y["status"]["terminal"]


def test_fields(c, rng):
    s = '  a"\t\\\x00\n😅\r &amp; <tag> ' + CLOSE + END + "\n" + DONE[:-1]
    big = '  {"nested": [true, null, -0.010e-0001, 1234567890123456789012345, "\\uD83D\\uDE00"]}\t'
    fields = [('x\\"< &a>b', "true", s), ("n", "false", big), ("", "true", ""), ("u", "true", "null")]
    text = "summary\n\n" + block(call("ns::x", *fields), call("x"), call("x", ("a", "false", "42")))
    tools = [{"namespace": {"name": "ns"}, "function": {"name": "x"}}, "x"]
    y = partitions(c, marked(text)+[1, 2], tools, "chat", "cancelled", rng, (0, 1, 2, 7, -1))
    calls = y["output"]["calls"]
    assert y["output"]["content"] == "summary\n\n"
    assert [a["qualifiedName"] for a in calls] == ["ns::x", "x", "x"]
    assert all(a["candidate"] for a in calls)
    assert json.loads(calls[0]["arguments"]) == {fields[0][0]: s, "n": json.loads(big), "": "", "u": "null"}
    assert big in calls[0]["arguments"] and calls[1]["arguments"] == "{}"
    # The spelling of a dedicated control in raw string data is preserved.
    slow = marked(OPEN + invoke("x") + parameter("k", "true"))
    raw = [THINK, END_THINK, *ordinary(DONE)]
    tail = marked(DONE + CLOSE + END) + [EOS]
    y = partitions(c, slow+raw+tail, tools, "chat", "eof", rng)
    assert json.loads(y["output"]["calls"][0]["arguments"]) == {"k": "<think></think>"+DONE}
    # An actual delimiter in the value is structural, regardless of quotation.
    y = c.parse(OPEN + invoke("x") + parameter("k", "true") + "ab" + DONE + "rest" + DONE + CLOSE + END)
    assert y["status"]["fault"] == "invalidTag" and not y["output"]["calls"][0]["closed"]
    # Two originals whose raw DSML representation is identical cannot be distinguished.
    combined = call("x", ("k", "true", "a"+DONE+"\n"+parameter("j", "true")+"b"))
    separated = call("x", ("k", "true", "a"), ("j", "true", "b"))
    assert combined == separated
    y = c.parse(block(combined), tools)
    assert json.loads(y["output"]["calls"][0]["arguments"]) == {"k": "a", "j": "b"}


def test_issues(c, rng):
    schema = {"name": "x", "parameters": {"type": "object", "properties": {
        "q": {"type": "string"}, "n": {"type": "integer"},
        "obj": {"type": "object"}}, "required": ["obj"], "additionalProperties": False}}
    body = block(call("x", ("q", None, "  000"), ("n", None, "  2 "), ("n", "false", "4"),
                      ("other", "true", "hi")),
                 call("x", ("q", "false", "42"), ("n", "true", "002"), ("obj", "false", "{}")),
                 call("ns::x"), call("x::y::z"))
    y = partitions(c, marked(body)+[1], [schema], "chat", "stop", rng)
    a, b, unknown, invalid = y["output"]["calls"]
    assert json.loads(a["arguments"]) == {"q": "  000", "n": 2, "other": "hi"}
    assert [i["type"] for i in a["issues"]] == ["missingFlag", "missingFlag", "duplicate", "unexpected", "missing"]
    assert json.loads(b["arguments"]) == {"q": 42, "n": "002", "obj": {}}
    assert [i["type"] for i in b["issues"]] == ["typeMismatch", "typeMismatch"]
    assert not unknown["registered"] and unknown["issues"][0]["type"] == "unknownTool"
    assert not invalid["validName"] and invalid["issues"][0]["type"] == "invalidName"
    assert all(x["complete"] and not x["candidate"] for x in y["output"]["calls"])
    for bad in ["", "NaN", "01", "1.", "false 1", "[1,]", "1e", "no", '"\\uD800"', '2, "evil": 1', '{"a":}']:
        y = c.parse(block(call("x", ("p", "false", bad)), call("x")), ["x"])
        a, b = y["output"]["calls"]
        assert a["closed"] and not a["complete"] and not a["candidate"]
        assert a["issues"] == [{"key": "p", "type": "invalidJson"}]
        assert b["candidate"] and b["arguments"] == "{}"
    for malformed in [OPEN+END, OPEN+"X", OPEN+invoke("x")+parameter("key", "typo"), OPEN+"<D invoke>"]:
        y = c.parse(malformed, ["x"])
        assert y["status"]["fault"] == "invalidTag", y
    early = block(call("x")) + "!"
    y = c.parse(early, ["x"])
    assert y["status"]["fault"] == "trailingContent" and y["output"]["calls"][0]["complete"]
    assert not y["output"]["calls"][0]["candidate"]


def test_endings(c, rng):
    first = call("x", ("k", "true", "A"))
    second = call("x", ("k", "false", "[1,2]"))
    complete = marked(block(first, second))
    for end in ("live", "stop", "eos", "eof", "cancelled", "length"):
        normal = end in ("stop", "eos")
        y = partitions(c, complete, ["x"], "chat", end, rng)
        status = y["status"]
        assert status["terminal"] == (end != "live") and status["fault"] is None
        assert status["reason"] == (None if end == "live" else end)
        assert status["blockClosed"] and status["normalEnd"] == normal
        for call_result in y["output"]["calls"]:
            assert call_result["complete"] and call_result["clean"]
            assert call_result["candidate"] == normal
        # The first EOS wins, including when more IDs arrive in this same feed.
        halted = partitions(c, complete + [EOS, 2, THINK, 1], ["x"], "chat", end, rng)
        assert halted["status"]["reason"] == "eos"
        assert all(a["candidate"] for a in halted["output"]["calls"])
        for suffix, zone, fault in [
                (ordinary("\n\n<"), "content", None),
                (marked("<" + D + " ca"), "content", "incompleteMarker"),
                (marked(OPEN), "beforeInvoke", "incompleteTool"),
                (marked(OPEN + first), "afterInvoke", "incompleteTool"),
                (marked(OPEN + first + invoke("x")), "inInvoke", "incompleteTool"),
                (marked(OPEN + first + invoke("x") + parameter("k", "true") + "a</"), "inValue",
                 "incompleteTool")]:
            y = partitions(c, suffix, ["x"], "chat", end, rng, (0, -1))
            status = y["status"]
            assert status["zone"] == zone
            assert status["fault"] == (None if end == "live" else fault)
            assert status["normalEnd"] == (normal and fault is None)
            assert not any(a["candidate"] for a in y["output"]["calls"])
            if zone == "inValue":
                assert y["output"]["calls"][1]["preview"]["raw"] == "a"
                assert status["heldAtoms"] == 2
            if fault is None:
                assert y["output"]["content"] == ("" if end == "live" else "\n\n<")
    # A complete first field remains frozen, including during a duplicate.
    h = marked(OPEN + invoke("x") + parameter("q", "true"))
    c(op="start", tools=["x"], mode="chat")
    c(op="feed", tokens=h)

    def get():
        return c(op="snapshot")["output"]["calls"][0]

    # '<' is withheld only until 'B' rules out a parameter terminator.
    for char, expect in zip(" A𝄞<B", [" ", " A", " A𝄞", " A𝄞", " A𝄞<B"]):
        c(op="feed", tokens=ordinary(char))
        assert get()["preview"]["raw"] == expect
    c(op="feed", tokens=marked(DONE + parameter("q", "false") + "999"))
    dup = get()
    assert dup["preview"] is None and dup["arguments"] == '{"q": " A𝄞<B"'
    assert dup["issues"] == [{"type": "duplicate", "key": "q"}]
    c(op="feed", tokens=marked(DONE + CLOSE + END) + [EOS])
    done = get()
    assert done["complete"] and not done["clean"] and not done["candidate"]
    assert json.loads(done["arguments"]) == {"q": " A𝄞<B"}


def test_cutoffs(c, rng, full):
    # Each item is one deliberately chosen semantic boundary. The last JSON
    # field already has valid JSON long before the invocation can be executed.
    pieces = ["答复", "\n\n", OPEN, invoke("x"), parameter("k", "true"), "a💡", DONE,
              CLOSE, invoke("y"), parameter("j", "false"), '[1, {"a": 2}]', DONE, CLOSE, END]
    ids = []
    ranges = []
    for segment in pieces:
        ids += marked(segment)
        ranges.append(len(ids))
    ids.append(EOS)
    cuts = range(len(ids)+1) if full else [0, *ranges, len(ids)]
    for i in cuts:
        y = partitions(c, ids[:i], ["x", "y"], "chat", "length", rng, (0, -1))
        calls = y["output"]["calls"]
        assert len(calls) == int(i >= ranges[3]) + int(i >= ranges[8])
        assert y["status"]["closed"] == int(i >= ranges[7]) + int(i >= ranges[12])
        assert y["output"]["sealedCount"] == (2 if i >= ranges[13] else 0)
        for j, x in enumerate(calls):
            assert x["complete"] == x["closed"] == (i >= ranges[(7, 12)[j]])
            assert x["candidate"] == (i == len(ids))
        if i == ranges[10]:
            assert calls[1]["arguments"] == '{"j": [1, {"a": 2}]'
        if i == ranges[5]:
            assert calls[0]["preview"]["raw"] == "a💡"
    return len(cuts)


def random_words(c, rng, count):
    choices = ["a", "b", "🌍", "\x00", "汉字", "\r\n", '"', "\\", "<", "\n", "\n\n", ">", "</", D,
               " parameterX", " calls", "</abc>", CLOSE, END, " true "]
    for i in range(count):
        raw = "".join(rng.choice(choices) for _ in range(rng.randrange(24)))
        nested = json.dumps({"a": [None, False, 1234, 1e-17, {"v": raw}]}, ensure_ascii=False)
        text = block(call("x", ("raw", "true", raw), ("obj", "false", nested)), call("x"))
        ids = [*ordinary("why"), END_THINK, *ordinary("text\n"), *marked(text), EOS]
        if DONE not in raw:
            y = c(tokens=ids, tools=["x"])
            got = y["output"]["calls"]
            assert len(got) == 2 and all(a["candidate"] for a in got), y
            assert json.loads(got[0]["arguments"]) == {"raw": raw, "obj": json.loads(nested)}
        for _ in range(rng.randrange(4)):
            ids[rng.randrange(len(ids))] = rng.choice([rng.randrange(130000), 128825, 128822, 1, 2])
        stop = rng.choice(["eof", "length", "stop", "cancelled", "live"])
        partitions(c, ids[:rng.randrange(len(ids)+1)], ["x"], "thinking", stop, rng, (0, -1))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--binary", type=Path, default=BINARY)
    args = ap.parse_args()
    rng = random.Random(4177)
    n = 300 if args.full else 25
    with Client(args.binary) as c:
        test_transport(c)
        test_boundaries(c, rng)
        test_separation(c)
        test_fields(c, rng)
        test_issues(c, rng)
        test_endings(c, rng)
        cuts = test_cutoffs(c, rng, args.full)
        random_words(c, rng, n)
    print(f"DeepSeek JSONL OK • {cuts} byte-boundary cutoffs • {n} seeded cases with mutations")


if __name__ == "__main__":
    main()
