"""Transport and byte vocabulary shared by the Kimi black-box tests."""
from __future__ import annotations

import base64
import json
import os
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BIN = ROOT / ".lake" / "build" / "bin"
DEFAULTS = (ROOT / "data/tiktoken.model", ROOT / "tiktoken.model",
            Path("/models/target/tiktoken.model"))
VOCAB = Path(os.environ.get("KIMI_VOCAB", next((p for p in DEFAULTS if p.is_file()), DEFAULTS[-1])))
OPEN, CLOSE, SEP, EOM, EOS = 163587, 163588, 163589, 163586, 163585


def corpus(name):
    return json.loads((HERE / (name + ".json")).read_bytes())


def vocab():
    result = []
    with VOCAB.open("rb") as f:
        for line in f:
            b, i = line.split()
            assert int(i) == len(result)
            result.append(base64.b64decode(b, validate=True))
    assert len(result) == 163584
    return result


def check_vocab(ranks):
    raw = subprocess.check_output([BIN / "kimi_test", "--dump"],
                                  env=dict(os.environ, KIMI_VOCAB=str(VOCAB)))
    j = 0
    for i, bs in enumerate(ranks):
        n = int.from_bytes(raw[j:j+2], "little")
        assert n == len(bs) and raw[j+2:j+2+n] == bs, i
        j += 2+n
    assert j == len(raw)
    print(f"OK • {len(ranks)} ordinary ranks • {sum(map(len, ranks))} bytes")


class Client:
    def __init__(self):
        self.p = subprocess.Popen([BIN / "kimi", "--vocab", VOCAB], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, text=True, encoding="utf-8")

    def __enter__(self):
        return self

    def __exit__(self, *ex):
        self.p.stdin.close()
        self.p.stdout.close()
        rc = self.p.wait(timeout=10)
        if ex[0] is None:
            assert rc == 0, rc

    def line(self, line):
        self.p.stdin.write(line + "\n")
        self.p.stdin.flush()
        s = self.p.stdout.readline()
        assert s, f"kimi exited with {self.p.poll()}"
        return json.loads(s)

    def send(self, op="parse", **args):
        q = dict(op=op, **args)
        r = self.line(json.dumps(q, ensure_ascii=False, separators=(",", ":")))
        assert "error" not in r, (q, r)
        return r


def replay(events):
    out = dict(reasoning="", content="", calls=[], sealedCount=0)
    for e in events:
        t = e["type"]
        if t == "text":
            out["reasoning" if e["channel"] == "reasoning" else "content"] += e["text"]
        elif t == "blockClosed":
            assert e["count"] == len(out["calls"])
            assert all(c["closed"] for c in out["calls"])
            out["sealedCount"] = e["count"]
        elif t == "call":
            assert len(out["calls"]) == e["index"]
            assert not out["calls"] or out["calls"][-1]["closed"]
            out["calls"].append(dict(name=e["name"], index=e["index"],
                                     wireIndex=e["wireIndex"], registered=e["registered"],
                                     indexMatches=e["indexMatches"], closed=False,
                                     complete=False, arguments="", problem=None))
        else:
            i = e["index"]
            assert i == len(out["calls"])-1 and t in ("value", "endValue", "data", "close")
            c = out["calls"][i]
            assert not c["closed"]
            c["arguments"] += e["arguments"]
            if t == "value" and e["duplicate"] and c["problem"] is None:
                c["problem"] = {"type": "duplicate", "key": e["key"]}
            if t == "endValue" and not e["valid"] and c["problem"] is None:
                c["problem"] = dict(type="badValue", actual=e["actual"],
                                    valueType=e["valueType"], form=e["form"])
                if "key" in e:
                    c["problem"]["key"] = e["key"]
            if t == "close":
                c["closed"] = True
                assert c["problem"] == e["problem"]
                assert e["complete"] == (c["problem"] is None)
                c["complete"] = e["complete"]
                if c["complete"]:
                    assert isinstance(json.loads(c["arguments"]), dict)
    for c in out["calls"]:
        c["blockClosed"] = c["index"] < out["sealedCount"]
        c["candidate"] = c["complete"] and c["registered"] and c["indexMatches"]
    return out


def normalize(events):
    """Forget only packet breaks within adjacent text or value data."""
    runs = []
    for e in events:
        kind = e["type"]
        fields = {"text": ["text"], "data": ["raw", "arguments"]}.get(kind, [])
        if fields and runs and runs[-1]["type"] == kind and all(
                runs[-1].get(k) == e.get(k) for k in ("channel", "index")):
            for field in fields:
                runs[-1][field] += e[field]
        else:
            runs.append(e.copy())
    return runs


def stream(client, options, chunks, end="eof", collect=True):
    reply = client.send("start", collect=collect, **options)
    log = []
    for ids in chunks:
        reply = client.send("feed", tokens=ids)
        log.extend(reply["events"])
    done = client.send("finish", end=end)
    assert done["events"] == [] and done["status"]["terminal"]
    out = replay(log)
    if collect:
        assert done["output"] == out
    else:
        assert "output" not in done
    return {"output": out, "status": done["status"]}, normalize(log)


def golden(row, data):
    o, status = data["output"], data["status"]
    want = row["expected"]
    assert status["fault"] is None and status["reason"] == "eom" and status["terminal"]
    assert status["messageClosed"] and status["current"] is None
    assert (o["reasoning"], o["content"]) == (want["reasoning"], want["content"])
    assert status["closed"] == o["sealedCount"] == len(o["calls"]) == len(want["calls"])
    for i, (exp, actual) in enumerate(zip(want["calls"], o["calls"])):
        assert actual == dict(**exp, index=i, wireIndex=str(i+1), registered=True,
                              indexMatches=True, complete=True, closed=True,
                              candidate=True, blockClosed=True, problem=None), (row["label"], i)
        assert isinstance(json.loads(actual["arguments"]), dict)
