"""Compare every vocabulary bit against Lean before each real XGrammar step."""

import json
import sys

import torch
import xgrammar as xgr
from protocol import (
    CLOSE,
    END_KEY,
    END_VALUE,
    KEY,
    OPEN,
    ROOT,
    STOPS,
    VALUE,
    Client,
    call,
    raw,
)

sys.path.insert(0, str(ROOT / "examples/glm53"))
from generate import EXE, VOCAB_SIZE, compiler


def tool(name, *keys):
    params = {
        "type": "object",
        "required": list(keys),
        "additionalProperties": False,
        "properties": {key: {"type": "string"} for key in reversed(keys)},
    }
    return {"type": "function", "function": {"name": name, "parameters": params}}


def compare(p, compiled, tools, stream, name, fields):
    matcher = xgr.GrammarMatcher(compiled)
    mask = xgr.allocate_token_bitmask(1, VOCAB_SIZE)
    p.start(tools)
    for i, token in enumerate(stream):
        prefix = stream[:i]
        expected = p.send({"op": "mask", "tools": tools, "tokens": prefix})["allowed"]
        logits = torch.zeros(1, VOCAB_SIZE)
        if matcher.fill_next_token_bitmask(mask, 0):
            xgr.apply_token_bitmask_inplace(logits, mask, backend="cpu")
        actual = torch.isfinite(logits[0]).nonzero().flatten().tolist()
        if actual != expected:
            raise AssertionError(
                (
                    prefix,
                    "extra",
                    sorted(set(actual) - set(expected))[:10],
                    "missing",
                    sorted(set(expected) - set(actual))[:10],
                )
            )
        assert token in expected and matcher.accept_token(token), (prefix, token)
        p.feed([token])
    assert matcher.is_terminated()
    result = p.finish()
    assert result["status"]["reason"] == STOPS[stream[-1]]
    (c,) = result["output"]["calls"]
    assert c["name"] == name and c["clean"]
    assert list(json.loads(c["arguments"]).items()) == fields


def main():
    torch.set_num_threads(1)
    p = Client(EXE)
    backend = compiler()
    tools = [tool("read", "path"), tool("read_file", 'a"b', "地址"), tool("ping")]
    # Include the boundaries for overlong encodings, surrogates and U+10FFFF.
    text = "\u0800\ud7ff\ue000\U00010000\U0010ffff"
    fields = [('a"b', ""), ("地址", text)]
    cases = [
        (
            [OPEN, 878, KEY, 2343, END_KEY, VALUE, *raw(":</arg_value>"), END_VALUE, CLOSE, 154820],
            "read",
            [("path", ":</arg_value>")],
        ),
        (call("read_file", fields) + [154827], "read_file", fields),
        (call("ping") + [154829], "ping", []),
    ]
    try:
        grammar = p.send({"op": "grammar", "tools": tools})["ebnf"]
        compiled = backend.compile_grammar(grammar)
        for stream, name, args in cases:
            compare(p, compiled, tools, stream, name, args)
    finally:
        p.close()
    print(f"Matched {sum(len(ids) for ids, _, _ in cases)} masks of {VOCAB_SIZE} bits")


if __name__ == "__main__":
    main()
