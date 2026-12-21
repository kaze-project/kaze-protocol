#!/usr/bin/env python3
"""Generate or verify V4.1 continuations with both official renderers.

This is offline. Only local tokenizer/protocol files and the two packages
in tests/requirements.txt are used. No inference or model downloads.
"""
import argparse
from copy import deepcopy
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import subprocess
import sys

from jinja2.sandbox import ImmutableSandboxedEnvironment
from tokenizers import Tokenizer

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.dont_write_bytecode = True
sys.path.insert(1, str(HERE.parent))
import template_cases as authored  # shared dialogue and patch data, not a parser


def load_reference(model):
    spec = spec_from_file_location("official_encoding", model / "encoding/encoding.py")
    enc = module_from_spec(spec)
    spec.loader.exec_module(enc)
    env = ImmutableSandboxedEnvironment(trim_blocks=True, lstrip_blocks=True)
    env.filters["tojson"] = lambda value, **kw: json.dumps(value, ensure_ascii=False, **kw)

    def fail(msg):
        raise ValueError(msg)

    env.globals["raise_exception"] = fail
    compiled = env.from_string((model / "chat_template.jinja").read_text())
    tok = Tokenizer.from_file(str(model / "tokenizer.json"))
    return enc, compiled, tok


def tool_set():
    ops, *rest = deepcopy(authored.TOOLS)
    for t in ops["tools"]:
        t["namespace"] = {"name": "repo", "description": "Repository operations."}
    lookup = authored.tool("lookup", {"q": authored.STR}, ["q"])
    return [*ops["tools"], *rest, lookup, {**lookup, "namespace": "search"},
            {"type": "function", "function": {**lookup["function"], "namespace": "files"}}]


def chat(coding):
    msgs = list(authored.coding_dialogue() if coding else authored.dialogue())
    for m in msgs:
        for tc in m.get("tool_calls", []):
            fn = tc["function"]
            if fn["name"].startswith("repo."):
                tc["namespace"] = "repo"
                fn["name"] = fn["name"][5:]
    if not coding:
        msgs += [
            {"role": "system", "content": "打包前再核对三个来源。"},
            authored.assistant("Compare namespaces.", "一次查询三个来源。\n\n",
                authored.invoke(10, "lookup", q=""),
                {**authored.invoke(11, "lookup", q="null"), "namespace": "search"},
                authored.invoke(12, "files::lookup", q="000123")),
            authored.result(12, "ok"), authored.result(11, "ok"), authored.result(10, "ok"),
            authored.assistant("", "收到三个结果。\n<"),
        ]
    msgs[0]["tools"] = tool_set()
    return msgs


def available(history):
    return [t for msg in history for t in msg.get("tools", [])]


def expected(m, mode, engine):
    calls = []
    for tc in m.get("tool_calls", []):
        f = tc["function"]
        ns = tc.get("namespace", f.get("namespace"))
        name = f["name"]
        if "::" in name:
            ns, name = name.split("::")
        original = args = f["arguments"]
        if engine == "encoding":
            for _ in range(2):
                if not isinstance(args, str):
                    break
                try:
                    args = json.loads(args)
                except ValueError:
                    break
        if not isinstance(args, dict):
            args = {"arguments": original}
        calls.append({"name": name, "namespace": ns, "arguments": args})
    return {"reasoning": (m.get("reasoning_content") or "") if mode == "thinking" else "",
            "content": m.get("content") or "", "calls": calls}


def render(rows, mode, engine, refs):
    enc, compiled, tok = refs

    def fmt(messages, prompt):
        if engine == "encoding":
            return enc.encode_messages(deepcopy(messages), thinking_mode=mode)
        return compiled.render(messages=messages, add_generation_prompt=prompt, thinking_mode=mode)

    for n, m in enumerate(rows):
        if m["role"] != "assistant":
            continue
        history = rows[:n]
        prompt, whole = fmt(history, True), fmt(rows[:n+1], False)
        assert whole.startswith(prompt)
        wire = whole[len(prompt):]
        pre, full = (tok.encode(text, add_special_tokens=False).ids for text in (prompt, whole))
        assert full[:len(pre)] == pre
        ids = full[len(pre):]
        assert tok.decode(ids, skip_special_tokens=False) == wire
        # Auxiliary tasks such as a one-token "action" do not generate reasoning.
        actual_mode = "chat" if history[-1].get("task") else mode
        if not history[-1].get("task"):
            assert pre[-1] == (128821 if mode == "thinking" else 128822)
        want = expected(m, actual_mode, engine)
        oracle = enc.parse_message_from_completion_text(wire, actual_mode)
        assert (oracle["content"], oracle["reasoning_content"]) == (want["content"], want["reasoning"])
        assert len(want["calls"]) == len(oracle["tool_calls"])
        for call, reference in zip(want["calls"], oracle["tool_calls"]):
            assert call == {"name": reference["function"]["name"], "namespace": reference.get("namespace"),
                            "arguments": json.loads(reference["function"]["arguments"])}
        yield {"history": n, "mode": actual_mode, "promptLast": pre[-1],
               "wire": wire, "tokens": ids, "expected": want}


def supplied(model):
    for path in sorted((model / "encoding/tests").glob("test_input_*.json")):
        obj = json.loads(path.read_text())
        messages = obj if isinstance(obj, list) else obj["messages"]
        if isinstance(obj, dict) and obj.get("tools"):
            messages[0]["tools"] = obj["tools"]
        if not any(m["role"] == "assistant" for m in messages):
            messages.append(authored.assistant("Inspect both images.", "两张图已收到。"))
        yield messages
    for task in ["action", "query", "authority", "domain", "title", "read_url"]:
        yield [{"role": "user", "task": task, "content": "Describe the repository."},
               authored.assistant("Omitted by the task template", "Repository")]
    # The chat template wraps JSON-string arguments, encoding.py decodes
    # them up to twice. Use both to catch accidental unwrapping in the parser.
    schema = authored.tool("test", {"x": authored.INT, "arguments": authored.STR})
    for value in ['{"x": 7}', '"{\\"x\\": 7}"', 'unstructured', 42]:
        yield [{"role": "system", "content": "", "tools": [schema]},
               {"role": "user", "content": "Test"},
               authored.assistant("", "", {"type": "function", "function":
                   {"name": "test", "arguments": value}})]


def compare(binary, turns):
    requests = [json.dumps({"tokens": c["tokens"], "prompt_tokens": [c["promptLast"]],
                            "mode": c["mode"], "tools": ts})
                for ts, c in turns]
    lines = subprocess.check_output([binary], input="\n".join(requests) + "\n", text=True).splitlines()
    assert len(lines) == len(turns)
    for (_, case), line in zip(turns, lines):
        reply = json.loads(line)
        assert "error" not in reply, reply
        assert reply["status"]["fault"] is None and reply["status"]["reason"] == "eos"
        out = reply["output"]
        got = {"reasoning": out["reasoning"], "content": out["content"], "calls": [
            {"name": c["name"], "namespace": c["namespace"], "arguments": json.loads(c["arguments"])}
            for c in out["calls"]]}
        assert got == case["expected"], (got, case["expected"])
        assert all(c["complete"] and c["registered"] and c["blockClosed"] for c in out["calls"])
    print(f"Official renderers and Lean agree on {len(turns)} continuations")


def compare_vocab(tok, binary):
    """Exercise every official ID. Incomplete byte pieces also get live checks."""
    from protocol import Client, EOS, END_THINK, THINK, DSML, SINGLE, SPECIAL, piece

    def verify_text(c, batch):
        if not batch:
            return
        # None of the entries has control identity. Even control lookalikes
        # and role markers in the decoded text remain plain content.
        expected = tok.decode(batch, skip_special_tokens=False)
        result = c(tokens=batch + [EOS], mode="chat")
        assert result["output"]["content"] == expected
        assert not result["output"]["calls"] and result["status"]["normalEnd"]

    def complete(partial):
        # Choose the smallest continuation allowed by the second-byte rules.
        lead = partial[0]
        count = 2 if lead < 0xE0 else 3 if lead < 0xF0 else 4
        tail = [0x80] * (count - len(partial))
        if len(partial) == 1 and lead in (0xE0, 0xF0):
            tail[0] = 0xA0 if lead == 0xE0 else 0x90
        return [SINGLE[b] for b in tail]

    good = pending = bad = excluded = 0
    batch = []
    with Client(binary) as c:
        for i in range(tok.get_vocab_size(with_added_tokens=True)):
            raw = piece(i)
            if i in SPECIAL:
                assert tok.decode([i], skip_special_tokens=False) == SPECIAL[i]
                continue
            if not raw:
                status = c(tokens=[i, EOS], mode="chat")["status"]
                assert status["fault"] == "invalidToken" and status["invalidToken"] == i
                excluded += 1
                continue
            assert tok.decode([i], skip_special_tokens=False) == raw.decode(errors="replace")
            try:
                raw.decode()
            except UnicodeDecodeError as err:
                if err.reason == "unexpected end of data":
                    pending += 1
                    partial = raw[err.start:]
                    c(op="start", mode="chat")
                    live = c(op="feed", tokens=[i])
                    assert not live["status"]["terminal"] and live["status"]["heldBytes"] == len(partial)
                    end = c(tokens=[i, EOS], mode="chat")
                    assert end["status"]["fault"] == "incompleteUtf8"
                    assert end["output"]["content"] == raw[:err.start].decode()
                    suffix = complete(partial)
                    c(op="feed", tokens=suffix + [EOS])
                    full = c(op="finish")
                    assert full["status"]["normalEnd"]
                    assert full["output"]["content"] == tok.decode([i, *suffix], skip_special_tokens=False)
                else:
                    bad += 1
                    y = c(tokens=[i, EOS], mode="chat")
                    assert y["status"]["fault"] == "invalidUtf8" and not y["status"]["normalEnd"]
                continue
            batch.append(i)
            good += 1
            if len(batch) == 1024:
                verify_text(c, batch)
                batch = []
        verify_text(c, batch)
        y = c(tokens=[THINK, END_THINK, DSML, EOS])
        assert y["output"]["content"] == SPECIAL[DSML] and y["status"]["normalEnd"]
    assert good + pending + bad + excluded + len(SPECIAL) == 129280
    print(f"All 129280 IDs checked • {good} full UTF-8 • {pending} split • "
          f"{bad} invalid in isolation • {excluded} excluded • {len(SPECIAL)} controls")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--model", type=Path, default=Path("/models/target"))
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/deepseek")
    args = ap.parse_args()
    refs = load_reference(args.model)
    turns = []
    for coding in (False, True):
        path = HERE / ("coding.json" if coding else "turns.json")
        rows = chat(coding)
        cases = []
        for mode in (["thinking"] if coding else ["thinking", "chat"]):
            first = list(render(rows, mode, "encoding", refs))
            second = list(render(rows, mode, "jinja", refs))
            assert first == second, "template disagreement on object arguments"
            cases.extend(first)
        fixture = {"tools": tool_set(), "cases": cases}
        encoded = json.dumps(fixture, ensure_ascii=False, indent=None if coding else 2) + "\n"
        if args.check:
            assert path.read_text() == encoded, f"wrong fixture {path}"
        else:
            path.write_text(encoded)
        print(f"{path.name}  {len(cases)} turns, {sum(len(c['tokens']) for c in cases)} tokens")
        turns.extend((fixture["tools"], c) for c in cases)
    for rows in supplied(args.model):
        for mode in ("thinking", "chat"):
            for engine in ("encoding", "jinja"):
                for case in render(rows, mode, engine, refs):
                    turns.append((available(rows[:case["history"]]), case))
    compare(args.binary, turns)
    compare_vocab(refs[2], args.binary)


if __name__ == "__main__":
    main()
