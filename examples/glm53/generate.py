"""Constrain synthetic CPU logits, then feed only the sampled IDs to Kaze."""

import itertools
import json
import subprocess
from importlib.metadata import version

import torch
import xgrammar as xgr
from consume import EXE, ROOT, request
from packaging.version import Version

VOCAB = ROOT / "data/glm53.bpe"
ORDINARY = 154820
VOCAB_SIZE = 154880
STOPS = [154820, 154827, 154829]


def compiler():
    """Build once per vocabulary. Each request needs its own matcher."""
    if Version(version("xgrammar")) < Version("0.2.8"):
        raise RuntimeError("Use XGrammar >= 0.2.8 for the UTF-8 payload mask")
    data = VOCAB.read_bytes()
    offsets = [int.from_bytes(data[i : i + 3], "little") for i in range(0, 3 * (ORDINARY + 1), 3)]
    vocab = [data[a:b] for a, b in itertools.pairwise(offsets)]
    # No Unicode scalar can contain FF. Keep controls matchable by ID while
    # preventing literals or a free string from consuming them as ordinary text.
    vocab.extend([b"\xff"] * 36)
    info = xgr.TokenizerInfo(vocab, vocab_size=VOCAB_SIZE, stop_token_ids=STOPS)
    return xgr.GrammarCompiler(info)


def main():
    torch.set_num_threads(1)
    tools = [
        {
            "name": "read",
            "parameters": {
                "type": "object",
                "properties": {"path": {"type": "string"}},
                "required": ["path"],
            },
        }
    ]
    with subprocess.Popen(
        [EXE, "--vocab", VOCAB], stdin=-1, stdout=-1, text=True, encoding="utf-8"
    ) as p:
        grammar = request(p, op="grammar", tools=tools)["ebnf"]
        matcher = xgr.GrammarMatcher(compiler().compile_grammar(grammar))
        mask = xgr.allocate_token_bitmask(1, VOCAB_SIZE)
        request(p, op="start", tools=tools)

        # <tool_call>read<arg_key>path</arg_key><arg_value>src</arg_value></tool_call>
        for target in [154843, 878, 154847, 2343, 154848, 154849, 3548, 154850, 154844, 154829]:
            logits = torch.zeros(1, VOCAB_SIZE)
            logits[0, target] = 1
            if target == 154847:
                logits[0, 25] = 2  # The model prefers a colon after read.
            if matcher.fill_next_token_bitmask(mask, 0):
                xgr.apply_token_bitmask_inplace(logits, mask, backend="cpu")
            token = logits.argmax().item()
            if not matcher.accept_token(token):
                raise RuntimeError(f"rejected sampled token {token}")
            request(p, op="feed", tokens=[token])
        result = request(p, op="finish")
        (call,) = result["output"]["calls"]
        assert matcher.is_terminated() and result["status"]["reason"] == "observation"
        assert call["clean"] and call["name"] == "read"
        assert json.loads(call["arguments"]) == {"path": "src"}
        print(call["name"], call["arguments"])


if __name__ == "__main__":
    main()
