#!/usr/bin/env python3
"""Rebuild the DeepSeek-V4.1-Flash decoding table using only tokenizer.json."""
import argparse
import hashlib
import json
from pathlib import Path

from export_vocab import invert_bytelevel

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / 'data/deepseek-v41.bpe'
COUNT = 129_280
MARKERS = {0: '<｜begin▁of▁sentence｜>', 1: '<｜end▁of▁sentence｜>', 2: '<｜▁pad▁｜>',
           128821: '<think>', 128822: '</think>', 128825: '｜DSML｜'}


def pieces(source):
    obj = json.loads(source.read_bytes())
    assert obj['decoder']['type'] == 'ByteLevel' and obj['model']['type'] == 'BPE'
    assert not obj['model']['byte_fallback']
    vocab = obj['model']['vocab']
    added = {item['id']: item for item in obj['added_tokens']}
    assert sorted(vocab.values()) == list(range(128_000))
    assert sorted(added) == [0, 1, 2, *range(128_000, COUNT)]
    assert {i: added[i]['content'] for i in MARKERS} == MARKERS
    plain = [i for i, t in sorted(added.items()) if not t['special'] and i not in MARKERS]
    assert plain == [*range(128799, 128821), 128823, 128824, *range(128826, 128846), *range(129264, 129271)]
    inv = invert_bytelevel()
    table = [b''] * COUNT
    for spelling, i in vocab.items():
        if i >= 3:
            table[i] = bytes(inv[c] for c in spelling)
            assert table[i]
        else:
            assert MARKERS[i] == spelling
    for i in plain:
        # ByteLevel decodes an added token literally if it isn't a sequence
        # of byte-encoder characters. ASCII entries decode identically.
        s = added[i]['content']
        table[i] = s.encode()
        assert not all(c in inv for c in s) or table[i] == bytes(inv[c] for c in s)
    assert {x[0] for x in table if len(x) == 1} == set(range(256))
    assert max(map(len, table)) == 128
    return table


def pack(table):
    directory = bytearray()
    data = bytearray()
    for piece in [*table, b'']:
        directory += (3 * (COUNT + 1) + len(data)).to_bytes(3, 'little')
        data += piece
    return bytes(directory + data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, nargs='?', default=Path('/models/target/tokenizer.json'))
    parser.add_argument('--out', type=Path, default=DEFAULT)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = pack(pieces(args.source))
    if args.check:
        if args.out.read_bytes() != data:
            raise SystemExit(f'{args.out} does not match {args.source}')
    else:
        args.out.write_bytes(data)
    print(f'{args.source}  sha256 {hashlib.sha256(args.source.read_bytes()).hexdigest()}')
    print(f'{args.out}  {len(data)} bytes  sha256 {hashlib.sha256(data).hexdigest()}')


if __name__ == '__main__':
    main()
