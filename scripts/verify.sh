#!/bin/sh
# End-to-end verification, from any working directory.
set -eu
cd "$(dirname "$0")/.."

lake build
lake test
lake env lean scripts/Audit.lean
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" lake env leanchecker Glimmer
lake env lean --run examples/Use.lean
python3 examples/consume.py
python3 examples/consume.py --cut
python3 tests/protocol.py --full
python3 tests/latency.py

if [ "$#" -ne 0 ]; then
  model=$1
  python3 scripts/export_vocab.py --check "$model/tokenizer.json"
  python3 tests/template_cases.py --check --model "$model"
  python3 tests/template_cases.py --check --coding --model "$model"
  python3 tests/template_cases.py --check --boundaries --model "$model"
fi
