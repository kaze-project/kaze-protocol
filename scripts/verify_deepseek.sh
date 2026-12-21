#!/bin/sh
# Offline by default. An optional argument names the official tokenizer directory.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export PYTHONDONTWRITEBYTECODE=1
lake build DeepSeek deepseek deepseek_test
.lake/build/bin/deepseek_test --all-cuts
lake env lean scripts/AuditDeepSeek.lean
lake env leanchecker DeepSeek
lake env lean --run examples/deepseek/Use.lean
lake env lean --run examples/deepseek/Use.lean --cut
python3 examples/deepseek/consume.py --collect
python3 examples/deepseek/consume.py --cut
python3 tests/deepseek/protocol.py --full
python3 tests/deepseek/latency.py
if [ "$#" -ne 0 ]; then
  model=$1
  python3 scripts/export_deepseek.py --check "$model/tokenizer.json"
  python3 tests/deepseek/fixtures.py --check --model "$model"
fi
