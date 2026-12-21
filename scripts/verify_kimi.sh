#!/bin/sh
# Run from any working directory. An optional model directory enables
# independent local tokenizer rendering. No network or weights are needed.
set -eu
if [ "$#" -gt 1 ]; then
  echo "usage: $0 [K3.1_PRO_TOKENIZER_DIRECTORY]" >&2
  exit 2
fi
if [ "$#" -eq 1 ]; then
  model=$(cd "$1" && pwd)
  export KIMI_VOCAB="$model/tiktoken.model"
fi
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake build Glimmer Kimi kimi kimi_test kimi_bench
lake test
lake env lean scripts/Audit.lean
lake env leanchecker Kimi
.lake/build/bin/kimi_test
lake env lean --run examples/KimiUse.lean
python3 examples/kimi.py
python3 examples/kimi.py --cut
python3 tests/kimi/protocol.py
python3 tests/kimi/stress.py
python3 tests/kimi/latency.py
if [ "$#" -eq 1 ]; then
  python3 tests/kimi/generate.py --check --model "$model"
  python3 tests/kimi/official.py --model "$model"
fi
