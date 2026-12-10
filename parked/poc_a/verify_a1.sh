#!/usr/bin/env bash
set -euo pipefail
export PATH="/c/Users/AA/.elan/bin:$PATH"
PROJ="D:/AIproject/goldbach/goldbach-work/lean"
cd "$PROJ"
lean --version
# get mathlib cache if needed
if [ ! -d ".lake" ] || [ ! -d ".lake/packages/mathlib" ]; then
  lake exe cache get || true
fi
lake build Conjectures.MovingBinaryRadixSparseDigitalExceptions
