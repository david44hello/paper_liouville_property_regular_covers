#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== 1. Checking Lean sources for sorry / admit / custom axiom / native_decide ==="
if rg -n '\b(sorry|admit|axiom|native_decide|sorryAx|implemented_by|unsafe)\b' \
    LiouvilleRegularCovers.lean PrintAxioms.lean LiouvilleRegularCovers/ \
    --glob '!*RegistryChallenge.lean'; then
  echo "ERROR: Forbidden token found in proof files." >&2
  exit 1
fi
echo "OK: Zero sorry, admit, custom axiom, or native_decide in proof files."

echo "=== 2. Building LiouvilleRegularCovers ==="
lake build LiouvilleRegularCovers

echo "=== 3. Checking axiom footprint (PrintAxioms.lean) ==="
lake env lean PrintAxioms.lean

echo "=== ALL CHECKS PASSED ==="
