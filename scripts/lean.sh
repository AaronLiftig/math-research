#!/usr/bin/env bash
# Check one Lean file without building the whole project: scripts/lean.sh MathResearch/NumberTheory/Goldbach.lean
# Only one check runs at a time, because each one loads a large part of Mathlib into memory.
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lock=.lake/lean.lock
until mkdir "$lock" 2>/dev/null; do sleep 1; done
trap 'rmdir "$lock"' EXIT
if [ "$1" = build ]; then shift; lake build "$@"; else lake env lean "$@"; fi
