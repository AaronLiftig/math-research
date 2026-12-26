# Spec: one home for each proof

## Goal
Keep all my Lean proofs together, in one project with one build and one claim register, and say which repository each
topic belongs to.

This replaces the first version of 2026-12-26, which kept the counting and permutation proofs in their own repositories.

## Decisions
- One folder per topic: `NumberTheory`, `Counting`, `Chess` and `Permutations`, all in the namespace `MathResearch`.
- The README says which repository each topic belongs to.
- ChessUpperBound and SymmetricGroups keep their `lean/` folders until this repository is public, so that no public link
  breaks. Until then neither copy is edited.
- The notes page stays in the website repository and is linked, not copied.
- No proof changes: only the project name, imports and one line naming the source document differ from the source.
- Sources: this repository's first commit, 0c82d6c, with one lemma moved to `Counting`, ChessUpperBound at 34855b08 and SymmetricGroups at 64e4f820.

## Requirements
| # | Requirement | Verified by |
|---|---|---|
| M1 | The project builds, all topics together | system: `lake build` |
| M2 | Every theorem uses only the three standard axioms, in all topics | system: `scripts/check.py`; 398 theorems |
| M3 | No registered claim is lost and every Lean name exists here | system: `check.py --pages`; 230 claims |
| M4 | The moved proofs are unchanged | system: compare every file with its source |
| M5 | The computations reproduce their saved results | system: `scripts/compute.py`, results differ only in times |
| M6 | `check.py` fails on a missing name | system: run it on a broken register |

## Non-goals
No new mathematics, no public release, no change to the website, ChessUpperBound or SymmetricGroups.

## Traceability
Checked on 2026-12-26, Windows, 16 GB of memory.

| # | Status | Evidence |
|---|---|---|
| M1 | verified | From an empty build folder, 22 of 23 files built, then the last ran out of memory. `LEAN_NUM_THREADS=2 lake build` finished it: "Build completed successfully (8723 jobs)", exit 0. Limit: Mathlib was already on the machine |
| M2 | verified | "23 files, 398 theorems, 398 axiom reports, 230 claims", "OK", exit 0 |
| M3 | verified | Same run, with `--pages` |
| M4 | verified | 15 of 23 files identical apart from project name and imports. 7 gained the line naming their source document, and `StandardChess.lean` has one updated reference in a comment |
| M5 | verified | 12 of 12 PASS; results identical apart from times |
| M6 | verified | With `prop_6` misspelled in the register: "FAIL D-CA: no Lean declaration prop_X", exit 1 |
