# Spec: one home for each proof

## Goal
Keep the website repository free of proofs, and keep each Lean proof in one repository.

## Decisions
- The research notes proofs, all computations, the audit and the claim register live here.
- The counting paper's proofs stay in ChessUpperBound and the permutation proofs in SymmetricGroups. They are not copied here.
- The register still covers all three. Names proved elsewhere are looked up in a checkout, not imported.
- No proof changes: only the project name, imports and the removed duplicates differ from the source.
- Source: `formal-verification/` at commit 331f539 of the website repository.

## Requirements
| # | Requirement | Verified by |
|---|---|---|
| M1 | The project builds | system: `lake build` |
| M2 | Every theorem here uses only the three standard axioms | system: `scripts/check.py` |
| M3 | No registered claim is lost and every Lean name exists in its repository | system: `check.py --chess --symmetric --pages`; 230 claims |
| M4 | The moved proofs are unchanged | system: diff with the source after undoing the rename |
| M5 | The computations reproduce their saved results | system: `scripts/compute.py`, results differ only in times |
| M6 | `check.py` fails on a missing name, and says when names were not checked | system: run it on a broken register and without checkouts |

## Non-goals
No new mathematics, no public release, and no change to the website pages.

## Traceability
Checked on 2026-12-26, Windows.

| # | Status | Evidence |
|---|---|---|
| M1 | verified | "Build completed successfully (8617 jobs)", exit 0. Limit: it used Mathlib packages already on the machine |
| M2 | verified | "13 files, 179 theorems, 179 axiom reports, 230 claims", "OK", exit 0 |
| M3 | verified | Same run, with `--pages`, `--chess` and `--symmetric`. SymmetricGroups was a local checkout of its `lean-proofs` branch |
| M4 | verified | 12 of 13 files identical after undoing the rename. `ProofSteps.lean` differs only by `eval_peakRow` and its import, which are in SymmetricGroups |
| M5 | verified | 12 of 12 PASS; all 12 result files identical apart from times |
| M6 | verified | With `theorem_one` misspelled in the register: two FAIL lines, exit 1. Without checkouts: "NOT CHECKED" for both repositories |
