# Math research

Lean 4 proofs of my results in number theory and combinatorics, with the computations behind them and an audit of
every claim.

| Topic | What is proved | Belongs to |
|---|---|---|
| `NumberTheory` | Results on Goldbach pairs, Euclid numbers, primorial splits, and sums of powers around Beal's conjecture | [Number theory notes](https://aaronliftig.github.io/maths/research-notes.html) |
| `Counting` | The formula of *Constrained Hierarchical Selection*, the count of piece combinations, and how the two are related | [Counting paper](https://aaronliftig.github.io/maths/constrained-hierarchical-selection.html) and [ChessUpperBound](https://github.com/AaronLiftig/ChessUpperBound) |
| `Chess` | The number of arrangements that satisfy the three rules, for any board and army, and its exact value for standard chess | [ChessUpperBound](https://github.com/AaronLiftig/ChessUpperBound), Part 2 of the README |
| `Permutations` | Propositions 1 to 6 on peak sets, pinnacle sets and permutation length | [Permutation notes](https://aaronliftig.github.io/maths/symmetric-groups.html) and [SymmetricGroups](https://github.com/AaronLiftig/SymmetricGroups) |

This is the only maintained copy of the proofs. Earlier versions are in the git history of ChessUpperBound and
SymmetricGroups.

## What is not proved

- The open conjectures are written down precisely, not proved. In particular, nothing here proves Goldbach's or Beal's
  conjecture.
- That every legal chess position satisfies the three rules is argued in the ChessUpperBound README, not in Lean.
- The theorem of Gaetz and Gao that peak rows are palindromic is a visible hypothesis of the results that use it.

## Reading the evidence

[The claim register](CLAIMS.md) records the original statements, corrections, and the evidence for each claim.
[The audit](AUDIT.md) summarizes which results have proofs and which ones have finite computational support.

## Contents

| Path | What it holds |
|---|---|
| `MathResearch/` | The Lean proofs, with a folder for each topic |
| `CLAIMS.md` | Every claim in the notes, the counting paper and the permutation page, its status, its Lean names and its evidence. Generated from `claims/*.json` |
| `AUDIT.md` | What was verified, disproven, corrected and left unresolved, and why |
| `LITERATURE.md` | References and attributions, with what was read for each |
| `computations/`, `results/` | Scripts that reproduce the computed figures, and their saved output |

## Repeat the checks

You need [elan](https://github.com/leanprover/elan), which installs the pinned Lean version, Python 3.12, and about
10 GB of disk space.

    lake exe cache get
    lake build
    python scripts/check.py
    python scripts/compute.py

- `lake exe cache get` downloads a prebuilt Mathlib.
- `check.py` fails if a proof is unfinished, if a theorem depends on more than Lean's three standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), or if the register is incomplete. It then rewrites `CLAIMS.md`.
  Add `--pages DIR` to compare the register with the web pages.
- `compute.py` runs every script in `computations/` and saves the output in `results/`.

With 16 GB of memory or less, close other programs first. If `lake build` still runs out of memory, run it again with
`LEAN_NUM_THREADS=2 lake build`. Files that are already built are kept. To check one file, use
`bash scripts/lean.sh MathResearch/NumberTheory/Goldbach.lean`.

## What a verified claim means

Lean checks that a statement follows from its axioms. It cannot check that the statement says the same as the
sentence in the notes, so the register says how the two relate.

"Conditionally proven" means that a published theorem that Mathlib does not have, or a conjecture that the notes
assume, is a visible hypothesis. A computation over a finite range is never reported as a proof of the general statement.
