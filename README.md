# Math research

Lean 4 proofs, computations and an audit of claims for my notes on open problems in number theory:
Goldbach pairs, Euclid numbers, primorial splits, and sums of powers around Beal's conjecture.

The notes state open conjectures. They are written down precisely here, not proved. In particular, nothing here proves
Goldbach's or Beal's conjecture.

| Path | What it holds |
|---|---|
| `MathResearch/` | The Lean proofs |
| `CLAIMS.md` | Every claim, its status, its Lean names and its evidence. Generated from `claims/*.json` |
| `AUDIT.md` | What was verified, disproven, corrected and left unresolved, and why |
| `LITERATURE.md` | References and attributions, with what was read for each |
| `computations/`, `results/` | Scripts that reproduce the computed figures, and their saved output |

The audit also covers two other pieces of work, whose proofs are kept with their projects:

- *Constrained Hierarchical Selection*, a counting formula: `lean/` in
  [ChessUpperBound](https://github.com/AaronLiftig/ChessUpperBound)
- Peak sets, pinnacle sets and permutation length: `lean/` in
  [SymmetricGroups](https://github.com/AaronLiftig/SymmetricGroups)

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
  Add `--chess DIR` and `--symmetric DIR` to look up the names proved in the other two repositories, and
  `--pages DIR` to compare the register with the web pages.
- `compute.py` runs every script in `computations/` and saves the output in `results/`.

With 16 GB of memory or less, close other programs first. To check one file, use
`bash scripts/lean.sh MathResearch/Goldbach.lean`.

## What a verified claim means

Lean checks that a statement follows from its axioms. It cannot check that the statement says the same as the
sentence in the notes, so the register says how the two relate.

"Conditionally proven" means that a published theorem that Mathlib does not have, or a conjecture that the notes
assume, is a visible hypothesis. A computation over a finite range is never reported as a proof of the general statement.
