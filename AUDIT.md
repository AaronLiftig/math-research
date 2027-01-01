# Mathematical audit

December 2026. Scope: the three math pages of my website. The register `CLAIMS.md` has one entry for each
claim; this report gives the outcome. Page texts quoted in the register are the texts before the audit
(commit `29c461f`), and its corrections column says what was changed.

Section numbers are those of the page since January 2027, when it was shortened. "Then" gives the number before that.
Results that are no longer on the page keep their proofs and computations, and the register marks them as removed.

## Outcome

- **Counting paper.** The corrected Theorem 1 is proved in Lean for any number of types, objects
  and containers, with the multiset form, both special cases and all three examples. The website discusses
  coefficient operations and pseudo-polynomial complexity separately from the theorem.
- **Permutation notes.** The results hold. Propositions 1, 2, 4 and 5 are proved in Lean; the parts that
  need the published theorem of Gaetz and Gao take it as a visible hypothesis. Conjecture A of the public
  repository is true, and is now proved in Lean together with a more general rule.
- **Research notes.** Most results hold and most numbers were reproduced exactly. Five statements were
  false or false as worded, several attributions were missing, and some statements lacked a condition or
  a definition. All are corrected on the page.

## Where the proofs are

- **Research notes:** `MathResearch/NumberTheory/`.
- **Counting paper:** `MathResearch/Counting/HierarchicalSelection.lean`.
- **Permutation notes:** `MathResearch/Permutations/`. Conjecture A is Proposition 6 there.

## New results

1. **Conjecture A** (`prop_6_two`): for n at least 7, K_n({2, n-1}) + K_n({2, 4, n-1}) = K_n({2, 5}).
2. **A general sum rule** (`prop_6`): for a non-empty peak set R with largest element r and n
   at least r + 5, K_n(R with n-1) + K_n(R with r+2 and n-1) = K_n(R with r+3). It raises the explained relations at
   n = 15 from 89 to 234 of 806. No literature search was made for this rule, so it is not claimed as new.
3. **The closure question of section 2.2** (then 2.3) (`reach_iff`): the smallest set containing 2 and closed under
   ab + 1 and ab - 1 is every integer from 2 on except the twin-prime averages. The OEIS entry states this
   without proof.
4. **The skipped-prime question of section 2.2** (then 2.3): the answer is no, with p = 2 as the counterexample.
5. **Problem 4.1 for k = 4**: no solutions, by the theorem of Darmon and Merel (conditional on it in Lean).

## Statements that were false, and what replaced them

| Where | What was wrong | Now |
|---|---|---|
| Notes, Proposition 1.3(a) | It spoke of "an earlier primary pair". At E = 40 the pair 3 + 3 qualifies, but no single step exists, because 38 is exceptional | The pair must be that of E - 2. Counterexample and corrected statement are both in Lean |
| Notes, 1.2 (then 1.7) | It said about two thirds of even numbers can never have shifted pairs. With p = 3 they occur at 10, 16 and 22. The example used 10, which is not a multiple of 6 | The p = 3 case was stated with its condition E > 8, and the example is 18. Since January 2027 the page covers only pairs of primes above 3 |
| Notes, 1.2 and 1.3 (then 1.8) | It claimed an equivalence between a statement that includes Pandey's and the open half of the A343974 conjecture. Only one direction holds | The lower-member part is exactly the open half; the role of Pandey's statement is described separately |
| Notes, 4.1 | "Every odd r-th power occurs" includes 1, which needs n = 0 | "greater than 1" |
| Notes, 4.2, T3 | A + B >= 2^n was given with no condition; A = B = 1, n = 2 breaks it | Stated for solutions of A^n + B^n = C^n, where it has content only for n at most 2 |

## Statements made precise

- **Definitions 1.1 and 1.2:** moves go upward only, and the tie-break is the smallest lower member. The
  page's computed figures are reproduced exactly with these choices and not otherwise.
- **Section 1.1:** A155764 lists the record values as half the spread, and A155765 the places E/2 where they occur.
- **Section 1.2:** the companion cousin rule is now defined, with the range of its check. The page now says that
  Pandey's preprint does not state the +4 rule; it said the preprint does not compare consecutive even
  numbers.
- **Section 2.1:** the stronger short-interval conjectures are "proposed", not "published": the source is an
  unrefereed preprint.
- **Section 3.2:** 13 also divides the split 1157 at k = 5, besides 169 and 221.
- **Section 3.3:** the corrected ratio is within about 2.5% of 1 from k = 8, not 1% (0.984 at k = 9 and 1.025 at
  k = 12); it is within about 1% from k = 13.
- **Section 4.2:** "depth" is defined. Proposition 4.3 is an equivalence for its own signature only, and
  does not need gcd(z, y) = 1.
- **Section 4.3:** Rule 1 does not need Zsigmondy-type results.
- **Sections 4.1 and 4.2:** Problem 4.1 is no longer listed as open.
- **Section 4.3, context:** the well-known families include the construction for pairwise coprime exponents.
- **Section 4.3 (then 4.4), an originality claim withdrawn:** "an original formulation" and "the formulation is new" are now
  "the author's formulation" and "no prior statement of this formulation was found". A search cannot show more.
- **Section 5 (then 5.1):** the constant is about 0.8 with the normalization stated; the averages are 0.82 and 0.79. The
  earlier 0.80 to 0.94 had no stated normalization or sample.
- **Permutation page:** the computer checks reach n = 20 for peak rows and n = 10 for pinnacle rows.

## Attributions

- **The shifted-pair statement** (section 1.2, then Statement 1.16) is a distinct-pair variant of Dubner's Conjecture 3a. The two statements have the same threshold of
  4,206, but Dubner allowed the same twin midpoint twice. The local test of distinct pairs reaches 10^6.
- **Theorem 1.9:** the rule and a similar argument were given by Kalogeropoulos on Prime Puzzles 1040 (2021).
- **Problem 4.1 for k = 3** is settled by a theorem of Ljunggren.
- **Goldbach with twin primes** goes back to Zwillinger (1979).
- Authors were added to three references, OEIS A175248 was identified, and Families A and B are described as
  standard.
- **Beal and abc.** Lean proofs of both were published in December 2026 (github.com/openai/math). A. Sutherland
  (MIT) replayed every module with leanchecker and lean4lean, ran further checkers, and reports that every
  check passed, that only the three standard axioms are used, and that the statements match the Formal Conjectures collection. He also notes that, by
  its authors' own account, the Lean proof of Beal's conjecture differs from the one in the paper. The papers are not
  refereed, and the Lean files were not rerun in this audit. The page now says this instead of calling the
  problems open. Nothing proved here depends on either.
- **Problem 4.1** follows from Beal's conjecture for every k from 3 on (`consecutive_powers_of_beal`), because n and
  n + 1 have no common factor.

## Specific points checked

| Point | Finding |
|---|---|
| The counting theorem gives 9 where direct counting gives 12 | True of the paper's original version for n = (2, 2), s = (2, 2). The page already had the corrected theorem; 12 is confirmed by enumeration and in Lean |
| Proposition 1.3(a) and E - 2 | Correct observation; see above |
| Conjecture 1.4 needs a tie-break | Correct; now stated |
| Example 1.6 treats composites as primes | It does not: 9, 33 and 21 are named as composite. Proved in Lean |
| Theorem 1.9 | Correct; proved in Lean |
| E = 8 against Proposition 1.12(c) | Not a counterexample. In 8 = 3 + 5 the 3 is a lower twin, so d(8) = 0. The proposition is proved in Lean |
| Euclid, Euclid-Mullin and related terms | The page distinguishes them correctly |
| 524,288 or 1,048,575 splits | Both are right: the first at k = 20, the second for k = 1 to 20 |
| Theorem 3.3 and its density argument | Correct, boundary cases included |
| Proposition 4.3 and Beal | The equivalence covers one signature at a time; now stated |

## How it was checked

| Command | Exit | Output |
|---|---|---|
| `lake build` | 0 | Build completed successfully (8723 jobs) |
| `python scripts/check.py --pages ...` | 0 | 23 files, 398 theorems, 398 axiom reports, 230 claims, OK |
| `python scripts/compute.py` | 0 | 12 PASS, 0 FAIL |

After the page was shortened in January 2027 all three were run again with exit 0: 8723 jobs; 23 files, 398 theorems,
398 axiom reports, 231 claims, OK; 12 PASS, 0 FAIL.

A separate reviewer who wrote none of the proofs compared the Lean statements with the pages, and its
findings were fixed.

## Not settled

- **Open conjectures** are stated precisely in Lean and not proved: 1.7, 2.1, the shifted-pair and twin-member statements (sections
  1.2 and 1.3), G1 (no longer on the page), the open half of
  A343974, and Conjectures B and C on permutations. Conjecture 1.4 is stated on the page only.
- **Beal's conjecture** is stated in this project but not proved in it; see the attributions above.
- **Published theorems used as hypotheses:** Gaetz and Gao, Fermat's Last Theorem for general exponents,
  Ljunggren, Darmon and Merel, Mihailescu, and the prime number theorem.
- **Theorem 1 on prime Beal numbers** is proved in Lean from Beal's conjecture, which is its stated assumption.
- **Session results.** The audit replaced the §1.5 ratio with the reproducible 1.9969; that section has since been removed. The page uses the A065978 prefix checked through 10^6.
  The earlier 6 × 10^9 run, the precision and uncertainty of the geometry test, and the three §4 numerical claims
  lacked reproducible artifacts. The exceptional-number equivalence to A343974 follows from the definitions.
- **Primality** of splits above 3.3 x 10^24 rests on a probable-prime test.
- **Running times** in section 4 of the counting paper were checked by hand only, because a Lean proof needs a
  model of computation. That N grows exponentially with the number of types is proved in Lean.
- **The 2019 spreadsheet.** The follow-up review ran the SymmetricGroups workbook fixture on the archived workbook.
  It confirmed 19 distinct erroneous main-table cells and one disagreeing main Pinnacle color label.
- **Literature:** items marked "not checked" in `LITERATURE.md`.
