# Literature and attribution review

Checked 26 December 2026. Pages of my website: `research-notes.html`, `constrained-hierarchical-selection.html`, `symmetric-groups.html`, `maths.html`. "Read" means the record or text at the link was opened. "Search result" means only a search summary or a secondary citation was seen. No computations were run.

The findings describe the pages as they were when checked. Those with a number (C1 and so on) have since been corrected; the
list at the end says how.

Section numbers are those of the page since January 2027, when it was shortened. "Then" gives the number before that.
Rows for references that the page no longer cites are kept.

## Research notes

| Claim or reference | What was read | Finding | Action |
|---|---|---|---|
| A343974, Kalogeropoulos, 2021, conjecture | [entry](https://oeis.org/A343974), [Prime Puzzles 1040](https://www.primepuzzles.net/puzzles/puzz_1040.htm) | Exists, dated June 2021. Definition is equivalent to Definition 1.5 for even E at least 6 (first term 38). Conjecture as the page says. Puzzle 1040 (May 2021) already has the twin-lower-member characterization, the mod 6 observation, the conjectured converse "E = 2 mod 6 with E-3 not prime belongs", and the count 1,334,283 up to 10^7 | C1 |
| A000954 | [entry](https://oeis.org/A000954) | Gosper; "conjecturally largest" even number with n ways; terms 2, 12, 68, 128 (n from 0). Supports the page | none |
| A045917 | [entry](https://oeis.org/A045917) | Number of Goldbach decompositions of 2n. Correct | none |
| A047160, A066285 | [A047160](https://oeis.org/A047160), [A066285](https://oeis.org/A066285) | Minimal half-difference and minimal difference. Correct | none |
| A065978, A155764, A155765 | [A065978](https://oeis.org/A065978), [A155764](https://oeis.org/A155764), [A155765](https://oeis.org/A155765) | A065978 lists the record positions E; A155765 lists E/2; A155764 the record half-differences. "with values in A155764/A155765" blurs this | C2 |
| Shifted Goldbach pairs (section 1.2, then Statement 1.16) | [A187797](https://oeis.org/A187797), [A339625](https://oeis.org/A339625), [Dubner's paper](https://oeis.org/A007534/a007534.pdf) | Dubner's Conjecture 3a also uses the threshold 4,206. It permits equal twin midpoints, in which case the shifted partitions differ only by exchanging their summands. Dubner reports checking his version to 2 × 10^10. A339625 likewise permits two members of the same twin pair. | C3 |
| A014574, "a 2006 note" | [entry](https://oeis.org/A014574) | Comment by F. T. Adams-Watters, 11 January 2006, says what the page says. The entry gives no proof. The page reports it as "Answered", so it needs a proof or a check elsewhere in the audit | math check |
| A075430, A075432, A049097, A039787 | [A075430](https://oeis.org/A075430), [A075432](https://oeis.org/A075432), [A049097](https://oeis.org/A049097), [A039787](https://oeis.org/A039787) | All correct. A075432 also records the Dirichlet argument mod 36. A039787 appears only in the reference list | none |
| A006450, superprimes "a variant" | [A006450](https://oeis.org/A006450), [A175248](https://oeis.org/A175248) | A006450 correct. The author's sequence 1, 2, 3, 7, 13, 29, 37, 53 matches A175248 | C4 |
| A007534, Dubner as poser of Goldbach with twin primes | [entry](https://oeis.org/A007534), [Dubner](https://oeis.org/A007534/a007534.pdf), [Zwillinger record](https://www.ams.org/mcom/1979-33-147/S0025-5718-1979-0528060-5/) (search result) | Dubner, Twin prime conjectures, J. Recreational Math. 30 (1999-2000): exists. He cites Zwillinger's 1979 note as earlier published work | C5 |
| arXiv 2608.02381, Pandey | [abstract and v2 full text](https://arxiv.org/abs/2608.02381) | Title and author correct; the paper is dated 28 August 2026 (arXiv stamp 26 August). Verified to 10^14: yes. Mod 3 orientation: Proposition 3, as described. Both orientations for multiples of 3 from 12 to 10^6: yes. Credits Sahu (2024) and Naser and Ahmed: yes. "does not compare partitions of consecutive even numbers": Section 4 does relate the coverage of 6k-2, 6k, 6k+2 by shifting twin members by 2. No cousin primes: confirmed by text search | C6 |
| Sahu (2024) | [IRJET 11(10) PDF](https://www.irjet.net/archives/V11/i10/IRJET-V11I1010.pdf) | R. Sahu, October 2024. States the hypothesis (a twin member in some partition of every even E at least 6), checked to 250,000 | none |
| Naser and Ahmed | Pandey's reference list (preprint, 2025) | ResearchGate refused automated access; not checked directly | none |
| arXiv 2210.15487 | [abstract and text](https://arxiv.org/abs/2210.15487) | G. Morpurgo, 2022, math.GM, unrefereed. Does state twin primes between (p_n - 2)^2 and p_n^2. The page omits the author, shortens the title and calls it "published" | C7 |
| Mullin 1963 | [Wikipedia](https://en.wikipedia.org/wiki/Euclid%E2%80%93Mullin_sequence) with its Bull. AMS 69 citation | Correct | none |
| Booker 2016 | [JIS 19, 16.6.4](https://cs.uwaterloo.ca/journals/JIS/VOL19/Booker/book3.html) (search result), arXiv 1605.08929 | Title, author, year correct; proves generalized Euclid sequences containing every prime exist | none |
| Bennett, Patel, Siksek 2017 | [Mathematika 63](https://arxiv.org/abs/1603.08901) (search result) | Exists as cited; sums of up to 50 consecutive cubes. A neighboring result only | none |
| "2023 survey of power values of power sums" | [arXiv 2306.05168](https://arxiv.org/abs/2306.05168) (search result) | Coppola, Curco-Iranzo, Khawaja, Patel, Ulkem. Exists. Authors missing on the page | C8 |
| "An elementary heuristic for Hardy-Littlewood extended Goldbach's conjecture" | [arXiv 1508.05702](https://arxiv.org/abs/1508.05702) (search result) | C. Tafula. Exists; author missing on the page | C8 |
| Problem 4.1 "may already be solved" (k = 3) | [arXiv 2001.04736](https://arxiv.org/abs/2001.04736), [arXiv 2102.07977](https://arxiv.org/abs/2102.07977) | It is solved. Both cite Ljunggren (1943) on 1 + Dx^2 = 4y^n; the first states that 3x^2 + 1 = 4y^n, n at least 3, has only (1, 1) in positive integers. With x = 2n+1 this is the k = 3 case. Ljunggren's original not read | C9 |
| Problem 4.1, k = 4 | Own deduction, not from a source | (2n+1)(2n^2+2n+1) has coprime factors, so both are r-th powers u^r, v^r with u^(2r) + 1 = 2v^r, excluded for r at least 3 by Darmon and Merel (1997) on x^n + y^n = 2z^n. The deduction is proved in Lean as `k_four_no_solution`, with the Darmon–Merel theorem as a hypothesis | C9 |
| Beal's conjecture, "open"; AMS Beal Prize | [Wikipedia](https://en.wikipedia.org/wiki/Beal_conjecture), [OpenAI repository](https://github.com/openai/math/blob/main/lean/docs/385.md), AMS page (search result) | Attribution and statement correct. New: a preprint of 14 December 2026 with a Lean proof claims to prove Beal's conjecture. It is not refereed and the prize has not been awarded. A. Sutherland (MIT) [replayed the Lean files](https://math.mit.edu/~drew/beal/) and every check passed. Not rerun by this audit | C10 |
| abc conjecture described as open | [Wikipedia](https://en.wikipedia.org/wiki/Abc_conjecture), [verification status page](https://math.mit.edu/~drew/abc/) | Lean proofs were released in December 2026; not refereed. A. Sutherland (MIT) replayed them and every check passed. Not rerun by this audit | C10 |
| Family A and Family B | [Wikipedia, Beal conjecture](https://en.wikipedia.org/wiki/Beal_conjecture) | Both are listed there as standard non-primitive families (Family B is the case k = 1 of the a^n - b^n family) | C11 |
| Absorption when g = 1 | [Darmon 1997 lecture](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/04.Aisenstadt-prize/paper.pdf) | The same construction is noted there for pairwise coprime exponents | C12 |
| Mason-Stothers; Fermat factorization | Wikipedia | Mason-Stothers is a theorem (1981, 1984). The year 1643 for Fermat's method not checked | none |
| Lagarias bibliography | [arXiv math/0309224](https://arxiv.org/abs/math/0309224) (search result) | Exists | none |
| Gnomon (figure), Euclid-Mullin, abc (Wikipedia) | Pages opened | Exist | none |
| Hardy and Wright; Mihailescu; Zsigmondy; Frey-Ribet-Wiles; Fermat's Last Theorem; Cramer model; parity barrier; 2-adic shift conjugacy; Pythagorean gnomons | Not opened | Standard named results, used in their usual sense; not checked against sources | none |
| Author's unpublished working notes, including the summary of 26 October 2026 | Not available | Not checked | none |

## Counting paper

| Claim or reference | What was read | Finding | Action |
|---|---|---|---|
| Stanley, Enumerative Combinatorics vol. 1, 2011; Flajolet and Sedgewick, Analytic Combinatorics, 2009 | Not opened | Standard books with these publishers and years; cited generally, not for a specific statement; not checked against sources | none |
| OEIS Foundation | oeis.org | Exists. No sequence is cited | none |
| Burnside's lemma, cycle index, vector (multipartite) partitions | Search results only | Standard. The page says the tools are standard and claims no novelty for them | none |
| "The problem is the author's"; dates and AI assistance | Not checkable from literature | No external claim of priority | none |

## Permutations page and math index

| Claim or reference | What was read | Finding | Action |
|---|---|---|---|
| arXiv 2001.07325, Diaz-Lopez, Harris, Huang, Insko, Nilsen, 2020 | [full text](https://arxiv.org/abs/2001.07325) | Authors, year correct. Gives a closed formula for counts with a given pinnacle set. Section 6 (final) discusses the length distributions | none |
| Problem 6.4 | same | Asks for which pinnacle sets and n the sets are unimodal. Correct | none |
| Who conjectured palindromicity | same (Conjecture 1); [arXiv 1912.04933](https://arxiv.org/abs/1912.04933) | Gaetz and Gao attribute it to Diaz-Lopez, Harris and Insko; the 2020 paper presents it as a conjecture given in talks. Page is right | none |
| Gaetz and Gao, 2019 | [abstract and text](https://arxiv.org/abs/1912.04933) | Corollary 10 proves the q-peak polynomial palindromic. Unimodality is not proved. Published in European J. Combin. 97 (2021). The page claims only palindromicity | none |
| "In 2019 I helped with a research project with the authors" | Not checkable from the paper | Author's statement | none |
| `maths.html` descriptions | page | Match the three pages | none |

## Originality

Searches were web searches and OEIS queries with several phrasings. Finding nothing does not show that something is new.

| Item | Search result | Wording on the page |
|---|---|---|
| Goldbach ancestry by distance | No prior statement found | "No prior statement ... was found": supported |
| The +4 skip | Not in A343974, Puzzle 1040, Pandey, Sahu or OEIS text queries | "The +4 skip itself was not found": supported. The description of Pandey was corrected (C6) |
| Theorem 1.9 | Characterization and converse already posted on Puzzle 1040 (2021) | Credit added (C1) |
| d(E) of section 1.3 | No prior statement found | Supported |
| Shifted pairs (section 1.2, then Statement 1.16) | Distinct-pair variant of Dubner's Conjecture 3a | Attribution and distinctness clarified (C3) |
| Twin primes between consecutive Euclid numbers | Nothing found (web, MathWorld, OEIS) | "No prior statement found": supported |
| Primorial splits d + P/d | No OEIS sequence found for the class or its terms; no paper found | "was not found in the literature": supported as a statement about the search |
| Absorption criterion | The g = 1 construction is in Darmon's lecture and standard folklore; the general form with g dividing h not found | "not found written out": supported; the g = 1 case is now mentioned (C12) |
| Descent theorem | Not found stated in this form; the reduction is elementary | Page says "likely known in some form": appropriate |
| Lone-prime formulation | No prior statement found, but it is an elementary restatement | "the formulation is new" and "an original formulation" said more than a search can support, and were replaced (C13) |
| Counting theorem | No statement of this exact hierarchical version found; it is a direct case of vector partitions with bounded parts and restricted types | The page claims no novelty: appropriate |
| Sum relations and coinciding peak rows | No prior statement found | The page claims no novelty: appropriate |

## Corrections

All of these are made in the notes. `AUDIT.md` has more on the main ones.

| # | Section | Correction | Source |
|---|---|---|---|
| C1 | 1.2 | Theorem 1.9 credits G. Kalogeropoulos, who gave the rule and a similar argument | Prime Puzzles 1040 (2021) |
| C2 | 1.1 | The record values of half the spread are A155764, and they occur at E/2 in A155765 | A065978, A155764, A155765 |
| C3 | 1.2 (then 1.7) | The shifted-pair statement uses distinct shifted pairs. Dubner's related Conjecture 3a allows equal twin midpoints and uses the same threshold 4,206. | Dubner, Twin prime conjectures, §3 |
| C4 | 2.2 (then 2.3) | Counting 1 as a position gives OEIS A175248 | A175248 |
| C5 | 1.3 (then 1.8), 7 | Goldbach with twin primes goes back to Zwillinger (1979) and Dubner | Dubner's introduction; Zwillinger, Math. Comp. 33, p. 1071 |
| C6 | 1.2 | Pandey's preprint "does not state this rule or use cousin primes"; the earlier description was wrong | Pandey v2, Section 4 |
| C7 | 2.1 | The short-interval conjectures are "proposed", not "published"; G. Morpurgo and the full title were added to the reference | arXiv 2210.15487 |
| C8 | References | Authors added to two references, and the journal to the Booker reference | The papers' records |
| C9 | 4.1 | Problem 4.1 has no solution for k = 3 (Ljunggren) or k = 4 (Darmon and Merel) | arXiv 2001.04736, 2102.07977 |
| C10 | 4, 5 (then 5.1 and 5.2) | Beal and abc are no longer called open: the notes cite the Lean proofs of December 2026 and their independent check, and say that the papers are not refereed | Links in the table above |
| C11 | 4.2 | Families A and B are described as standard | Wikipedia, Beal conjecture |
| C12 | 4.3 | The well-known families include the construction for pairwise coprime exponents | Darmon (1997) |
| C13 | 4.3 (then 4.4) | "The author's formulation" and "no prior statement of this formulation was found" replace two claims that it is new | The searches above |
