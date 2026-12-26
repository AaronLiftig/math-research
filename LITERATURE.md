# Literature and attribution review

Checked 26 December 2026. Pages of my website: `research-notes.html`, `constrained-hierarchical-selection.html`, `symmetric-groups.html`, `maths.html`. "Read" means the record or text at the link was opened. "Search result" means only a search summary or a secondary citation was seen. No computations were run.

Correction numbers (C1 and so on) refer to the list at the end.

## Research notes

| Claim or reference | What was read | Finding | Action |
|---|---|---|---|
| A343974, Kalogeropoulos, 2021, conjecture | [entry](https://oeis.org/A343974), [Prime Puzzles 1040](https://www.primepuzzles.net/puzzles/puzz_1040.htm) | Exists, dated June 2021. Definition is equivalent to Definition 1.5 for even E at least 6 (first term 38). Conjecture as the page says. Puzzle 1040 (May 2021) already has the twin-lower-member characterization, the mod 6 observation, the conjectured converse "E = 2 mod 6 with E-3 not prime belongs", and the count 1,334,283 up to 10^7 | C1 |
| A000954 | [entry](https://oeis.org/A000954) | Gosper; "conjecturally largest" even number with n ways; terms 2, 12, 68, 128 (n from 0). Supports the page | none |
| A045917 | [entry](https://oeis.org/A045917) | Number of Goldbach decompositions of 2n. Correct | none |
| A047160, A066285 | [A047160](https://oeis.org/A047160), [A066285](https://oeis.org/A066285) | Minimal half-difference and minimal difference. Correct | none |
| A065978, A155764, A155765 | [A065978](https://oeis.org/A065978), [A155764](https://oeis.org/A155764), [A155765](https://oeis.org/A155765) | A065978 lists the record positions E; A155765 lists E/2; A155764 the record half-differences. "with values in A155764/A155765" blurs this | C2 |
| A187797, A339625; Statement 1.16 is "already recorded" | [A187797](https://oeis.org/A187797), [A339625](https://oeis.org/A339625), [A243956](https://oeis.org/A243956), [Dubner's paper](https://oeis.org/A007534/a007534.pdf) | Both entries exist and state the same condition. But the statement itself, with the threshold 4,206, is Dubner's Conjecture 3a ("greater than 4206" is a sum of two middle numbers), which he reports checking to 2 x 10^10. A sum m1 + m2 of two twin middles is exactly the shifted pair (m1-1, m2+1), (m1+1, m2-1). The page credits neither Dubner nor this bound | C3 |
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
| Problem 4.1, k = 4 | Own deduction, not from a source | (2n+1)(2n^2+2n+1) has coprime factors, so both are r-th powers u^r, v^r with u^(2r) + 1 = 2v^r, excluded for r at least 3 by Darmon and Merel (1997) on x^n + y^n = 2z^n. The deduction is proved in Lean as `k_four_no_solution`, with the Darmon–Merel theorem as a hypothesis | C9 (optional part) |
| Beal's conjecture, "open"; AMS Beal Prize | [Wikipedia](https://en.wikipedia.org/wiki/Beal_conjecture), [OpenAI repository](https://github.com/openai/math/blob/main/lean/docs/385.md), AMS page (search result) | Attribution and statement correct. New: a preprint of 14 December 2026 with a Lean proof claims to prove Beal's conjecture. It is not refereed and the prize has not been awarded. A. Sutherland (MIT) [replayed the Lean files](https://math.mit.edu/~drew/beal/) and every check passed. Not rerun by this audit | C10 |
| abc conjecture described as open | [Wikipedia](https://en.wikipedia.org/wiki/Abc_conjecture), [verification status page](https://math.mit.edu/~drew/abc/) | Lean proofs were released in December 2026; not refereed. A. Sutherland (MIT) replayed them and every check passed. Not rerun by this audit | C10 |
| Family A and Family B | [Wikipedia, Beal conjecture](https://en.wikipedia.org/wiki/Beal_conjecture) | Both are listed there as standard non-primitive families (Family B is the case k = 1 of the a^n - b^n family) | C11 |
| Absorption when g = 1 | [Darmon 1997 lecture](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/04.Aisenstadt-prize/paper.pdf) | The same construction is noted there for pairwise coprime exponents | C12 |
| Mason-Stothers; Fermat factorization | Wikipedia | Mason-Stothers is a theorem (1981, 1984). The year 1643 for Fermat's method not checked | none |
| Lagarias bibliography | [arXiv math/0309224](https://arxiv.org/abs/math/0309224) (search result) | Exists | none |
| Gnomon (figure), Euclid-Mullin, abc (Wikipedia) | Pages opened | Exist | none |
| Hardy and Wright; Mihailescu; Zsigmondy; Frey-Ribet-Wiles; Fermat's Last Theorem; Cramer model; parity barrier; 2-adic shift conjugacy; Pythagorean gnomons | Not opened | Standard named results, used in their usual sense; not checked against sources | none |
| Research summary of 26 October 2026; working sessions | Not available | Not checked | none |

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
| "In 2019 I helped with a research project with the authors" | Not checkable from the paper | Owner's statement | none |
| `maths.html` descriptions | page | Match the three pages | none |

## Originality

Searches were web searches and OEIS queries with several phrasings. Finding nothing does not show that something is new.

| Item | Search result | Wording on the page |
|---|---|---|
| Goldbach ancestry by distance | No prior statement found | "No prior statement ... was found": supported |
| The +4 skip | Not in A343974, Puzzle 1040, Pandey, Sahu or OEIS text queries | "The +4 skip itself was not found": supported. Fix the description of Pandey (C6) |
| Theorem 1.9 | Characterization and converse already posted on Puzzle 1040 (2021) | Needs credit (C1) |
| d(E) of section 1.3 | No prior statement found | Supported |
| Statement 1.16 | Dubner's Conjecture 3a | Attribution missing (C3) |
| Twin primes between consecutive Euclid numbers | Nothing found (web, MathWorld, OEIS) | "No prior statement found": supported |
| Primorial splits d + P/d | No OEIS sequence found for the class or its terms; no paper found | "was not found in the literature": supported as a statement about the search |
| Absorption criterion | The g = 1 construction is in Darmon's lecture and standard folklore; the general form with g dividing h not found | "not found written out": supported; cite the g = 1 case (C12) |
| Descent theorem | Not found stated in this form; the reduction is elementary | Page says "likely known in some form": appropriate |
| Lone-prime formulation | No prior statement found, but it is an elementary restatement | "the formulation is new" and "an original formulation" say more than a search can support, and contradict the page's own rule on originality (C13) |
| Counting theorem | No statement of this exact hierarchical version found; it is a direct case of vector partitions with bounded parts and restricted types | The page claims no novelty: appropriate |
| Sum relations and coinciding peak rows | No prior statement found | The page claims no novelty: appropriate |

## Corrections

C1 to C13 were all made on the page, some in different words; `AUDIT.md` gives the final wording. C9 and C10 went further: the page also settles k = 4, and it cites the Lean proofs of Beal and abc with their independent check.

C1. Section 1.2, after Theorem 1.9. Current: "Theorem 1.9 proves half of the conjecture recorded in A343974." Proposed: "G. Kalogeropoulos stated on Prime Puzzles 1040 (2021), with a mod 6 argument, that every E ≡ 2 (mod 6) with E − 3 composite belongs to the sequence; Theorem 1.9 proves this and its converse within that residue class, which settles part of the conjecture recorded in A343974." Source: Puzzle 1040. Also add the puzzle to the references and to the Literature line.

C2. Section 1.1. Current: "are A065978, with values in A155764/A155765." Proposed: "are A065978; in terms of half the spread, the record values are A155764 and they occur at n = E/2 in A155765." Source: the three entries.

C3. Section 1.7. Current: "Already recorded. OEIS A187797 lists the numbers with such a pair of partitions." Proposed: "Already posed. This is Conjecture 3a of H. Dubner, Twin prime conjectures (1999–2000): every multiple of 6 greater than 4,206 is a sum of two middle numbers of twin pairs, which he checked to 2 × 10^10. OEIS A187797 lists the numbers with such a pair of partitions." Also: Status "checked to 1,000,000; the threshold 4,206 came from computation" should add "and agrees with Dubner's"; add Dubner to the Section 7 row and to the section 6 row if it cites sources. Source: Dubner; A243956 (6 x 701 = 4206).

C4. Section 2.3. Current: "counting 1 as a position gives a variant." Proposed: "counting 1 as a position gives OEIS A175248." Source: A175248.

C5. Section 1.8 and the Section 7 row. Current: "was posed by Dubner (see A007534)" and "Open; posed by Dubner and in a 2026 preprint". Proposed: "goes back to Zwillinger (1979) and Dubner (1999–2000; see A007534)" and "Open; posed by Zwillinger (1979) and Dubner". Source: Dubner's introduction; Zwillinger, Math. Comp. 33, p. 1071.

C6. Section 1.2, Literature. Current: "which does not compare partitions of consecutive even numbers or use cousin primes." Proposed: "which does not state this rule or use cousin primes." Source: Pandey v2, Section 4.

C7. Section 2.1. Current: "published short-interval conjectures". Proposed: "proposed short-interval conjectures". Reference current: "On a stricter twin primes conjecture, arXiv 2210.15487." Proposed: "G. Morpurgo, On a stricter twin primes conjecture, and on the Polignac's conjecture in general, arXiv 2210.15487 (2022)." Source: arXiv.

C8. References (completeness). "Power values of power sums: a survey (2023)." to "N. Coppola, M. Curcó-Iranzo, M. Khawaja, V. Patel, Ö. Ülkem, Power values of power sums: a survey (2023)." "An elementary heuristic ..." to "C. Táfula, An elementary heuristic ...". Booker: add "J. Integer Seq. 19 (2016)".

C9. Section 4.1. Current: "of the heavily studied type x2 + C = Dyn, so this case may already be solved." Proposed: "and Ljunggren's results on 1 + Dx² = 4yⁿ (1943) show there is no solution with r ≥ 3." Current Status: "Open as far as checked; the exact family was not found, and a specialist literature review is needed before any claim." Proposed: "Known for k = 3 (Ljunggren); open as far as checked for general k." The computational line, section 6 and Proposition 4.3 wording then describe a known result. If the k = 4 deduction is confirmed, add "k = 4 follows from Darmon and Merel (1997)". Source: arXiv 2001.04736, 2102.07977.

C10. Section 4 (and 5.1, 5.2 on abc). Current: "The conjecture is open; it was posed by Beal". Proposed, for the owner to decide: "It was posed by Beal. A December 2026 preprint claims a proof; it has not been refereed." The same applies to "the abc conjecture" passages that call the area open. Nothing on the page should rely on either claim. Source: links above.

C11. Section 4.2. Add after Family A and Family B: "Both are standard families of solutions with a common factor." Source: Wikipedia, Beal conjecture.

C12. Section 4.3, Context. Current: "Families of non-primitive solutions are well known;" Proposed: "Families of non-primitive solutions are well known, including the construction for pairwise coprime exponents (noted by Darmon, 1997);". Source: Darmon.

C13. Section 4.4. Current: "Statement 4.6 is an original formulation but mathematically equivalent to Beal's conjecture" and "Known problem (equivalent to Beal's conjecture); the formulation is new." Proposed: "Statement 4.6 is the author's formulation, mathematically equivalent to Beal's conjecture" and "Known problem (equivalent to Beal's conjecture); no prior statement of this formulation was found."
