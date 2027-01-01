import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.PrimeCounting
import MathResearch.NumberTheory.Counterexamples
import MathResearch.NumberTheory.Euclid
import MathResearch.NumberTheory.SplitDensity

/-!
# The remaining results of the research notes
-/

namespace MathResearch

open Finset Filter Topology Asymptotics

/-! ### Proposition 1.3(b): primary representations -/

/-- Definition 1.1: the pair `b` is reached from the pair `a` by adding a non-negative multiple
of 2 to each component. -/
def ReachedFrom (a b : ℕ × ℕ) : Prop := ∃ i j : ℕ, b.1 = a.1 + 2 * i ∧ b.2 = a.2 + 2 * j

/-- Definition 1.2 at one `E`: `x` is a Goldbach pair of `E`, reached from an earlier primary
pair, at the least distance among all such. Any tie-break rule picks one such `x`. -/
def IsPrimaryAt (sel : ℕ → ℕ × ℕ) (E : ℕ) (x : ℕ × ℕ) : Prop :=
  IsGoldbachPair E x.1 x.2 ∧ ∃ E₀, Even E₀ ∧ 6 ≤ E₀ ∧ E₀ < E ∧ ReachedFrom (sel E₀) x ∧
    ∀ E₁ y, Even E₁ → 6 ≤ E₁ → E₁ < E → IsGoldbachPair E y.1 y.2 → ReachedFrom (sel E₁) y →
      twiceDist (sel E₀).1 (sel E₀).2 x.1 x.2 ≤ twiceDist (sel E₁).1 (sel E₁).2 y.1 y.2

/-- Definition 1.2: every even `E ≥ 6` receives a primary representation, starting with
`6 = 3 + 3`. -/
def IsPrimarySelection (sel : ℕ → ℕ × ℕ) : Prop :=
  sel 6 = (3, 3) ∧ ∀ E, Even E → 8 ≤ E → IsPrimaryAt sel E (sel E)

/-- Proposition 1.3(b), first sentence: every Goldbach pair of an even `E ≥ 6` is reached from
`3 + 3`. The prime 2 occurs only in `2 + 2 = 4`, so both components are odd and at least 3. -/
theorem reachedFrom_three_three {E p q : ℕ} (hE : Even E) (h6 : 6 ≤ E)
    (h : IsGoldbachPair E p q) : ReachedFrom (3, 3) (p, q) := by
  obtain ⟨hp, hq, hpq, hsum⟩ := h
  obtain ⟨m, hm⟩ := hE
  have hp2 := hp.two_le
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · rcases hq.eq_two_or_odd with h' | h' <;> omega
    · exact h
  have hq2 := hq.eq_two_or_odd
  exact ⟨(p - 3) / 2, (q - 3) / 2, by dsimp only; omega, by dsimp only; omega⟩

/-- Whatever was selected before, provided 6 received `3 + 3`, a Goldbach pair of `E` gives at
least one minimizing pair for the tie-break to choose from. -/
theorem exists_isPrimaryAt {sel : ℕ → ℕ × ℕ} {E p q : ℕ} (h6 : sel 6 = (3, 3)) (hE : Even E)
    (h8 : 8 ≤ E) (h : IsGoldbachPair E p q) : ∃ x, IsPrimaryAt sel E x := by
  classical
  let P : ℕ → Prop := fun d => ∃ E₀ x, Even E₀ ∧ 6 ≤ E₀ ∧ E₀ < E ∧ IsGoldbachPair E x.1 x.2 ∧
    ReachedFrom (sel E₀) x ∧ (twiceDist (sel E₀).1 (sel E₀).2 x.1 x.2).toNat = d
  have hP : ∃ d, P d :=
    ⟨_, 6, (p, q), ⟨3, rfl⟩, le_rfl, by omega, h,
      h6 ▸ reachedFrom_three_three hE (by omega) h, rfl⟩
  obtain ⟨E₀, x, he, h60, hlt, hx, hr, hd⟩ := Nat.find_spec hP
  refine ⟨x, hx, E₀, he, h60, hlt, hr, fun E₁ y he1 h61 hlt1 hy hr1 => ?_⟩
  have hmin : Nat.find hP ≤ (twiceDist (sel E₁).1 (sel E₁).2 y.1 y.2).toNat :=
    Nat.find_min' hP ⟨E₁, y, he1, h61, hlt1, hy, hr1, rfl⟩
  have nonneg : ∀ a b c d, 0 ≤ twiceDist a b c d := fun a b c d =>
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have n0 := nonneg (sel E₀).1 (sel E₀).2 x.1 x.2
  have n1 := nonneg (sel E₁).1 (sel E₁).2 y.1 y.2
  omega

theorem isPrimaryAt_congr {sel sel' : ℕ → ℕ × ℕ} {E : ℕ} {x : ℕ × ℕ}
    (h : ∀ E' < E, sel E' = sel' E') (hx : IsPrimaryAt sel E x) : IsPrimaryAt sel' E x := by
  obtain ⟨hg, E₀, he, h6, hlt, hr, hmin⟩ := hx
  refine ⟨hg, E₀, he, h6, hlt, h E₀ hlt ▸ hr, fun E₁ y he1 h61 hlt1 hy hr1 => ?_⟩
  rw [← h E₀ hlt, ← h E₁ hlt1]
  exact hmin E₁ y he1 h61 hlt1 hy (h E₁ hlt1 ▸ hr1)

/-- One selection, built by recursion on `E`. -/
noncomputable def primaryRec (E : ℕ) : ℕ × ℕ :=
  if E ≤ 6 then (3, 3) else
    Classical.epsilon (IsPrimaryAt (fun E' => if _h : E' < E then primaryRec E' else (3, 3)) E)
termination_by E

/-- A primary selection is a selection in the sense used for Proposition 1.3(a). -/
theorem IsPrimarySelection.isSelection {sel : ℕ → ℕ × ℕ} (h : IsPrimarySelection sel) (N : ℕ) :
    IsSelection sel N := by
  intro E hE h6 _
  by_cases h8 : 8 ≤ E
  · exact (h.2 E hE h8).1
  · obtain ⟨m, hm⟩ := hE
    obtain rfl : E = 6 := by omega
    rw [h.1]
    exact ⟨Nat.prime_three, Nat.prime_three, le_rfl, rfl⟩

/-- Proposition 1.3(b), second sentence: every even `E ≥ 6` receives a primary representation if
and only if every even `E ≥ 6` has a Goldbach pair. "Receives" is read as: there is a choice of
primary representations for all even `E ≥ 6` obeying Definition 1.2. The tie-break is free. -/
theorem exists_primarySelection_iff_goldbach :
    (∃ sel, IsPrimarySelection sel) ↔ ∀ E, Even E → 6 ≤ E → ∃ p q, IsGoldbachPair E p q := by
  constructor
  · rintro ⟨sel, h⟩ E hE h6
    exact ⟨_, _, h.isSelection (E + 1) E hE h6 (by omega)⟩
  · intro hG
    have h6 : primaryRec 6 = (3, 3) := by rw [primaryRec]; simp
    refine ⟨primaryRec, h6, fun E hE h8 => ?_⟩
    obtain ⟨p, q, hpq⟩ := hG E hE (by omega)
    set s : ℕ → ℕ × ℕ := fun E' => if _h : E' < E then primaryRec E' else (3, 3) with hs
    have hagree : ∀ E' < E, s E' = primaryRec E' := fun E' h => by simp [hs, h]
    have hex : ∃ x, IsPrimaryAt s E x :=
      exists_isPrimaryAt (by rw [hagree 6 (by omega), h6]) hE h8 hpq
    have he : primaryRec E = Classical.epsilon (IsPrimaryAt s E) := by
      rw [primaryRec, ite_eq_right (by omega : ¬ E ≤ 6)]
    rw [he]
    exact isPrimaryAt_congr hagree (Classical.epsilon_spec hex)

/-! ### Section 1.2: the cousin rule -/

/-- The cousin rule at `E`: some Goldbach pair of `E` has a component `c` with `c + 4` prime. -/
def HasCousinComponent (E : ℕ) : Prop :=
  ∃ p q, IsGoldbachPair E p q ∧ ((p + 4).Prime ∨ (q + 4).Prime)

theorem hasCousinComponent_of {E c d : ℕ} (hc : c.Prime) (hd : d.Prime) (h : c + d = E)
    (h4 : (c + 4).Prime) : HasCousinComponent E := by
  rcases le_total c d with hle | hle
  · exact ⟨c, d, ⟨hc, hd, hle, h⟩, Or.inl h4⟩
  · exact ⟨d, c, ⟨hd, hc, hle, by omega⟩, Or.inr h4⟩

/-- Section 1.2, remark: for `E ≡ 4 (mod 6)` with `E ≥ 6` (so `E ≥ 10`) the cousin rule fails
exactly when `E - 3` is composite. -/
theorem cousin_fails_iff {E : ℕ} (hmod : E % 6 = 4) (h6 : 6 ≤ E) :
    ¬ HasCousinComponent E ↔ IsComposite (E - 3) := by
  constructor
  · intro h
    refine ⟨by omega, fun hprime => h ?_⟩
    exact hasCousinComponent_of Nat.prime_three hprime (by omega) (by norm_num)
  · rintro ⟨-, hnp⟩ ⟨p, q, ⟨hp, hq, -, hsum⟩, h4⟩
    have key : ∀ c d, c.Prime → d.Prime → c + d = E → (c + 4).Prime → False := by
      intro c d hc hd hs hc4
      have hc2 := hc.two_le
      rcases Nat.lt_or_ge 3 c with h3 | h3
      · have hm := cousin_mod_six hc hc4 h3
        have hd3 := prime_eq_three hd (by omega)
        exact hnp (by rwa [show E - 3 = c by omega])
      · interval_cases c
        · norm_num at hc4
        · exact hnp (by rwa [show E - 3 = d by omega])
    rcases h4 with h4 | h4
    · exact key p q hp hq hsum h4
    · exact key q p hq hp (by omega) h4

/-- Section 1.2, remark: the first failure of the cousin rule is at 28; every even `E` from 6 to
26 passes. -/
theorem cousin_first_failure :
    ¬ HasCousinComponent 28 ∧ ∀ E, Even E → 6 ≤ E → E < 28 → HasCousinComponent E := by
  refine ⟨(cousin_fails_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩, ?_⟩
  intro E hE h6 h28
  have w : ∀ c d, c + d = E → c.Prime → d.Prime → (c + 4).Prime → HasCousinComponent E :=
    fun c d h hc hd h4 => hasCousinComponent_of hc hd h h4
  obtain ⟨m, hm⟩ := hE
  have h3 : 3 ≤ m := by omega
  have h13 : m ≤ 13 := by omega
  obtain rfl : E = 2 * m := by omega
  interval_cases m
  · exact w 3 3 rfl (by norm_num) (by norm_num) (by norm_num)
  · exact w 3 5 rfl (by norm_num) (by norm_num) (by norm_num)
  · exact w 3 7 rfl (by norm_num) (by norm_num) (by norm_num)
  · exact w 7 5 rfl (by norm_num) (by norm_num) (by norm_num)
  · exact w 3 11 rfl (by norm_num) (by norm_num) (by norm_num)
  · exact w 3 13 rfl (by norm_num) (by norm_num) (by norm_num)
  · exact w 7 11 rfl (by norm_num) (by norm_num) (by norm_num)
  · exact w 3 17 rfl (by norm_num) (by norm_num) (by norm_num)
  · exact w 3 19 rfl (by norm_num) (by norm_num) (by norm_num)
  · exact w 7 17 rfl (by norm_num) (by norm_num) (by norm_num)
  · exact w 3 23 rfl (by norm_num) (by norm_num) (by norm_num)

/-! ### Proposition 1.12(a) -/

/-- A two-component move: a Goldbach pair `(p, q)` of `E`, `p` moved down `i` steps of 2 and `q`
moved down `j` steps, with at least one moved component a lower twin; `k = i + j` is its cost. -/
def TwoMove (E k : ℕ) : Prop :=
  ∃ p q i j, IsGoldbachPair E p q ∧ 2 * i ≤ p ∧ 2 * j ≤ q ∧
    (IsLowerTwin (p - 2 * i) ∨ IsLowerTwin (q - 2 * j)) ∧ i + j = k

/-- A two-component move contains a one-component move that costs no more. -/
theorem reachesTwin_of_twoMove {E k : ℕ} (h : TwoMove E k) : ∃ l ≤ k, ReachesTwin E l := by
  obtain ⟨p, q, i, j, ⟨hp, hq, -, hsum⟩, hi, hj, ht | ht, rfl⟩ := h
  · exact ⟨i, by omega, p, q, hp, hq, hsum, hi, ht⟩
  · exact ⟨j, by omega, q, p, hq, hp, by omega, hj, ht⟩

theorem twoMove_of_reachesTwin {E k : ℕ} (h : ReachesTwin E k) : TwoMove E k := by
  obtain ⟨c, c', hc, hc', hsum, hk, ht⟩ := h
  rcases le_total c c' with hle | hle
  · exact ⟨c, c', k, 0, ⟨hc, hc', hle, hsum⟩, hk, by omega, Or.inl ht, by omega⟩
  · exact ⟨c', c, 0, k, ⟨hc', hc, hle, by omega⟩, by omega, hk, Or.inr ht, by omega⟩

/-- Proposition 1.12(a): moving both components never gives less than `d(E)`. -/
theorem backShift_le_of_twoMove {E k : ℕ} (h : TwoMove E k) : backShift E ≤ k := by
  obtain ⟨l, hl, hr⟩ := reachesTwin_of_twoMove h
  exact (Nat.sInf_le (s := {k | ReachesTwin E k}) hr).trans hl

/-- Proposition 1.12(a), "so moving one component is enough": the least cost over two-component
moves equals `d(E)`. (Both sides are 0 by convention if there is no move at all.) -/
theorem sInf_twoMove_eq_backShift (E : ℕ) : sInf {k | TwoMove E k} = backShift E := by
  rcases Set.eq_empty_or_nonempty {k | TwoMove E k} with h | h
  · have h' : {k | ReachesTwin E k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk =>
        Set.eq_empty_iff_forall_notMem.1 h k (twoMove_of_reachesTwin hk)
    rw [backShift, h, h']
  · obtain ⟨l, -, hl⟩ := reachesTwin_of_twoMove h.some_mem
    have hne : {k | ReachesTwin E k}.Nonempty := ⟨l, hl⟩
    exact le_antisymm (Nat.sInf_le (twoMove_of_reachesTwin (Nat.sInf_mem hne)))
      (backShift_le_of_twoMove (Nat.sInf_mem h))

/-! ### Conjecture G1 (not on the page) and the sequence of largest even numbers -/

/-- `E` has exactly one Goldbach pair. -/
def HasExactlyOnePair (E : ℕ) : Prop := ∃! x : ℕ × ℕ, IsGoldbachPair E x.1 x.2

theorem hasExactlyOnePair_twelve : HasExactlyOnePair 12 := by
  refine ⟨(5, 7), ⟨by norm_num, by norm_num, by norm_num, rfl⟩, ?_⟩
  rintro ⟨p, q⟩ ⟨hp, hq, hle, hsum⟩
  dsimp only at hp hq hle hsum
  have h6 : p ≤ 6 := by omega
  obtain rfl : q = 12 - p := by omega
  interval_cases p <;> first | rfl | (exfalso; revert hp hq; norm_num)

/-- Not on the page: G1 is equivalent to Goldbach's conjecture together with the statement that
12 is the largest even number with exactly one Goldbach pair. That 12 has exactly one pair is proved
(`hasExactlyOnePair_twelve`), so it is no extra assumption. -/
theorem twoPairs_iff_goldbach_and_twelve :
    TwoPairsConjecture ↔
      (∀ E, Even E → 2 < E → ∃ p q, IsGoldbachPair E p q) ∧
        IsGreatest {E | Even E ∧ HasExactlyOnePair E} 12 := by
  have h12 : (12 : ℕ) ∈ {E | Even E ∧ HasExactlyOnePair E} := ⟨⟨6, rfl⟩, hasExactlyOnePair_twelve⟩
  constructor
  · intro h
    refine ⟨fun E hE h2 => ?_, h12, ?_⟩
    · by_cases hbig : 12 < E
      · obtain ⟨p, q, -, -, hpq, -⟩ := h E hE hbig
        exact ⟨p, q, hpq⟩
      · obtain ⟨m, hm⟩ := hE
        have h1 : 2 ≤ m := by omega
        have h6 : m ≤ 6 := by omega
        obtain rfl : E = m + m := hm
        interval_cases m
        · exact ⟨2, 2, by norm_num, by norm_num, le_rfl, rfl⟩
        · exact ⟨3, 3, by norm_num, by norm_num, le_rfl, rfl⟩
        · exact ⟨3, 5, by norm_num, by norm_num, by norm_num, rfl⟩
        · exact ⟨3, 7, by norm_num, by norm_num, by norm_num, rfl⟩
        · exact ⟨5, 7, by norm_num, by norm_num, by norm_num, rfl⟩
    · rintro E ⟨hE, x, -, huniq⟩
      by_contra hbig
      obtain ⟨p, q, r, s, hpq, hrs, hne⟩ := h E hE (by omega)
      have e1 := huniq (p, q) hpq
      have e2 := huniq (r, s) hrs
      exact hne (congrArg Prod.fst (e1.trans e2.symm))
  · rintro ⟨hG, -, hmax⟩ E hE hbig
    obtain ⟨p, q, hpq⟩ := hG E hE (by omega)
    by_contra hcon
    have huniq : HasExactlyOnePair E := by
      refine ⟨(p, q), hpq, ?_⟩
      rintro ⟨r, s⟩ hrs
      dsimp only at hrs
      have hr : p = r := by
        by_contra hne
        exact hcon ⟨p, q, r, s, hpq, hrs, hne⟩
      have h1 := hpq.2.2.2
      have h2 := hrs.2.2.2
      exact Prod.ext hr.symm (by dsimp only; omega)
    have := hmax ⟨hE, huniq⟩
    omega

/-! ### Conjecture 2.1 -/

/-- Section 2.1: Conjecture 2.1 implies that there are infinitely many twin primes. -/
theorem infinitely_many_twins_of_between_euclid (h : TwinBetweenEuclidConjecture) (N : ℕ) :
    ∃ t, N < t ∧ IsLowerTwin t := by
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (max N 3)
  have hex : ∃ q, p < q ∧ q.Prime := by
    obtain ⟨q, hq, hq'⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, by omega, hq'⟩
  obtain ⟨hpq, hq⟩ := Nat.find_spec hex
  obtain ⟨t, ht, hlt, -⟩ := h p (Nat.find hex) (by omega) hp hq hpq fun r hr hbet =>
    Nat.find_min hex hbet.2 ⟨hbet.1, hr⟩
  have hle : p ≤ primorial p :=
    Nat.le_of_dvd (primorial_pos p) (hp.dvd_primorial_iff.2 le_rfl)
  exact ⟨t, by omega, ht⟩

/-! ### Primes up to a Euclid number -/

theorem primeCounting_nth_pred {n : ℕ} (hn : 1 ≤ n) :
    Nat.primeCounting (Nat.nth Nat.Prime (n - 1)) = n := by
  rw [Nat.primeCounting, Nat.primeCounting',
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
  omega

theorem nth_pred_le_primorialK {n : ℕ} (hn : 1 ≤ n) :
    Nat.nth Nat.Prime (n - 1) ≤ primorialK n :=
  Nat.le_of_dvd (primorialK_pos n)
    (dvd_prod_of_mem (Nat.nth Nat.Prime) (mem_range.2 (by omega)))

/-- Not on the page: `R_n = π(E_n) - n`, with `E_n = P_n + 1`, is the number of primes in
`(p_n, E_n]`. Here `p_n` is `Nat.nth Nat.Prime (n - 1)` and `n ≥ 1`. -/
theorem primeCounting_euclid_sub {n : ℕ} (hn : 1 ≤ n) :
    Nat.primeCounting (primorialK n + 1) - n =
      #{r ∈ Ioc (Nat.nth Nat.Prime (n - 1)) (primorialK n + 1) | r.Prime} := by
  have hle := nth_pred_le_primorialK hn
  have h1 := primeCounting_nth_pred hn
  set p := Nat.nth Nat.Prime (n - 1)
  set E := primorialK n + 1 with hE
  have hsplit : range (E + 1) = range (p + 1) ∪ Ioc p E := by
    ext r
    simp only [mem_range, mem_union, mem_Ioc]
    omega
  have hdisj : Disjoint (range (p + 1)) (Ioc p E) := by
    rw [disjoint_left]
    intro r hr hr'
    simp only [mem_range, mem_Ioc] at hr hr'
    omega
  have h2 : Nat.primeCounting E = Nat.primeCounting p + #{r ∈ Ioc p E | r.Prime} := by
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
  omega

theorem two_pow_le_primorialK (n : ℕ) : 2 ^ n ≤ primorialK n := by
  have := pow_card_le_prod (range n) (Nat.nth Nat.Prime) 2 fun i _ =>
    (Nat.prime_nth_prime i).two_le
  rwa [card_range] at this

/-- Not on the page: assuming the prime number theorem, `R_n ∼ E_n / log E_n`. -/
theorem tendsto_primes_after_euclid
    (pnt : Tendsto (fun x : ℕ => (Nat.primeCounting x : ℝ) * Real.log x / x) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => ((Nat.primeCounting (primorialK n + 1) - n : ℕ) : ℝ) /
      (((primorialK n + 1 : ℕ) : ℝ) / Real.log ((primorialK n + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
  have hE : Tendsto (fun n => primorialK n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => (lt_primorialK n).le.trans (Nat.le_succ _)) tendsto_id
  have hmain := pnt.comp hE
  have hlog : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hsq : Tendsto (fun n => Real.log ((primorialK n + 1 : ℕ) : ℝ) ^ 2 /
      ((primorialK n + 1 : ℕ) : ℝ) / Real.log 2) atTop (𝓝 0) := by
    simpa using (hlog.comp (tendsto_natCast_atTop_atTop.comp hE)).div_const (Real.log 2)
  have herr : Tendsto (fun n : ℕ => (n : ℝ) * Real.log ((primorialK n + 1 : ℕ) : ℝ) /
      ((primorialK n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hsq
    · have : (0 : ℝ) ≤ Real.log ((primorialK n + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
      positivity
    · set E : ℝ := ((primorialK n + 1 : ℕ) : ℝ) with hEdef
      have hpow : (2 : ℝ) ^ n ≤ E := by
        rw [hEdef]
        exact_mod_cast (two_pow_le_primorialK n).trans (Nat.le_succ _)
      have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
      have hn : (n : ℝ) * Real.log 2 ≤ Real.log E := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow
      have hL : 0 ≤ Real.log E := le_trans (by positivity) hn
      have hE0 : (0 : ℝ) < E := lt_of_lt_of_le (by positivity) hpow
      have hn' : (n : ℝ) ≤ Real.log E / Real.log 2 := (le_div_iff₀ h2).2 hn
      calc (n : ℝ) * Real.log E / E ≤ Real.log E / Real.log 2 * Real.log E / E := by gcongr
        _ = Real.log E ^ 2 / E / Real.log 2 := by ring
  have h := hmain.sub herr
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle : n ≤ Nat.primeCounting (primorialK n + 1) :=
    (primeCounting_nth_pred hn).symm.le.trans
      (Nat.monotone_primeCounting ((nth_pred_le_primorialK hn).trans (Nat.le_succ _)))
  simp only [Function.comp_apply]
  rw [Nat.cast_sub hle, div_div_eq_mul_div]
  ring

/-! ### Theorem 3.3: the class has at most `N^(o(1))` members up to `N` -/

/-- The counting step: for `N ≥ 2` there is a `K` with `P_K ≤ N^2 / 4` such that the class has
at most `2^(K+1)` members up to `N`. -/
theorem card_splitClass_le_two_pow {N : ℕ} (hN : 2 ≤ N) :
    ∃ K, (splitClassUpTo N).card ≤ 2 ^ (K + 1) ∧ 4 * primorialK K ≤ N ^ 2 := by
  classical
  set K := Nat.findGreatest (fun k => 4 * primorialK k ≤ N ^ 2) (N ^ 2) with hK
  have h0 : 4 * primorialK 0 ≤ N ^ 2 := by
    have := Nat.pow_le_pow_left hN 2
    simpa [primorialK] using this
  have hspec : 4 * primorialK K ≤ N ^ 2 :=
    Nat.findGreatest_spec (P := fun k => 4 * primorialK k ≤ N ^ 2) (Nat.zero_le _) h0
  have hsub : splitClassUpTo N ⊆ (range (K + 1)).biUnion fun k =>
      (primorialK k).divisors.image (split (primorialK k)) := by
    intro q hq
    simp only [splitClassUpTo, mem_filter, mem_range] at hq
    obtain ⟨hqN, -, n, -, d, hd, rfl⟩ := hq
    have h4 := four_mul_le_split_sq hd
    rw [primorial_eq_primorialK] at hd h4 hqN ⊢
    set k := Nat.count Nat.Prime (n + 1)
    have hle : 4 * primorialK k ≤ N ^ 2 := h4.trans (Nat.pow_le_pow_left (by omega) 2)
    have hkK : k ≤ K := Nat.le_findGreatest (by have := lt_primorialK k; omega) hle
    exact mem_biUnion.2 ⟨k, mem_range.2 (by omega),
      mem_image_of_mem _ (Nat.mem_divisors.2 ⟨hd, (primorialK_pos k).ne'⟩)⟩
  refine ⟨K, ?_, hspec⟩
  calc (splitClassUpTo N).card ≤ _ := card_le_card hsub
    _ ≤ ∑ k ∈ range (K + 1), ((primorialK k).divisors.image (split (primorialK k))).card :=
        card_biUnion_le
    _ ≤ ∑ k ∈ range (K + 1), 2 ^ k :=
        sum_le_sum fun k _ => card_image_le.trans (card_divisors_primorialK_le k)
    _ ≤ 2 ^ (K + 1) := (Nat.geomSum_lt le_rfl fun k hk => mem_range.1 hk).le

/-- `M^k` is at most a constant times `P_k`, for every base `M`. -/
theorem pow_le_const_mul_primorialK (M k : ℕ) (hM : 1 ≤ M) :
    M ^ k ≤ M ^ M * primorialK k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact Nat.mul_pos (Nat.pow_pos hM) (primorialK_pos 0)
  | succ k ih =>
    rcases Nat.lt_or_ge k M with hk | hk
    · calc M ^ (k + 1) ≤ M ^ M * 1 := by
            rw [mul_one]; exact Nat.pow_le_pow_right hM hk
        _ ≤ _ := Nat.mul_le_mul_left _ (primorialK_pos _)
    · rw [pow_succ, primorialK, prod_range_succ, ← primorialK, ← mul_assoc]
      exact Nat.mul_le_mul ih (le_trans (by omega) (Nat.add_two_le_nth_prime k))

theorem splitClassUpTo_one : splitClassUpTo 1 = ∅ := by
  classical
  refine filter_eq_empty_iff.2 fun q hq h => ?_
  rw [mem_range] at hq
  have := h.1.two_le
  omega

/-- Theorem 3.3, "`𝒞_B` has at most `N^(o(1))` members below `N`": for every `ε > 0` there is a
constant `C` with at most `C N^ε` members up to `N`, for all `N ≥ 1`. -/
theorem card_splitClass_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ((splitClassUpTo N).card : ℝ) ≤ C * (N : ℝ) ^ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  have hmε : 2 ≤ (m : ℝ) * ε := ((div_lt_iff₀ hε).1 hm).le
  set M := 2 ^ m with hM
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  refine ⟨((M ^ (M + 1) : ℕ) : ℝ), fun N hN => ?_⟩
  have hC1 : (1 : ℝ) ≤ ((M ^ (M + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hM1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases Nat.lt_or_ge N 2 with h2 | h2
  · obtain rfl : N = 1 := by omega
    rw [splitClassUpTo_one]
    simp
  obtain ⟨K, hcard, hK⟩ := card_splitClass_le_two_pow h2
  have key : (splitClassUpTo N).card ^ m ≤ M ^ (M + 1) * N ^ 2 := by
    calc (splitClassUpTo N).card ^ m ≤ (2 ^ (K + 1)) ^ m := Nat.pow_le_pow_left hcard m
      _ = M * M ^ K := by rw [← pow_mul, mul_comm (K + 1), pow_mul, ← hM, pow_succ']
      _ ≤ M * (M ^ M * primorialK K) :=
          Nat.mul_le_mul_left _ (pow_le_const_mul_primorialK M K hM1)
      _ = M ^ (M + 1) * primorialK K := by rw [pow_succ']; ring
      _ ≤ M ^ (M + 1) * N ^ 2 := Nat.mul_le_mul_left _ (by omega)
  have keyr : ((splitClassUpTo N).card : ℝ) ^ m ≤ ((M ^ (M + 1) : ℕ) : ℝ) * (N : ℝ) ^ 2 := by
    exact_mod_cast key
  refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) hm0.ne').1 (keyr.trans ?_)
  rw [mul_pow]
  refine mul_le_mul (le_self_pow₀ hC1 hm0.ne') ?_ (by positivity) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast (N : ℝ) 2]
  exact Real.rpow_le_rpow_of_exponent_le hNr (by rw [mul_comm]; exact_mod_cast hmε)

/-- The same bound in `O` notation. -/
theorem card_splitClass_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => ((splitClassUpTo N).card : ℝ)) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε := by
  obtain ⟨C, hC⟩ := card_splitClass_le_rpow hε
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hC N hN

theorem factorial_le_primorialK (k : ℕ) : k.factorial ≤ primorialK k := by
  rw [← prod_range_add_one_eq_factorial]
  exact prod_le_prod fun i _ => le_trans (by omega) (Nat.add_two_le_nth_prime i)

/-- Theorem 3.3, the sharper form `N^(O(1 / log log N))`: for all large `N` the class has at most
`N^(9 / log log N)` members up to `N`. -/
theorem card_splitClass_le_rpow_log_log :
    ∀ᶠ N : ℕ in atTop,
      ((splitClassUpTo N).card : ℝ) ≤ (N : ℝ) ^ (9 / Real.log (Real.log N)) := by
  have hL : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h4 : ∀ᶠ x : ℝ in atTop, 4 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4)
  have hsqrt : ∀ᶠ x : ℝ in atTop, Real.log x ≤ Real.sqrt x := by
    have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound one_pos
    filter_upwards [h, eventually_ge_atTop 1] with x hx h1
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg h1),
      Real.norm_of_nonneg (by positivity), ← Real.sqrt_eq_rpow] at hx
    exact hx
  filter_upwards [hL.eventually h4, hL.eventually hsqrt, hL.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 2] with N h4 hsqrt h1 h2
  obtain ⟨K, hcard, hK⟩ := card_splitClass_le_two_pow h2
  set L := Real.log N with hLdef
  set l := Real.log L with hldef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl0 : 0 < l := by linarith
  have hs0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.2 h1
  have hsl : Real.sqrt L ≤ L / l := by
    rw [le_div_iff₀ hl0]
    exact (mul_le_mul_of_nonneg_left hsqrt hs0).trans_eq hss
  have hKL : (K : ℝ) ≤ 8 * (L / l) := by
    rcases le_or_gt (K : ℝ) (Real.sqrt L) with h | h
    · linarith
    have hK0 : (0 : ℝ) < K := lt_of_le_of_lt hs0 h
    have hfac : (K : ℝ) * Real.log K - K ≤ 2 * L := by
      have h5 : (K : ℝ) ^ K / K.factorial ≤ Real.exp K :=
        Real.pow_div_factorial_le_exp _ hK0.le K
      rw [div_le_iff₀ (by positivity)] at h5
      have h6 : K.factorial ≤ N ^ 2 := by
        have := factorial_le_primorialK K
        omega
      have h7 : (K : ℝ) ^ K ≤ Real.exp K * (N : ℝ) ^ 2 :=
        h5.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h6) (Real.exp_pos _).le)
      have h8 := Real.log_le_log (by positivity) h7
      rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_pow, ← hLdef] at h8
      push_cast at h8
      linarith
    have hlogK : l / 2 ≤ Real.log K := by
      have := Real.log_le_log (by linarith) h.le
      rwa [Real.log_sqrt (by linarith), ← hldef] at this
    have h9 : (K : ℝ) * (l / 4) ≤ 2 * L := by
      refine le_trans ?_ hfac
      have := mul_le_mul_of_nonneg_left (show l / 4 ≤ Real.log K - 1 by linarith) hK0.le
      linarith
    rw [← mul_div_assoc, le_div_iff₀ hl0]
    linarith
  have hfinal : ((K : ℝ) + 1) * Real.log 2 ≤ L * (9 / l) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)
      linarith
    have h10 : ((K : ℝ) + 1) * Real.log 2 ≤ ((K : ℝ) + 1) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    have h11 : L * (9 / l) = 9 * (L / l) := by ring
    linarith
  calc ((splitClassUpTo N).card : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by exact_mod_cast hcard
    _ = Real.exp (((K : ℝ) + 1) * Real.log 2) := by
        rw [← Nat.cast_add_one, Real.exp_natCast_mul, Real.exp_log two_pos]
    _ ≤ Real.exp (L * (9 / l)) := Real.exp_le_exp.2 hfinal
    _ = (N : ℝ) ^ (9 / l) := by rw [Real.rpow_def_of_pos hN0]

end MathResearch
