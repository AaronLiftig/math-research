import Mathlib.Algebra.Order.Field.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import MathResearch.NumberTheory.PrimorialSplits

/-!
# Density 1 in Theorem 3.3 (research notes, section 3.2)

The finite form is `card_splitClass_pow_six_le`: the number `c` of members of `𝒞_B` up to `N`
satisfies `c^6 ≤ C N^2`, so `c ≤ C' N^(1/3)`. This is weaker than the page's `N^(o(1))` and is
enough: the sums of two members number at most `c^2 ≤ C'^2 N^(2/3) = o(N)`.
-/

open Finset Filter Topology

namespace MathResearch

/-- The page's `P_k`, the product of the first `k` primes. -/
noncomputable def primorialK (k : ℕ) : ℕ := ∏ i ∈ range k, Nat.nth Nat.Prime i

/-- The product of the primes up to `n` is `P_k` with `k` the number of primes up to `n`. -/
theorem primorial_eq_primorialK (n : ℕ) :
    primorial n = primorialK (Nat.count Nat.Prime (n + 1)) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [Nat.count_succ]
    unfold primorial at ih ⊢
    rw [range_add_one, filter_insert]
    split_ifs with hp
    · rw [prod_insert (by simp), ih, primorialK, primorialK, prod_range_succ, Nat.nth_count hp,
        mul_comm]
    · rw [ih, add_zero]

/-- `P_k` is positive. -/
theorem primorialK_pos (k : ℕ) : 0 < primorialK k :=
  prod_pos fun i _ => (Nat.prime_nth_prime i).pos

/-- `k < P_k`, which bounds the `k` that matter below `N`. -/
theorem lt_primorialK (k : ℕ) : k < primorialK k := by
  induction k with
  | zero => exact primorialK_pos 0
  | succ k ih =>
    have h2 := (Nat.prime_nth_prime k).two_le
    rw [primorialK, prod_range_succ, ← primorialK]
    nlinarith

/-- `P_k` has at most `2^k` divisors. -/
theorem card_divisors_primorialK_le (k : ℕ) : (primorialK k).divisors.card ≤ 2 ^ k := by
  induction k with
  | zero => simp [primorialK]
  | succ k ih =>
    have hcop : Nat.Coprime (primorialK k) (Nat.nth Nat.Prime k) := by
      refine Nat.Coprime.prod_left fun i hi => ?_
      refine (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime k)).2 fun h => ?_
      have := Nat.nth_injective Nat.infinite_setOfPred_prime h
      rw [mem_range] at hi
      omega
    rw [primorialK, prod_range_succ, ← primorialK, hcop.card_divisors_mul, pow_succ]
    refine Nat.mul_le_mul ih ?_
    rw [(Nat.prime_nth_prime k).divisors]
    exact card_le_two

/-- From the 19th prime, 67, on, the primes exceed 64. -/
theorem sixty_four_le_nth {i : ℕ} (h : 18 ≤ i) : 64 ≤ Nat.nth Nat.Prime i := by
  have h1 : Nat.count Nat.Prime 67 = 18 := by decide +kernel
  have h2 : Nat.nth Nat.Prime 18 = 67 := h1 ▸ Nat.nth_count (by norm_num : Nat.Prime 67)
  have h3 : Nat.nth Nat.Prime 18 ≤ Nat.nth Nat.Prime i :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime h
  omega

/-- Crude growth bound: `64^k ≤ 64^18 · P_k`. -/
theorem pow_le_primorialK (k : ℕ) : 64 ^ k ≤ 64 ^ 18 * primorialK k := by
  induction k with
  | zero => simp [primorialK]
  | succ k ih =>
    rcases Nat.lt_or_ge k 18 with hk | hk
    · calc 64 ^ (k + 1) ≤ 64 ^ 18 * 1 := by
            rw [mul_one]; exact Nat.pow_le_pow_right (by norm_num) hk
        _ ≤ _ := Nat.mul_le_mul_left _ (primorialK_pos _)
    · rw [pow_succ, primorialK, prod_range_succ, ← primorialK, ← mul_assoc]
      exact Nat.mul_le_mul ih (sixty_four_le_nth hk)

open Classical in
/-- The members of `𝒞_B` up to `N`. -/
noncomputable def splitClassUpTo (N : ℕ) : Finset ℕ := {q ∈ range (N + 1) | InSplitClass q}

/-- Theorem 3.3, counting step in finite form: the number `c` of members of `𝒞_B` up to `N`
satisfies `c^6 ≤ 64^19 N^2`. -/
theorem card_splitClass_pow_six_le (N : ℕ) :
    (splitClassUpTo N).card ^ 6 ≤ 64 ^ 19 * N ^ 2 := by
  classical
  set K := Nat.findGreatest (fun k => 4 * primorialK k ≤ N ^ 2) (N ^ 2) with hK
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
  have hcard : (splitClassUpTo N).card ≤ 2 ^ (K + 1) := by
    calc (splitClassUpTo N).card ≤ _ := card_le_card hsub
      _ ≤ ∑ k ∈ range (K + 1), ((primorialK k).divisors.image (split (primorialK k))).card :=
          card_biUnion_le
      _ ≤ ∑ k ∈ range (K + 1), 2 ^ k :=
          sum_le_sum fun k _ => card_image_le.trans (card_divisors_primorialK_le k)
      _ ≤ 2 ^ (K + 1) := (Nat.geomSum_lt le_rfl fun k hk => mem_range.1 hk).le
  rcases (splitClassUpTo N).eq_empty_or_nonempty with he | ⟨q, hq⟩
  · rw [he]; simp
  have hspec : 4 * primorialK K ≤ N ^ 2 := by
    obtain ⟨k, hk, hk'⟩ := mem_biUnion.1 (hsub hq)
    simp only [splitClassUpTo, mem_filter, mem_range] at hq
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hk'
    have h4 := four_mul_le_split_sq (Nat.mem_divisors.1 hd).1
    have hle : 4 * primorialK k ≤ N ^ 2 := h4.trans (Nat.pow_le_pow_left (by omega) 2)
    exact Nat.findGreatest_spec (P := fun k => 4 * primorialK k ≤ N ^ 2)
      (by have := lt_primorialK k; omega) hle
  calc (splitClassUpTo N).card ^ 6 ≤ (2 ^ (K + 1)) ^ 6 := Nat.pow_le_pow_left hcard 6
    _ = 64 * 64 ^ K := by rw [← pow_mul, mul_comm (K + 1), pow_mul, pow_succ]; ring
    _ ≤ 64 * (64 ^ 18 * primorialK K) := Nat.mul_le_mul_left _ (pow_le_primorialK K)
    _ = 64 ^ 19 * primorialK K := by ring
    _ ≤ 64 ^ 19 * N ^ 2 := Nat.mul_le_mul_left _ (by omega)

/-- The even numbers from 1 to `N`. -/
def evensUpTo (N : ℕ) : Finset ℕ := {E ∈ Icc 1 N | E % 2 = 0}

open Classical in
/-- The even numbers up to `N` that are not a sum of two members of `𝒞_B`. -/
noncomputable def uncoveredUpTo (N : ℕ) : Finset ℕ := {E ∈ evensUpTo N | ¬ SplitCovered E}

open Classical in
/-- The even numbers up to `N` that are a sum of two members of `𝒞_B`. -/
noncomputable def coveredUpTo (N : ℕ) : Finset ℕ := {E ∈ evensUpTo N | SplitCovered E}

/-- There are `N / 2` (rounded down) even numbers from 1 to `N`. -/
theorem card_evensUpTo (N : ℕ) : (evensUpTo N).card = N / 2 := by
  have : evensUpTo N = (Icc 1 (N / 2)).image (2 * ·) := by
    ext E
    simp only [evensUpTo, mem_filter, mem_image, mem_Icc]
    constructor
    · rintro ⟨h, h2⟩
      exact ⟨E / 2, by omega, by omega⟩
    · rintro ⟨j, h, rfl⟩
      omega
  rw [this, card_image_of_injective _ (fun a b h => by simpa using h)]
  simp

/-- Each even number up to `N` is covered or uncovered, not both. -/
theorem card_covered_add_uncovered (N : ℕ) :
    (coveredUpTo N).card + (uncoveredUpTo N).card = N / 2 := by
  classical
  rw [← card_evensUpTo]
  exact card_filter_add_card_filter_not _

/-- Theorem 3.3: the number `s` of covered even numbers up to `N` satisfies `s^3 ≤ 64^19 N^2`. -/
theorem card_covered_pow_three_le (N : ℕ) : (coveredUpTo N).card ^ 3 ≤ 64 ^ 19 * N ^ 2 := by
  classical
  have hsub : coveredUpTo N ⊆
      (splitClassUpTo N ×ˢ splitClassUpTo N).image fun p => p.1 + p.2 := by
    intro E hE
    simp only [coveredUpTo, evensUpTo, mem_filter, mem_Icc] at hE
    obtain ⟨⟨⟨-, hEN⟩, -⟩, a, b, ha, hb, rfl⟩ := hE
    refine mem_image.2 ⟨(a, b), mem_product.2 ⟨?_, ?_⟩, rfl⟩
    · exact mem_filter.2 ⟨mem_range.2 (by omega), ha⟩
    · exact mem_filter.2 ⟨mem_range.2 (by omega), hb⟩
  have h1 : (coveredUpTo N).card ≤ (splitClassUpTo N).card ^ 2 := by
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product, sq]
  calc (coveredUpTo N).card ^ 3 ≤ ((splitClassUpTo N).card ^ 2) ^ 3 := Nat.pow_le_pow_left h1 3
    _ = (splitClassUpTo N).card ^ 6 := by rw [← pow_mul]
    _ ≤ _ := card_splitClass_pow_six_le N

/-- The share of covered even numbers up to `N` tends to 0. -/
theorem tendsto_covered_zero :
    Tendsto (fun N : ℕ => ((coveredUpTo N).card : ℝ) / (evensUpTo N).card) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (27 * 64 ^ 19 / ε ^ 3)
  refine ⟨N₀ + 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hev : (N : ℝ) / 3 ≤ (evensUpTo N).card := by
    rw [card_evensUpTo, div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : N ≤ N / 2 * 3)
  have hevpos : (0 : ℝ) < (evensUpTo N).card := lt_of_lt_of_le (by positivity) hev
  have hcov : ((coveredUpTo N).card : ℝ) ^ 3 ≤ 64 ^ 19 * (N : ℝ) ^ 2 := by
    exact_mod_cast card_covered_pow_three_le N
  have hbig : 27 * 64 ^ 19 < ε ^ 3 * N := by
    have h1 : 27 * 64 ^ 19 / ε ^ 3 < (N : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (by omega : N₀ ≤ N))
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hevpos]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hev hε.le)
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) (hcov.trans_lt ?_)
  have h2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have h3 := mul_lt_mul_of_pos_right hbig h2
  have h4 : (ε * ((N : ℝ) / 3)) ^ 3 = ε ^ 3 * N * (N : ℝ) ^ 2 / 27 := by ring
  rw [h4, lt_div_iff₀ (by norm_num)]
  linarith

/-- Theorem 3.3: the even numbers that are not a sum of two members of `𝒞_B` have density 1 among
the even numbers: (uncovered even numbers up to `N`) / (even numbers up to `N`) tends to 1. -/
theorem uncovered_density_one :
    Tendsto (fun N : ℕ => ((uncoveredUpTo N).card : ℝ) / (evensUpTo N).card) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => 1 - ((coveredUpTo N).card : ℝ) / (evensUpTo N).card) atTop
      (𝓝 (1 - 0)) := tendsto_const_nhds.sub tendsto_covered_zero
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have h1 : ((coveredUpTo N).card : ℝ) + (uncoveredUpTo N).card = (evensUpTo N).card := by
    rw [card_evensUpTo]; exact_mod_cast card_covered_add_uncovered N
  have h2 : ((evensUpTo N).card : ℝ) ≠ 0 := by
    rw [card_evensUpTo]; exact_mod_cast (by omega : N / 2 ≠ 0)
  rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
  linarith

-- `P_3 = 30`; 6 is covered; 4 and 56 are not.
example : primorialK 3 = 30 := by
  have h := primorial_eq_primorialK 5
  rw [show Nat.count Nat.Prime (5 + 1) = 3 by decide +kernel] at h
  rw [← h]; decide +kernel

example : 6 ∈ coveredUpTo 60 := by
  classical
  exact mem_filter.2 ⟨by decide, splitCovered_six_to_fifty_four (by norm_num) (by norm_num)
    (by norm_num)⟩

example : 4 ∈ uncoveredUpTo 60 ∧ 56 ∈ uncoveredUpTo 60 := by
  classical
  exact ⟨mem_filter.2 ⟨by decide, not_splitCovered_four⟩,
    mem_filter.2 ⟨by decide, not_splitCovered_fifty_six⟩⟩

end MathResearch
