import MathResearch.Beal
import MathResearch.NotesRemarks

/-!
# Steps and side remarks that the pages prove or use in passing
-/

namespace MathResearch

open Finset Filter Topology

/-! ### Section 1.7: shifted pairs with `p = 3` -/

/-- Section 1.7: with `p = 3`, shifted pairs occur exactly when `E > 8` and `E - 5` and `E - 3` are
twin primes. -/
theorem shifted_pairs_three_iff {E : ℕ} :
    (∃ q, IsGoldbachPair E 3 q ∧ IsGoldbachPair E (3 + 2) (q - 2)) ↔
      8 < E ∧ IsLowerTwin (E - 5) := by
  constructor
  · rintro ⟨q, ⟨-, hq, h3, hs⟩, ⟨-, hq', h5, hs'⟩⟩
    refine ⟨by omega, ?_, ?_⟩
    · rwa [show E - 5 = q - 2 by omega]
    · rwa [show E - 5 + 2 = q by omega]
  · rintro ⟨h8, h1, h2⟩
    have h4 : E - 5 ≠ 4 := fun h => by rw [h] at h1; revert h1; decide
    refine ⟨E - 3, ⟨Nat.prime_three, ?_, by omega, by omega⟩, ⟨Nat.prime_five, ?_, ?_, by omega⟩⟩
    · rwa [show E - 3 = E - 5 + 2 by omega]
    · rwa [show E - 3 - 2 = E - 5 by omega]
    · omega

/-! ### Section 3.1: the number of splits -/

/-- `P_k` with its factor 2 taken out: `P_(k+1) = 2 m` with `m` odd. -/
theorem primorialK_succ_eq (k : ℕ) : ∃ m, primorialK (k + 1) = m * 2 ∧ Nat.Coprime m 2 := by
  refine ⟨∏ i ∈ range k, Nat.nth Nat.Prime (i + 1), ?_, ?_⟩
  · rw [primorialK, prod_range_succ', Nat.nth_prime_zero_eq_two]
  · refine Nat.Coprime.prod_left fun i _ => ?_
    refine (Nat.coprime_primes (Nat.prime_nth_prime _) Nat.prime_two).2 fun h => ?_
    rw [← Nat.nth_prime_zero_eq_two] at h
    have := Nat.nth_injective Nat.infinite_setOfPred_prime h
    omega

/-- Section 3.1: for `k ≥ 1` the divisors of `P_k` give at most `2^(k-1)` distinct splits, because
`d` and `P_k / d` give the same one and exactly one of them is odd. -/
theorem card_splits_le {k : ℕ} (hk : 1 ≤ k) :
    ((primorialK k).divisors.image (split (primorialK k))).card ≤ 2 ^ (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m, hm, hodd⟩ := primorialK_succ_eq k
  have hP := primorialK_pos (k + 1)
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hsub : (primorialK (k + 1)).divisors.image (split (primorialK (k + 1))) ⊆
      m.divisors.image (split (primorialK (k + 1))) := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hs
    have hdP := (Nat.mem_divisors.1 hd).1
    by_cases h2 : 2 ∣ d
    · obtain ⟨e, rfl⟩ := h2
      have he : e ∣ m := by
        rw [hm, mul_comm m 2] at hdP
        exact Nat.dvd_of_mul_dvd_mul_left two_pos hdP
      refine mem_image.2 ⟨primorialK (k + 1) / (2 * e), Nat.mem_divisors.2 ⟨?_, hm0⟩,
        split_symm hP hdP⟩
      rw [hm, mul_comm m 2, Nat.mul_div_mul_left _ _ two_pos]
      exact Nat.div_dvd_of_dvd he
    · refine mem_image_of_mem _ (Nat.mem_divisors.2 ⟨?_, hm0⟩)
      rw [hm] at hdP
      exact (Nat.prime_two.coprime_iff_not_dvd.2 h2).symm.dvd_of_dvd_mul_right hdP
  have hcard : m.divisors.card * 2 ≤ 2 ^ (k + 1) := by
    have h := card_divisors_primorialK_le (k + 1)
    rwa [hm, hodd.card_divisors_mul, Nat.prime_two.divisors,
      card_pair (by norm_num : (1 : ℕ) ≠ 2)] at h
  have h1 := (card_le_card hsub).trans card_image_le
  rw [Nat.add_sub_cancel]
  rw [pow_succ] at hcard
  omega

/-! ### Section 3.2: which `k` matter below `N` -/

/-- Theorem 3.3, the step `k ≲ 2 log N / log log N`: for every `ε > 0` and all large `N`, each `k`
with `P_k ≤ N^2 / 4` is at most `(2 + ε) log N / log log N`. -/
theorem index_le_of_primorialK_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k, 4 * primorialK k ≤ N ^ 2 →
      (k : ℝ) ≤ (2 + ε) * Real.log N / Real.log (Real.log N) := by
  have hL : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hsmall : ∀ᶠ x : ℝ in atTop, (2 + ε) * (Real.log x + 1) < ε * x := by
    have h := Real.isLittleO_log_id_atTop.bound (show 0 < ε / (2 * (2 + ε)) by positivity)
    filter_upwards [h, eventually_ge_atTop 1, eventually_gt_atTop (2 * (2 + ε) / ε)]
      with x hx h1 h2
    rw [Real.norm_of_nonneg (Real.log_nonneg h1), id, Real.norm_of_nonneg (by linarith)] at hx
    rw [div_lt_iff₀ hε] at h2
    have h3 : (2 + ε) * Real.log x ≤ ε * x / 2 := by
      calc (2 + ε) * Real.log x ≤ (2 + ε) * (ε / (2 * (2 + ε)) * x) :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = ε * x / 2 := by field_simp
    linarith
  filter_upwards [hl.eventually hsmall, hl.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2] with N hs hl1 hL1 hN k hk
  set L := Real.log N with hLdef
  set l := Real.log L with hldef
  by_contra hlt
  push Not at hlt
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := by linarith
  have hq : 0 < L / l := by positivity
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hlt
  have hfac : (k : ℝ) * (Real.log k - 1) ≤ 2 * L := by
    have h5 := Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
    rw [div_le_iff₀ (by positivity)] at h5
    have h6 : k.factorial ≤ N ^ 2 := by
      have := factorial_le_primorialK k
      omega
    have h7 : (k : ℝ) ^ k ≤ Real.exp k * (N : ℝ) ^ 2 :=
      h5.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h6) (Real.exp_pos _).le)
    have h8 := Real.log_le_log (by positivity) h7
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow, ← hLdef] at h8
    push_cast at h8
    linarith
  have hlogk : l - Real.log l ≤ Real.log k := by
    rw [hldef, ← Real.log_div hL0.ne' hl0.ne']
    refine Real.log_le_log hq (le_trans ?_ hlt.le)
    rw [mul_div_assoc]
    nlinarith
  have hpos : 0 < l - Real.log l - 1 := by nlinarith
  have h9 : (2 + ε) * L / l * (l - Real.log l - 1) < 2 * L :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hpos)
      ((mul_le_mul_of_nonneg_left (by linarith) hk0.le).trans hfac)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hl0] at h9
  have h10 : (2 + ε) * (l - Real.log l - 1) < 2 * l := by
    by_contra hge
    push Not at hge
    have := mul_le_mul_of_nonneg_left hge hL0.le
    linarith
  linarith

/-! ### Section 4.3: infinitely many common-factor solutions -/

/-- Section 4.3, after Theorem 4.4: when `g = gcd(lcm(x, y), z) = 1`, every pair `a, b ≥ 1` gives
infinitely many solutions of `A^x + B^y = C^z` with a common prime factor, all by multiplying
`a^x + b^y` through by a factor `F`, which can be as large as we like. -/
theorem infinitely_many_lifts {a b x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hg : Nat.gcd (Nat.lcm x y) z = 1) (M : ℕ) :
    ∃ F A B C, M < F ∧ F * a ^ x = A ^ x ∧ F * b ^ y = B ^ y ∧ F * (a ^ x + b ^ y) = C ^ z ∧
      A ^ x + B ^ y = C ^ z ∧ ∃ p, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C := by
  obtain ⟨F, A, B, C, hF, hA, hB, hC⟩ :=
    (absorption_criterion ha hb hx hy hz).2 fun p => hg ▸ one_dvd _
  obtain ⟨t, ht⟩ : ∃ t, t = M + 2 := ⟨_, rfl⟩
  obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
  have e1 : t ^ (x * y * z) * F * a ^ x = (t ^ (y * z) * A) ^ x := by
    rw [mul_assoc, hA, mul_pow, ← pow_mul, show y * z * x = x * y * z by ring]
  have e2 : t ^ (x * y * z) * F * b ^ y = (t ^ (x * z) * B) ^ y := by
    rw [mul_assoc, hB, mul_pow, ← pow_mul, show x * z * y = x * y * z by ring]
  have e3 : t ^ (x * y * z) * F * (a ^ x + b ^ y) = (t ^ (x * y) * C) ^ z := by
    rw [mul_assoc, hC, mul_pow, ← pow_mul]
  have hd : ∀ {e : ℕ} (D : ℕ), 0 < e → p ∣ t ^ e * D := fun D he =>
    Dvd.dvd.mul_right (hpt.trans (dvd_pow_self _ he.ne')) D
  refine ⟨_, _, _, _, ?_, e1, e2, e3, by rw [← e1, ← e2, ← e3, mul_add], p, hp,
    hd A (Nat.mul_pos hy hz), hd B (Nat.mul_pos hx hz), hd C (Nat.mul_pos hx hy)⟩
  calc M < t := by omega
    _ ≤ t ^ (x * y * z) := Nat.le_self_pow (Nat.mul_pos (Nat.mul_pos hx hy) hz).ne' _
    _ ≤ t ^ (x * y * z) * F := Nat.le_mul_of_pos_right _ hF

/-! ### Counting paper, section 4: the size of `N` -/

/-- Counting paper, section 4: `N = ∏ (n_i + 1)` is at least `2^m` when every type has an object,
so it grows exponentially with the number `m` of types. -/
theorem two_pow_le_contents {m : ℕ} (n : Fin m → ℕ) (hn : ∀ i, 1 ≤ n i) :
    2 ^ m ≤ ∏ i, (n i + 1) := by
  calc 2 ^ m = ∏ _i : Fin m, 2 := by simp
    _ ≤ ∏ i, (n i + 1) := prod_le_prod fun i _ => by have := hn i; omega

end MathResearch
