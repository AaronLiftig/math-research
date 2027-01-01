import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Primorial
import MathResearch.NumberTheory.Goldbach

/-!
# Euclid numbers, primorial splits and the center-spread plane
(research notes, sections 2, 3 and 5)
-/

open Finset

namespace MathResearch

/-! ### Section 2: twin primes and Euclid numbers -/

/-- Conjecture 2.1. Open: stated, not proved. `primorial p` is the product of the primes up to
`p`, and `p < q` are consecutive primes. -/
def TwinBetweenEuclidConjecture : Prop :=
  ∀ p q, 3 ≤ p → p.Prime → q.Prime → p < q → (∀ r, r.Prime → ¬ (p < r ∧ r < q)) →
    ∃ t, IsLowerTwin t ∧ primorial p + 1 < t ∧ t + 2 < primorial q + 1

/-- Not on the page: for a twin pair `(t, t + 2)` with `t > 3`, the middle number is a multiple
of 6. -/
theorem twin_middle {t : ℕ} (ht : IsLowerTwin t) (h : 3 < t) : 6 ∣ t + 1 := by
  have := lowerTwin_mod_six ht h
  omega

theorem primorial_dvd {m n : ℕ} (h : m ≤ n) : primorial m ∣ primorial n := by
  unfold primorial
  apply prod_dvd_prod_of_subset
  intro x hx
  simp only [mem_filter, mem_range] at hx ⊢
  exact ⟨by omega, hx.2⟩

theorem prime_dvd_primorial {r n : ℕ} (hr : r.Prime) (h : r ≤ n) : r ∣ primorial n := by
  unfold primorial
  exact dvd_prod_of_mem (fun p => p) (by simp only [mem_filter, mem_range]; exact ⟨by omega, hr⟩)

/-- Not on the page: a Euclid number leaves remainder 1 on division by every earlier primorial. -/
theorem euclid_mod {m n : ℕ} (hm : 2 ≤ m) (h : m ≤ n) : (primorial n + 1) % primorial m = 1 := by
  obtain ⟨k, hk⟩ := primorial_dvd h
  have h2 : 2 ≤ primorial m :=
    Nat.le_of_dvd (primorial_pos m) (prime_dvd_primorial Nat.prime_two hm)
  rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Not on the page: a prime `r` divides no Euclid number `p# + 1` with `p ≥ r`. -/
theorem prime_not_dvd_euclid {r p : ℕ} (hr : r.Prime) (h : r ≤ p) : ¬ r ∣ primorial p + 1 :=
  fun hd => hr.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (prime_dvd_primorial hr h)).1 hd))

/-- Not on the page: with multiplicities, every prime `p` is a product of smaller primes plus 1. -/
theorem euclid_with_multiplicity {p : ℕ} (hp : p.Prime) :
    ∃ s : Multiset ℕ, (∀ q ∈ s, q.Prime ∧ q < p) ∧ s.prod + 1 = p := by
  have h2 := hp.two_le
  refine ⟨(p - 1).primeFactorsList, fun q hq => ?_, ?_⟩
  · have hq' : q ∈ (p - 1).primeFactorsList := by simpa using hq
    have := Nat.le_of_mem_primeFactorsList hq'
    exact ⟨Nat.prime_of_mem_primeFactorsList hq', by omega⟩
  · rw [Multiset.prod_coe, Nat.prod_primeFactorsList (by omega)]
    omega

/-- `p` is one more or one less than a squarefree number. -/
def NearSquarefree (p : ℕ) : Prop := Squarefree (p - 1) ∨ Squarefree (p + 1)

/-- Section 2.2: infinitely many primes are missed by the signed construction with
multiplicity 1. -/
theorem infinitely_many_missed (N : ℕ) : ∃ p, N < p ∧ p.Prime ∧ ¬ NearSquarefree p := by
  obtain ⟨p, hN, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 36) (a := 17) (by decide) N
  have hm : p % 36 = 17 := by
    have := (ZMod.natCast_eq_natCast_iff' p 17 36).1 (by exact_mod_cast hmod)
    simpa using this
  refine ⟨p, hN, hp, ?_⟩
  rintro (h | h)
  · have := h 2 (show 2 * 2 ∣ p - 1 by omega)
    simp at this
  · have := h 3 (show 3 * 3 ∣ p + 1 by omega)
    simp at this

/-- Section 2.2: 17 is the first missed prime. -/
theorem first_missed : ¬ NearSquarefree 17 ∧ ∀ p < 17, p.Prime → NearSquarefree p := by
  constructor
  · rintro (h | h)
    · have := h 2 (by norm_num)
      simp at this
    · have := h 3 (by norm_num)
      simp at this
  · intro p hlt hp
    unfold NearSquarefree
    interval_cases p <;> first | (exfalso; revert hp; norm_num; done) | decide +kernel

/-! ### Section 3: primorial splits

The notes index primorials by `k`, the number of primes used. Here `primorial n` is the product
of the primes up to `n`; for `n ≥ 2` these are the same numbers. -/

/-- Definition 3.1: the split of `P` at a divisor `d`. -/
def split (P d : ℕ) : ℕ := d + P / d

theorem mul_split {P d : ℕ} (hd : d ∣ P) : d * split P d = d ^ 2 + P := by
  obtain ⟨e, rfl⟩ := hd
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · simp [split]
  · rw [split, Nat.mul_div_cancel_left _ hpos]
    ring

/-- Section 3.2: `d` and `P / d` give the same split. -/
theorem split_symm {P d : ℕ} (hP : 0 < P) (hd : d ∣ P) : split P (P / d) = split P d := by
  rw [split, split, Nat.div_div_self hd hP.ne', add_comm]

/-- Section 3.1: every split is at least 3. -/
theorem three_le_split {n d : ℕ} (hn : 2 ≤ n) (hd : d ∣ primorial n) : 3 ≤ split (primorial n) d := by
  have h2 := Nat.le_of_dvd (primorial_pos n) (prime_dvd_primorial Nat.prime_two hn)
  have hpos := Nat.pos_of_dvd_of_pos hd (primorial_pos n)
  obtain ⟨e, he⟩ := hd
  rw [split, he, Nat.mul_div_cancel_left _ hpos]
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · omega
    · exact h
  by_contra hlt
  have h1 : d = 1 := by omega
  have h1' : e = 1 := by omega
  subst h1 h1'
  omega

theorem primorial_squarefree (n : ℕ) : Squarefree (primorial n) := by
  unfold primorial
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    simpa [Function.onFun, Nat.coprime_iff_isRelPrime] using
      (Nat.coprime_primes ha.2 hb.2).2 hab
  · intro a ha
    exact (mem_filter.1 ha).2.prime.squarefree

/-- Section 3.2: a prime factor of the primorial never divides one of its splits. -/
theorem not_dvd_split {P d q : ℕ} (hP : Squarefree P) (hq : q.Prime) (hqP : q ∣ P) (hd : d ∣ P) :
    ¬ q ∣ split P d := by
  intro h
  obtain ⟨e, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hP)
  rw [split, Nat.mul_div_cancel_left _ hd0] at h
  have both : q ∣ d ∧ q ∣ e := by
    rcases (Nat.Prime.dvd_mul hq).1 hqP with h1 | h1
    · exact ⟨h1, (Nat.dvd_add_right h1).1 h⟩
    · exact ⟨(Nat.dvd_add_left h1).1 h, h1⟩
  have := hP q (Nat.mul_dvd_mul both.1 both.2)
  exact hq.one_lt.ne' (Nat.isUnit_iff.1 this)

/-- Section 3.2, the quadratic condition: `q` can divide a split of `P` only if `-P` is a square
mod `q`. -/
theorem neg_isSquare_of_dvd_split {P d q : ℕ} (hd : d ∣ P) (h : q ∣ split P d) :
    IsSquare (-(P : ZMod q)) := by
  refine ⟨(d : ZMod q), ?_⟩
  have h1 : ((d ^ 2 + P : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (mul_split hd ▸ h.mul_left d)
  push_cast at h1
  linear_combination -h1

/-- Section 3.2: the only split divisible by 5, 7 or 11 is that prime itself. -/
theorem five_seven_eleven {n d q : ℕ} (hn : 2 ≤ n) (hq : q = 5 ∨ q = 7 ∨ q = 11)
    (hd : d ∣ primorial n) (h : q ∣ split (primorial n) d) : split (primorial n) d = q := by
  have hqp : q.Prime := by rcases hq with rfl | rfl | rfl <;> norm_num
  have hlt : n < q := by
    by_contra hge
    exact not_dvd_split (primorial_squarefree n) hqp
      (prime_dvd_primorial hqp (by omega)) hd h
  have hsmall : ∀ q ∈ ({5, 7, 11} : Finset ℕ), ∀ n ∈ Finset.Ico 2 q,
      ∀ d ∈ (primorial n).divisors, q ∣ split (primorial n) d → split (primorial n) d = q := by
    decide +kernel
  refine hsmall q (by rcases hq with rfl | rfl | rfl <;> simp) n (by simp; omega) d ?_ h
  exact Nat.mem_divisors.2 ⟨hd, (primorial_pos n).ne'⟩

/-- Section 3.2: 13 does divide composite splits, 169 and 221, of `11# = 2310`. -/
theorem thirteen_divides : primorial 11 = 2310 ∧ 15 ∣ 2310 ∧ 11 ∣ 2310 ∧
    split 2310 15 = 169 ∧ split 2310 11 = 221 ∧ 169 = 13 * 13 ∧ 221 = 13 * 17 := by
  decide +kernel

/-! ### Section 5: admissible distances -/

/-- Proposition 5.1, first case: if a prime `r` divides both `m` and `d`, then `m - d` and `m + d`
are both prime only when `d = 0` and `m = r`. -/
theorem admissible_of_dvd {m d r : ℕ} (hr : r.Prime) (h1 : (m - d).Prime) (h2 : (m + d).Prime)
    (hm : r ∣ m) (hd : r ∣ d) : d = 0 ∧ m = r := by
  have e1 := (Nat.prime_dvd_prime_iff_eq hr h1).1 (Nat.dvd_sub hm hd)
  have e2 := (Nat.prime_dvd_prime_iff_eq hr h2).1 (Nat.dvd_add hm hd)
  omega

/-- Proposition 5.1, second case: if `d ≡ m` or `d ≡ -m` mod a prime `r`, then `m - d` and `m + d`
are both prime only when one of them is `r` itself. -/
theorem admissible_of_modEq {m d r : ℕ} (hr : r.Prime) (hle : d ≤ m) (h1 : (m - d).Prime)
    (h2 : (m + d).Prime) (h : (d : ZMod r) = m ∨ (d : ZMod r) = -m) :
    m - d = r ∨ m + d = r := by
  rcases h with h | h
  · left
    refine ((Nat.prime_dvd_prime_iff_eq hr h1).1 ?_).symm
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, h, sub_self]
  · right
    refine ((Nat.prime_dvd_prime_iff_eq hr h2).1 ?_).symm
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, h, add_neg_cancel]

/-- Proposition 5.1, parity: `m` and `d` have opposite parity unless one of the two primes
is 2. -/
theorem admissible_parity {m d : ℕ} (h1 : (m - d).Prime) (h2 : (m + d).Prime) :
    m - d = 2 ∨ m + d = 2 ∨ m % 2 ≠ d % 2 := by
  have e1 := h1.eq_two_or_odd
  have e2 := h2.eq_two_or_odd
  omega

/-- The page's example of the exception: `3 + 5 = 8`, with `m = 4`, `d = 1` and `r = 3`. -/
example : (4 - 1).Prime ∧ (4 + 1).Prime ∧ ((1 : ℕ) : ZMod 3) = (4 : ℕ) := by
  refine ⟨by norm_num, by norm_num, by decide⟩

end MathResearch
