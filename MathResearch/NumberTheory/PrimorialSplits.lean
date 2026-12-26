import MathResearch.NumberTheory.Euclid

/-!
# The split class and Theorem 3.3 (research notes, section 3.2)

The notes index primorials by `k`, the number of primes used: `P_k = p_1 ⋯ p_k`, `k ≥ 1`. Here
`primorial n` is the product of the primes up to `n`; for `n ≥ 2` these are the same numbers, so
`∃ k ≥ 1, ∃ d ∣ P_k, q = S_k(d)` is `∃ n ≥ 2, ∃ d ∣ primorial n, q = split (primorial n) d`.
-/

open Finset

namespace MathResearch

/-- Definition 3.1: `q` belongs to the class `𝒞_B`, the primes that are a split `d + P/d` of a
primorial `P = P_k` with `k ≥ 1`. -/
def InSplitClass (q : ℕ) : Prop :=
  q.Prime ∧ ∃ n, 2 ≤ n ∧ ∃ d, d ∣ primorial n ∧ split (primorial n) d = q

/-- Theorem 3.3 and Questions 3.2: the even number `E` is a sum of two members of `𝒞_B`. -/
def SplitCovered (E : ℕ) : Prop := ∃ a b, InSplitClass a ∧ InSplitClass b ∧ a + b = E

/-- Section 3.2, the AM-GM bound used in the density proof: `S(d) ≥ 2 √P`, written without
roots as `4 P ≤ S(d)^2`. -/
theorem four_mul_le_split_sq {P d : ℕ} (hd : d ∣ P) : 4 * P ≤ split P d ^ 2 := by
  obtain ⟨e, rfl⟩ := hd
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · simp [split]
  · rw [split, Nat.mul_div_cancel_left _ hpos]
    have h : (4 * (d * e) : ℤ) ≤ ((d : ℤ) + e) ^ 2 := by nlinarith [sq_nonneg ((d : ℤ) - e)]
    exact_mod_cast h

/-- The members of `𝒞_B` below 56. -/
def splitClassBelow56 : Finset ℕ := {3, 5, 7, 11, 13, 17, 29, 31, 37, 41, 47}

/-- Below 56 only the primorials 2, 6, 30 and 210 have splits, because of the AM-GM bound. -/
theorem lt_eleven_of_split_lt {n d : ℕ} (hd : d ∣ primorial n) (h : split (primorial n) d < 56) :
    n < 11 := by
  by_contra hn
  have h1 : primorial 11 ∣ primorial n := primorial_dvd (by omega)
  have h2 : primorial 11 = 2310 := by decide +kernel
  have h3 : 2310 ≤ primorial n := h2 ▸ Nat.le_of_dvd (primorial_pos n) h1
  have h4 := four_mul_le_split_sq hd
  have h5 : split (primorial n) d ^ 2 < 56 ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
  omega

/-- Section 3.1: the class `𝒞_B` below 56 is `3, 5, 7, 11, 13, 17, 29, 31, 37, 41, 47`, the
first eleven of the sixteen terms listed on the page. -/
theorem inSplitClass_iff_of_lt {q : ℕ} (hq : q < 56) : InSplitClass q ↔ q ∈ splitClassBelow56 := by
  constructor
  · rintro ⟨-, n, hn, d, hd, rfl⟩
    have hn' := lt_eleven_of_split_lt hd hq
    have key : ∀ n ∈ Finset.Ico 2 11, ∀ d ∈ (primorial n).divisors,
        split (primorial n) d < 56 → split (primorial n) d ∈ splitClassBelow56 := by
      decide +kernel
    exact key n (by simp; omega) d (Nat.mem_divisors.2 ⟨hd, (primorial_pos n).ne'⟩) hq
  · intro h
    have wit : ∀ q ∈ splitClassBelow56, ∃ n ∈ Finset.Ico 2 11, ∃ d ∈ (primorial n).divisors,
        split (primorial n) d = q := by
      decide +kernel
    obtain ⟨n, hn, d, hd, hs⟩ := wit q h
    refine ⟨?_, n, (Finset.mem_Ico.1 hn).1, d, (Nat.mem_divisors.1 hd).1, hs⟩
    simp only [splitClassBelow56, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Section 3.1: every split is at least 3, so `2 ∉ 𝒞_B`. -/
theorem not_inSplitClass_two : ¬ InSplitClass 2 := by
  rw [inSplitClass_iff_of_lt (by norm_num)]
  decide

/-- Below 57, coverage is a finite check. -/
theorem splitCovered_iff_of_le {E : ℕ} (hE : E ≤ 56) :
    SplitCovered E ↔ ∃ a ∈ splitClassBelow56, ∃ b ∈ splitClassBelow56, a + b = E := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    have ha2 := ha.1.two_le
    have hb2 := hb.1.two_le
    exact ⟨a, (inSplitClass_iff_of_lt (by omega)).1 ha, b, (inSplitClass_iff_of_lt (by omega)).1 hb,
      rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hal : a < 56 := by simp only [splitClassBelow56] at ha; decide +revert
    have hbl : b < 56 := by simp only [splitClassBelow56] at hb; decide +revert
    exact ⟨a, b, (inSplitClass_iff_of_lt hal).2 ha, (inSplitClass_iff_of_lt hbl).2 hb, rfl⟩

/-- Theorem 3.3(a): 4 is not a sum of two members of `𝒞_B`. -/
theorem not_splitCovered_four : ¬ SplitCovered 4 := by
  rw [splitCovered_iff_of_le (by norm_num)]
  decide

/-- Theorem 3.3(a): every even number from 6 to 54 is a sum of two members of `𝒞_B`. -/
theorem splitCovered_six_to_fifty_four {E : ℕ} (h6 : 6 ≤ E) (h54 : E ≤ 54) (he : Even E) :
    SplitCovered E := by
  rw [splitCovered_iff_of_le (by omega)]
  have key : ∀ E ∈ Finset.Icc 6 54, E % 2 = 0 →
      ∃ a ∈ splitClassBelow56, ∃ b ∈ splitClassBelow56, a + b = E := by
    decide
  exact key E (Finset.mem_Icc.2 ⟨h6, h54⟩) (Nat.even_iff.1 he)

/-- Theorem 3.3(a) and (c): 56 is not a sum of two members of `𝒞_B`, so it is the first failure
from 6 on. -/
theorem not_splitCovered_fifty_six : ¬ SplitCovered 56 := by
  rw [splitCovered_iff_of_le (by norm_num)]
  decide

/-- Theorem 3.3(b): `4 = 1 + 3`, `6 = 1 + 5`, `8 = 1 + 7` with `3, 5, 7 ∈ 𝒞_B`, and `10 = 1 + q`
fails because 9 is not prime. -/
theorem one_plus_first_failure :
    InSplitClass 3 ∧ InSplitClass 5 ∧ InSplitClass 7 ∧ ¬ InSplitClass 9 := by
  refine ⟨(inSplitClass_iff_of_lt (by norm_num)).2 (by decide),
    (inSplitClass_iff_of_lt (by norm_num)).2 (by decide),
    (inSplitClass_iff_of_lt (by norm_num)).2 (by decide), fun h => ?_⟩
  exact absurd h.1 (by norm_num)

-- The definition separates: 13 is in the class (13 = 3 + 10), 19 and 23 are not.
example : InSplitClass 13 := (inSplitClass_iff_of_lt (by norm_num)).2 (by decide)
example : ¬ InSplitClass 19 := by rw [inSplitClass_iff_of_lt (by norm_num)]; decide
example : ¬ InSplitClass 23 := by rw [inSplitClass_iff_of_lt (by norm_num)]; decide

end MathResearch
