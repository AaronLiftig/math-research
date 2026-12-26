import MathResearch.NumberTheory.Euclid

/-!
# Euclid configurations and the Euclid–Mullin sequence (research notes, section 2.3)

Four constructions are kept apart, as the page does:
* Euclid's argument: any finite set of primes, product plus 1 (`prime_factor_not_mem`);
* Euclid numbers `p# + 1`, primorial plus 1 (`Euclid.lean`);
* the Euclid–Mullin sequence, one prime per step: the smallest prime factor of the product of all
  earlier terms plus 1 (`euclidMullin`); whether it contains every prime is Mullin's open question;
* the signed configurations of the notes: products of distinct earlier primes, plus or minus 1
  (`SignedProduced`), and the closure of `{2}` under `a·b ± 1` (`Reach`).
-/

open Finset

namespace MathResearch

/-! ### Euclid's argument -/

/-- Section 2.3 (superprime Euclid numbers): a prime that divides `(∏ S) + 1` is not in `S`.
This is all that "a prime dividing the product cannot divide the product plus 1" gives. -/
theorem prime_factor_not_mem {S : Finset ℕ} {r : ℕ} (hr : r.Prime) (h : r ∣ (∏ q ∈ S, q) + 1) :
    r ∉ S := fun hm =>
  hr.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_prod_of_mem (fun q => q) hm)).1 h))

/-! ### Superprime Euclid numbers -/

/-- Section 2.3: `q` is a term of the superprime sequence `2, 3, 7, 13, 29, ...`: a prime whose
position in `1, 2, 3, 5, 7, ...` (1 at position 1) is prime. That position is the number of primes
below `q`, plus 2. -/
def IsSuperprime (q : ℕ) : Prop := q.Prime ∧ (Nat.count Nat.Prime q + 2).Prime

/-- Section 2.3, the open follow-up "is the smallest new factor always a skipped prime?" has a
negative answer at `p = 2`: `2 · 3 + 1 = 7`, and 7 is itself the next superprime, not a skipped
prime. (`results/notes_euclid.txt` lists what computation finds for other `n ≤ 80`; it searches for
factors below `10^6` only, so some values of `n` stay undecided there.) -/
theorem superprime_euclid_two :
    IsSuperprime 2 ∧ IsSuperprime 3 ∧ ¬ IsSuperprime 5 ∧ IsSuperprime 7 ∧ 2 * 3 + 1 = 7 ∧
      Nat.minFac 7 = 7 := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, fun h => ?_, ⟨by norm_num, ?_⟩, rfl, by norm_num⟩
  · rw [show Nat.count Nat.Prime 2 = 0 by decide]; norm_num
  · rw [show Nat.count Nat.Prime 3 = 1 by decide]; norm_num
  · have h' := h.2
    rw [show Nat.count Nat.Prime 5 = 2 by decide] at h'
    norm_num at h'
  · rw [show Nat.count Nat.Prime 7 = 3 by decide]; norm_num

/-! ### The signed multiplicity-1 construction -/

theorem prod_primes_squarefree {S : Finset ℕ} (h : ∀ q ∈ S, q.Prime) : Squarefree (∏ q ∈ S, q) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro a ha b hb hab
    simpa [Function.onFun, Nat.coprime_iff_isRelPrime] using
      (Nat.coprime_primes (h a ha) (h b hb)).2 hab
  · intro a ha
    exact (h a ha).prime.squarefree

/-- Section 2.3: `p` is a product of distinct smaller primes plus 1 or minus 1 (the empty product
is 1). -/
def SignedProduced (p : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q < p) ∧ ((∏ q ∈ S, q) + 1 = p ∨ (∏ q ∈ S, q) = p + 1)

/-- Section 2.3: a prime is produced by the signed multiplicity-1 construction exactly when
`p - 1` or `p + 1` is squarefree. With `infinitely_many_missed` and `first_missed` this proves
the page's claim that the construction misses infinitely many primes, the first being 17. -/
theorem signedProduced_iff {p : ℕ} (hp : p.Prime) : SignedProduced p ↔ NearSquarefree p := by
  constructor
  · rintro ⟨S, hS, h | h⟩
    · left
      rw [show p - 1 = ∏ q ∈ S, q by omega]
      exact prod_primes_squarefree fun q hq => (hS q hq).1
    · right
      rw [← h]
      exact prod_primes_squarefree fun q hq => (hS q hq).1
  · have h2 := hp.two_le
    rintro (h | h)
    · refine ⟨(p - 1).primeFactors, fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, ?_⟩, Or.inl ?_⟩
      · have := Nat.le_of_mem_primeFactors hq; omega
      · rw [Nat.prod_primeFactors_of_squarefree h]; omega
    · by_cases hp2 : p = 2
      · subst hp2
        exact ⟨∅, by simp, Or.inl rfl⟩
      refine ⟨(p + 1).primeFactors, fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, ?_⟩,
        Or.inr (Nat.prod_primeFactors_of_squarefree h)⟩
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hle := Nat.le_of_mem_primeFactors hq
      have hodd := hp.eq_two_or_odd'.resolve_left hp2
      have hne1 : q ≠ p + 1 := by
        rintro rfl
        have := hqp.eq_two_or_odd'
        rcases this with h | h
        · omega
        · rcases hodd with ⟨k, hk⟩; rcases h with ⟨j, hj⟩; omega
      have hne : q ≠ p := by
        rintro rfl
        exact hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl q)).1 hqd))
      omega

/-! ### The closure of `{2}` under `a·b ± 1` -/

/-- Section 2.3: the numbers reachable from 2 by `(a, b) ↦ a·b + 1` and `(a, b) ↦ a·b - 1`, with
`a` and `b` reachable (`a = b` allowed). -/
inductive Reach : ℕ → Prop
  | two : Reach 2
  | plus {a b : ℕ} : Reach a → Reach b → Reach (a * b + 1)
  | minus {a b : ℕ} : Reach a → Reach b → Reach (a * b - 1)

/-- `n` lies between twin primes: `n - 1` and `n + 1` are both prime. -/
def IsTwinAverage (n : ℕ) : Prop := (n - 1).Prime ∧ (n + 1).Prime

theorem Reach.two_le {n : ℕ} (h : Reach n) : 2 ≤ n := by
  induction h with
  | two => exact le_rfl
  | plus _ _ ha hb => nlinarith
  | minus _ _ ha hb => have : 4 ≤ _ * _ := Nat.mul_le_mul ha hb; omega

theorem not_isTwinAverage_of_odd {n : ℕ} (hn : n % 2 = 1) : ¬ IsTwinAverage n := by
  rintro ⟨h1, h2⟩
  rcases h1.eq_two_or_odd with h | h
  · have : n = 3 := by omega
    subst this; norm_num at h2
  · omega

/-- Section 2.3: the numbers not reachable from `{2}` under `a·b ± 1` are exactly 0, 1 and the
twin-prime averages `4, 6, 12, 18, ...` (OEIS A014574). The page cites this from a 2006 OEIS
note; here it is proved. (0 is outside the page's range of positive integers.) -/
theorem reach_iff {n : ℕ} : Reach n ↔ 2 ≤ n ∧ ¬ IsTwinAverage n := by
  constructor
  · intro h
    refine ⟨h.two_le, ?_⟩
    cases h with
    | two =>
      rintro ⟨h1, -⟩
      norm_num at h1
    | @plus a b ha hb =>
      rintro ⟨h1, -⟩
      have := ha.two_le; have := hb.two_le
      rw [Nat.add_sub_cancel] at h1
      exact Nat.not_prime_mul (by omega) (by omega) h1
    | @minus a b ha hb =>
      rintro ⟨-, h1⟩
      have ha2 := ha.two_le; have hb2 := hb.two_le
      have h4 : 4 ≤ a * b := Nat.mul_le_mul ha2 hb2
      rw [Nat.sub_add_cancel (by omega)] at h1
      exact Nat.not_prime_mul (by omega) (by omega) h1
  · rintro ⟨h2, hT⟩
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    have odd_reach : ∀ k, k < n → 3 ≤ k → k % 2 = 1 → Reach k := fun k hk h3 hodd =>
      ih k hk (by omega) (not_isTwinAverage_of_odd hodd)
    rcases Nat.lt_or_ge n 3 with hn | hn
    · obtain rfl : n = 2 := by omega
      exact Reach.two
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · -- n even: n - 1 or n + 1 is an odd composite a·b with odd a, b ≥ 3
      have hcomp : ∀ m, m % 2 = 1 → 3 ≤ m → m ≤ n + 1 → ¬ m.Prime →
          ∃ a b, m = a * b ∧ Reach a ∧ Reach b := by
        intro m hm hm3 hmn hmp
        obtain ⟨a, ⟨b, rfl⟩, ha2, hab⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hmp
        have hodd : Odd (a * b) := Nat.odd_iff.2 hm
        have hao : Odd a := Nat.Odd.of_mul_left hodd
        have hbo : Odd b := Nat.Odd.of_mul_right hodd
        have ha3 : 3 ≤ a := by rcases hao with ⟨i, hi⟩; omega
        have hb3 : 3 ≤ b := by
          rcases hbo with ⟨i, hi⟩
          rcases Nat.lt_or_ge b 2 with h | h
          · interval_cases b <;> omega
          · omega
        refine ⟨a, b, rfl, odd_reach a (by nlinarith) ha3 (Nat.odd_iff.1 hao),
          odd_reach b (by nlinarith) hb3 (Nat.odd_iff.1 hbo)⟩
      by_cases h1 : (n - 1).Prime
      · have h2' : ¬ (n + 1).Prime := fun h => hT ⟨h1, h⟩
        obtain ⟨a, b, he, ha, hb⟩ := hcomp (n + 1) (by omega) (by omega) le_rfl h2'
        have := Reach.minus ha hb
        rwa [← he, Nat.add_sub_cancel] at this
      · obtain ⟨a, b, he, ha, hb⟩ := hcomp (n - 1) (by omega) (by omega) (by omega) h1
        have := Reach.plus ha hb
        rwa [← he, Nat.sub_add_cancel (by omega)] at this
    · -- n = 2k + 1 odd
      rcases Nat.lt_or_ge n 5 with h5 | h5
      · obtain rfl : n = 3 := by omega
        exact Reach.minus (a := 2) (b := 2) Reach.two Reach.two
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
      · have := Reach.minus Reach.two (odd_reach (k + 1) (by omega) (by omega) (by omega))
        rwa [show 2 * (k + 1) - 1 = n by omega] at this
      · have := Reach.plus Reach.two (odd_reach k (by omega) (by omega) (by omega))
        rwa [show 2 * k + 1 = n by omega] at this

example : ¬ Reach 4 ∧ ¬ Reach 6 ∧ ¬ Reach 12 ∧ Reach 9 ∧ Reach 13 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, reach_iff.2 ⟨by norm_num, ?_⟩,
    reach_iff.2 ⟨by norm_num, ?_⟩⟩
  · exact (reach_iff.1 h).2 ⟨by norm_num, by norm_num⟩
  · exact (reach_iff.1 h).2 ⟨by norm_num, by norm_num⟩
  · exact (reach_iff.1 h).2 ⟨by norm_num, by norm_num⟩
  · exact not_isTwinAverage_of_odd (by norm_num)
  · exact not_isTwinAverage_of_odd (by norm_num)

/-! ### The Euclid–Mullin sequence -/

/-- The Euclid–Mullin sequence with the running product: term `n` and the product of terms
`0, ..., n`. -/
def emAux : ℕ → ℕ × ℕ
  | 0 => (2, 2)
  | n + 1 => (((emAux n).2 + 1).minFac, (emAux n).2 * ((emAux n).2 + 1).minFac)

/-- The Euclid–Mullin sequence `2, 3, 7, 43, 13, ...`: each term is the smallest prime factor of
the product of all earlier terms plus 1. -/
def euclidMullin (n : ℕ) : ℕ := (emAux n).1

theorem emAux_snd (n : ℕ) : (emAux n).2 = ∏ i ∈ range (n + 1), euclidMullin i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, ← ih]; rfl

theorem emAux_snd_pos (n : ℕ) : 0 < (emAux n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact Nat.mul_pos ih (Nat.minFac_pos _)

/-- Every term of the Euclid–Mullin sequence is prime. -/
theorem euclidMullin_prime (n : ℕ) : (euclidMullin n).Prime := by
  cases n with
  | zero => exact Nat.prime_two
  | succ n => exact Nat.minFac_prime (by have := emAux_snd_pos n; omega)

/-- The terms of the Euclid–Mullin sequence are distinct. -/
theorem euclidMullin_injective : Function.Injective euclidMullin := by
  have key : ∀ m n, m < n → euclidMullin m ≠ euclidMullin n := by
    intro m n hmn heq
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hdvd : euclidMullin (k + 1) ∣ (emAux k).2 + 1 := Nat.minFac_dvd _
    have hmem : euclidMullin m ∣ (emAux k).2 := by
      rw [emAux_snd]; exact dvd_prod_of_mem _ (mem_range.2 (by omega))
    rw [heq] at hmem
    exact (euclidMullin_prime (k + 1)).one_lt.ne'
      (Nat.dvd_one.1 ((Nat.dvd_add_right hmem).1 hdvd))
  intro m n h
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd h (key m n hlt)
  · rfl
  · exact absurd h.symm (key n m hgt)

/-- Mullin's question (1963): does the Euclid–Mullin sequence contain every prime? Open: stated,
not proved. -/
def MullinConjecture : Prop := ∀ p, p.Prime → ∃ n, euclidMullin n = p

end MathResearch
