import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-!
# Goldbach representations (research notes, section 1)
-/

namespace MathResearch

/-- `(p, q)` is a Goldbach pair of `E`: two primes with `p ≤ q` and `p + q = E`. -/
def IsGoldbachPair (E p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = E

/-- `t` is the lower member of a twin prime pair. -/
def IsLowerTwin (t : ℕ) : Prop := t.Prime ∧ (t + 2).Prime

/-- `n` is composite. -/
def IsComposite (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

/-- Definition 1.5: an even number `E ≥ 6` none of whose Goldbach pairs has a component that is
a lower twin. -/
def IsExceptional (E : ℕ) : Prop :=
  Even E ∧ 6 ≤ E ∧ ∀ p q, IsGoldbachPair E p q → ¬ IsLowerTwin p ∧ ¬ IsLowerTwin q

/-! ### Residues of primes mod 6 -/

theorem prime_mod_six {p : ℕ} (hp : p.Prime) (h : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd
    omega
  omega

theorem lowerTwin_mod_six {t : ℕ} (ht : IsLowerTwin t) (h : 3 < t) : t % 6 = 5 := by
  have h1 := prime_mod_six ht.1 h
  have h2 := prime_mod_six ht.2 (by omega)
  omega

theorem cousin_mod_six {p : ℕ} (hp : p.Prime) (hp4 : (p + 4).Prime) (h : 3 < p) : p % 6 = 1 := by
  have h1 := prime_mod_six hp h
  have h2 := prime_mod_six hp4 (by omega)
  omega

theorem prime_eq_three {q : ℕ} (hq : q.Prime) (h : q % 6 = 3) : q = 3 := by
  by_contra hne
  have := prime_mod_six hq (by omega)
  omega

theorem isLowerTwin_three : IsLowerTwin 3 := by
  constructor <;> norm_num

theorem not_isLowerTwin_two : ¬ IsLowerTwin 2 := by
  rintro ⟨-, h⟩
  norm_num at h

/-! ### Section 1.1: ancestry by distance -/

/-- Twice the distance of Definition 1.1, so that no division is needed:
`|r - p| + |s - q|`. One step is the value 2. -/
def twiceDist (p q r s : ℕ) : ℤ := |(r : ℤ) - p| + |(s : ℤ) - q|

/-- Proposition 1.3(a): a Goldbach pair of an even number `E ≥ 6` leads in a single step to a
Goldbach pair of a larger even number exactly when one of its components is a lower twin. -/
theorem single_step_iff {E p q : ℕ} (hE : Even E) (h6 : 6 ≤ E) (h : IsGoldbachPair E p q) :
    (∃ E' r s, Even E' ∧ E < E' ∧ IsGoldbachPair E' r s ∧ twiceDist p q r s = 2) ↔
      IsLowerTwin p ∨ IsLowerTwin q := by
  obtain ⟨hp, hq, hpq, hsum⟩ := h
  obtain ⟨m, hm⟩ := hE
  have hp2 := hp.eq_two_or_odd
  have hq2 := hq.eq_two_or_odd
  constructor
  · rintro ⟨E', r, s, ⟨m', hm'⟩, hlt, ⟨hr, hs, hrs, hsum'⟩, hd⟩
    have hr2 := hr.eq_two_or_odd
    have hs2 := hs.eq_two_or_odd
    have key : (r = p + 2 ∧ s = q) ∨ (r = p ∧ s = q + 2) := by
      unfold twiceDist at hd
      rcases abs_cases ((r : ℤ) - p) with h1 | h1 <;>
        rcases abs_cases ((s : ℤ) - q) with h2 | h2 <;> omega
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hp, hr⟩
    · exact Or.inr ⟨hq, hs⟩
  · rintro (ht | ht)
    · by_cases heq : p = q
      · subst heq
        refine ⟨E + 2, p, p + 2, ⟨m + 1, by omega⟩, by omega, ⟨hp, ht.2, by omega, by omega⟩, ?_⟩
        simp [twiceDist]
      · refine ⟨E + 2, p + 2, q, ⟨m + 1, by omega⟩, by omega, ⟨ht.2, hq, by omega, by omega⟩, ?_⟩
        simp [twiceDist]
    · refine ⟨E + 2, p, q + 2, ⟨m + 1, by omega⟩, by omega, ⟨hp, ht.2, by omega, by omega⟩, ?_⟩
      simp [twiceDist]

/-! ### Section 1.2: exceptional even numbers -/

/-- Theorem 1.9: for `E ≡ 2 (mod 6)` with `E ≥ 6`, `E` is exceptional if and only if `E - 3` is
composite. -/
theorem exceptional_iff {E : ℕ} (hmod : E % 6 = 2) (h6 : 6 ≤ E) :
    IsExceptional E ↔ IsComposite (E - 3) := by
  constructor
  · rintro ⟨-, -, h⟩
    refine ⟨by omega, fun hprime => ?_⟩
    exact (h 3 (E - 3) ⟨Nat.prime_three, hprime, by omega, by omega⟩).1 isLowerTwin_three
  · rintro ⟨-, hnp⟩
    -- a lower twin in a pair forces the pair to be `3 + (E - 3)`
    have key : ∀ p q, p.Prime → q.Prime → p + q = E → ¬ IsLowerTwin p := by
      intro p q hp hq hsum ht
      have hp2 := hp.two_le
      rcases Nat.lt_or_ge 3 p with h3 | h3
      · have hm := lowerTwin_mod_six ht h3
        have hq3 := prime_eq_three hq (by omega)
        exact hnp (by rwa [show E - 3 = p by omega])
      · interval_cases p
        · exact not_isLowerTwin_two ht
        · exact hnp (by rwa [show E - 3 = q by omega])
    refine ⟨⟨E / 2, by omega⟩, h6, fun p q ⟨hp, hq, _, hsum⟩ => ⟨key p q hp hq hsum, ?_⟩⟩
    exact key q p hq hp (by omega)

/-- Example 1.6: 38 is exceptional. -/
theorem exceptional_38 : IsExceptional 38 :=
  (exceptional_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩

/-- Example 1.6: the only Goldbach pairs of 38 are `7 + 31` and `19 + 19`. -/
theorem goldbach_pairs_38 (p q : ℕ) :
    IsGoldbachPair 38 p q ↔ (p = 7 ∧ q = 31) ∨ (p = 19 ∧ q = 19) := by
  constructor
  · rintro ⟨hp, hq, hle, hsum⟩
    have hp' : p ≤ 19 := by omega
    obtain rfl : q = 38 - p := by omega
    interval_cases p <;> first | omega | (exfalso; revert hp hq; norm_num)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Example 1.6: `36 = 7 + 29`, and adding 4 to 7 gives `40 = 11 + 29`. -/
theorem skip_38 : IsGoldbachPair 36 7 29 ∧ IsGoldbachPair 40 (7 + 4) 29 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num

-- The definition separates: 6, 8 and 10 are not exceptional, nor are odd or small numbers.
example : ¬ IsExceptional 8 := fun h =>
  ((exceptional_iff (by norm_num) (by norm_num)).1 h).2 (by norm_num)
example : ¬ IsExceptional 6 := fun h =>
  (h.2.2 3 3 ⟨by norm_num, by norm_num, le_rfl, rfl⟩).1 isLowerTwin_three
example : ¬ IsExceptional 10 := fun h =>
  (h.2.2 3 7 ⟨by norm_num, by norm_num, by norm_num, rfl⟩).1 isLowerTwin_three
example : ¬ IsExceptional 4 := fun h => absurd h.2.1 (by norm_num)
example : ¬ IsExceptional 9 := fun h => absurd h.1 (by decide)

/-- Section 1.2, remark: for an exceptional `E`, a +4 move from a Goldbach pair of `E - 2` always
starts from a prime `p ≡ 1 (mod 6)`. The case `p = 3` cannot occur: it gives `E = 5 + q`, and 5 is
a lower twin. -/
theorem skip_mod_six {E p q : ℕ} (hE : IsExceptional E)
    (hp : p.Prime) (hq : q.Prime) (hsum : p + q = E - 2) (hp4 : (p + 4).Prime) : p % 6 = 1 := by
  have h6 := hE.2.1
  have hp2 := hp.two_le
  rcases Nat.lt_or_ge 3 p with h3 | h3
  · exact cousin_mod_six hp hp4 h3
  · interval_cases p
    · norm_num at hp4
    · have h5 : IsLowerTwin 5 := by constructor <;> norm_num
      rcases le_total 5 q with hle | hle
      · exact absurd h5 (hE.2.2 5 q ⟨Nat.prime_five, hq, hle, by omega⟩).1
      · exact absurd h5 (hE.2.2 q 5 ⟨hq, Nat.prime_five, hle, by omega⟩).2

/-- Section 1.2, remark: splitting such a move into two +2 moves meets a multiple of 3. -/
theorem skip_middle {p : ℕ} (h : p % 6 = 1) : 3 ∣ p + 2 := by omega

/-- Conjecture 1.7, the +4 skip. Open: stated, not proved. -/
def SkipConjecture : Prop :=
  ∀ E, IsExceptional E → ∃ p q, p.Prime ∧ q.Prime ∧ p + q = E - 2 ∧ (p + 4).Prime

/-- The open half of the conjecture recorded in OEIS A343974. Stated, not proved. -/
def ExceptionalModSixConjecture : Prop := ∀ E, IsExceptional E → E % 6 = 2

/-! ### Section 1.3: backward shifts -/

/-- `k` steps of 2 lead from some component `c` of a Goldbach pair of `E` down to a lower twin. -/
def ReachesTwin (E k : ℕ) : Prop :=
  ∃ c c', c.Prime ∧ c'.Prime ∧ c + c' = E ∧ 2 * k ≤ c ∧ IsLowerTwin (c - 2 * k)

/-- Definition 1.10: the least number of steps. It has a meaning only when some number of steps
works; `backShift_finite` says when that is so. -/
noncomputable def backShift (E : ℕ) : ℕ := sInf {k | ReachesTwin E k}

/-- Proposition 1.12(b): for even `E ≥ 6` with a Goldbach pair, some number of steps works. -/
theorem backShift_finite {E p q : ℕ} (hE : Even E) (h6 : 6 ≤ E) (h : IsGoldbachPair E p q) :
    ∃ k, ReachesTwin E k := by
  obtain ⟨hp, hq, hpq, hsum⟩ := h
  obtain ⟨m, hm⟩ := hE
  have hq2 := hq.eq_two_or_odd
  refine ⟨(q - 3) / 2, q, p, hq, hp, by omega, by omega, ?_⟩
  rw [show q - 2 * ((q - 3) / 2) = 3 by omega]
  exact isLowerTwin_three

/-- Proposition 1.12(c): the least number of steps is 1 exactly when some component is an upper
twin and no component is a lower twin. -/
theorem backShift_eq_one_iff {E : ℕ} :
    backShift E = 1 ↔
      (∃ c c', c.Prime ∧ c'.Prime ∧ c + c' = E ∧ 2 ≤ c ∧ (c - 2).Prime) ∧
      (∀ c c', c.Prime → c'.Prime → c + c' = E → ¬ IsLowerTwin c) := by
  have h0 : ReachesTwin E 0 ↔ ∃ c c', c.Prime ∧ c'.Prime ∧ c + c' = E ∧ IsLowerTwin c := by
    simp [ReachesTwin]
  have h1 : ReachesTwin E 1 ↔
      ∃ c c', c.Prime ∧ c'.Prime ∧ c + c' = E ∧ 2 ≤ c ∧ (c - 2).Prime := by
    constructor
    · rintro ⟨c, c', hc, hc', hs, h2, ht⟩
      exact ⟨c, c', hc, hc', hs, by omega, by simpa using ht.1⟩
    · rintro ⟨c, c', hc, hc', hs, h2, ht⟩
      refine ⟨c, c', hc, hc', hs, by omega, by simpa using ht, ?_⟩
      rwa [show c - 2 * 1 + 2 = c by omega]
  have hn : (∀ c c', c.Prime → c'.Prime → c + c' = E → ¬ IsLowerTwin c) ↔ ¬ ReachesTwin E 0 := by
    rw [h0]
    push Not
    rfl
  rw [← h1, hn]
  constructor
  · intro h
    have hne : {k | ReachesTwin E k}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [backShift, hemp, Nat.sInf_empty] at h
      omega
    refine ⟨?_, fun h00 => ?_⟩
    · have := Nat.sInf_mem hne
      rw [show sInf {k | ReachesTwin E k} = 1 from h] at this
      exact this
    · have : backShift E ≤ 0 := Nat.sInf_le h00
      omega
  · rintro ⟨h11, h00⟩
    have hle : backShift E ≤ 1 := Nat.sInf_le h11
    have hmem : ReachesTwin E (backShift E) := Nat.sInf_mem (s := {k | ReachesTwin E k}) ⟨1, h11⟩
    have hne : backShift E ≠ 0 := fun h => h00 (h ▸ hmem)
    omega

/-- Proposition 1.12(d): if one bound `B` on the number of steps works for every even `E ≥ 6`,
there are infinitely many twin primes. -/
theorem infinitely_many_twins_of_bounded {B : ℕ}
    (h : ∀ E, Even E → 6 ≤ E → ∃ k ≤ B, ReachesTwin E k) (N : ℕ) :
    ∃ t, N ≤ t ∧ IsLowerTwin t := by
  -- every component of a Goldbach pair of `2 * M!` is larger than `M`
  obtain ⟨M, hM⟩ : ∃ M, M = N + 2 * B + 3 := ⟨_, rfl⟩
  have hfac : M < M.factorial := Nat.lt_factorial_self (by omega)
  obtain ⟨k, hk, c, c', hc, hc', hsum, -, ht⟩ :=
    h (2 * M.factorial) ⟨M.factorial, by ring⟩ (by omega)
  have hbig : M < c := by
    by_contra hle
    have hd : c ∣ M.factorial := hc.dvd_factorial.2 (by omega)
    have hd' : c ∣ c' := (Nat.dvd_add_right (dvd_refl c)).1 (hsum ▸ hd.mul_left 2)
    have := (Nat.prime_dvd_prime_iff_eq hc hc').1 hd'
    omega
  exact ⟨c - 2 * k, by omega, ht⟩

/-! ### Shifted pairs and twin members (sections 1.2 and 1.3), and G1 -/

/-- Conjecture G1 (not on the page). Open: stated, not proved. -/
def TwoPairsConjecture : Prop :=
  ∀ E, Even E → 12 < E → ∃ p q r s, IsGoldbachPair E p q ∧ IsGoldbachPair E r s ∧ p ≠ r

/-- `E` has two Goldbach pairs one shift apart, `(p, q)` and `(p + 2, q - 2)`. -/
def HasShiftedPairs (E : ℕ) : Prop :=
  ∃ p q, IsGoldbachPair E p q ∧ IsGoldbachPair E (p + 2) (q - 2)

example : HasShiftedPairs 10 :=
  ⟨3, 7, ⟨by norm_num, by norm_num, by norm_num, rfl⟩, ⟨by norm_num, by norm_num, by norm_num, rfl⟩⟩

/-- Section 1.2: shifted pairs with `p > 3` occur only at multiples of 6. -/
theorem shifted_pairs_mod_six {E p q : ℕ} (h : IsGoldbachPair E p q)
    (h' : IsGoldbachPair E (p + 2) (q - 2)) (hp : 3 < p) : 6 ∣ E := by
  obtain ⟨hp1, hq1, hle, hsum⟩ := h
  obtain ⟨hp2, hq2, hle', hsum'⟩ := h'
  have h1 := lowerTwin_mod_six ⟨hp1, hp2⟩ hp
  have h2 := lowerTwin_mod_six (t := q - 2) ⟨hq2, by rwa [show q - 2 + 2 = q by omega]⟩ (by omega)
  omega

/-- Not on the page: the shifted-pair statement of section 1.2 implies that there are
infinitely many twin primes. -/
theorem infinitely_many_twins_of_shifted
    (h : ∀ E, 6 ∣ E → 4206 < E → HasShiftedPairs E) (N : ℕ) : ∃ t, N ≤ t ∧ IsLowerTwin t := by
  obtain ⟨p, q, ⟨hp, hq, hle, hsum⟩, ⟨hp', hq', hle', hsum'⟩⟩ :=
    h (6 * (N + 1000)) ⟨_, rfl⟩ (by omega)
  exact ⟨q - 2, by omega, hq', by rwa [show q - 2 + 2 = q by omega]⟩

/-- The twin-member statement (sections 1.2 and 1.3). Open: stated, not proved. -/
def TwinMemberConjecture : Prop :=
  ∀ E, Even E → 6 ≤ E → ∃ c c', c.Prime ∧ c'.Prime ∧ c + c' = E ∧
    if E % 6 = 2 then 2 ≤ c ∧ (c - 2).Prime else IsLowerTwin c

end MathResearch
