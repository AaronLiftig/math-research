import Mathlib.NumberTheory.Bertrand
import MathResearch.NumberTheory.Euclid

/-!
# How the open conjectures of the notes are related

The remarks after Theorem 1.9, in section 1.3 and after Conjecture 2.1. The conjectures themselves
stay open: only the relations between them are proved.
-/

namespace MathResearch

/-! ### Section 1.2: the two halves of the conjecture in A343974 -/

/-- The conjecture recorded in OEIS A343974, with its converse: the exceptional numbers are exactly
the `E ≥ 6` with `E ≡ 2 (mod 6)` and `E - 3` composite. Theorem 1.9 settles the class
`E ≡ 2 (mod 6)`, so all that is left is that no other `E` is exceptional. -/
theorem a343974_iff :
    (∀ E, IsExceptional E ↔ 6 ≤ E ∧ E % 6 = 2 ∧ IsComposite (E - 3)) ↔
      ExceptionalModSixConjecture := by
  constructor
  · exact fun h E hE => ((h E).1 hE).2.1
  · intro h E
    constructor
    · exact fun hE => ⟨hE.2.1, h E hE, (exceptional_iff (h E hE) hE.2.1).1 hE⟩
    · exact fun ⟨h6, hmod, hc⟩ => (exceptional_iff hmod h6).2 hc

/-! ### Sections 1.2 and 1.3: the twin-member statement, Pandey's statement and A343974 -/

/-- Some Goldbach pair of `E`, in either order, has a lower twin as a component. -/
def HasLowerTwinMember (E : ℕ) : Prop :=
  ∃ c c', c.Prime ∧ c'.Prime ∧ c + c' = E ∧ IsLowerTwin c

/-- Pandey's statement: every even `E ≥ 6` has a Goldbach pair with a member of a twin prime pair,
lower or upper. A conjecture: stated, not proved. -/
def PandeyStatement : Prop :=
  ∀ E, Even E → 6 ≤ E → ∃ c c', c.Prime ∧ c'.Prime ∧ c + c' = E ∧
    (IsLowerTwin c ∨ (2 ≤ c ∧ IsLowerTwin (c - 2)))

theorem not_exceptional_iff {E : ℕ} (hE : Even E) (h6 : 6 ≤ E) :
    ¬ IsExceptional E ↔ HasLowerTwinMember E := by
  constructor
  · intro h
    by_contra hno
    refine h ⟨hE, h6, fun p q ⟨hp, hq, _, hs⟩ => ⟨fun ht => hno ⟨p, q, hp, hq, hs, ht⟩,
      fun ht => hno ⟨q, p, hq, hp, by omega, ht⟩⟩⟩
  · rintro ⟨c, c', hc, hc', hs, ht⟩ ⟨-, -, h⟩
    rcases le_total c c' with hle | hle
    · exact (h c c' ⟨hc, hc', hle, hs⟩).1 ht
    · exact (h c' c ⟨hc', hc, hle, by omega⟩).2 ht

/-- Section 1.2: the lower-member part of the twin-member statement, for `E ≡ 0` or `4 (mod 6)`,
is exactly the open half of the conjecture in A343974. -/
theorem lower_part_iff_modSix :
    (∀ E, Even E → 6 ≤ E → E % 6 ≠ 2 → HasLowerTwinMember E) ↔ ExceptionalModSixConjecture := by
  constructor
  · intro h E hE
    by_contra hmod
    exact (not_exceptional_iff hE.1 hE.2.1).2 (h E hE.1 hE.2.1 hmod) hE
  · exact fun h E hE h6 hmod => (not_exceptional_iff hE h6).1 fun hx => hmod (h E hx)

/-- The orientation result: for `E ≡ 4 (mod 6)` a twin member can only be, or can be replaced by,
a lower one. -/
theorem lower_of_twin_member {E c c' : ℕ} (hmod : E % 6 = 4) (hc : c.Prime) (hc' : c'.Prime)
    (hs : c + c' = E) (ht : IsLowerTwin c ∨ (2 ≤ c ∧ IsLowerTwin (c - 2))) :
    HasLowerTwinMember E := by
  rcases ht with ht | ⟨h2, ht⟩
  · exact ⟨c, c', hc, hc', hs, ht⟩
  · by_cases h3 : 3 < c - 2
    · have := lowerTwin_mod_six ht h3
      obtain rfl := prime_eq_three hc' (by omega)
      exact ⟨3, c, hc', hc, by omega, isLowerTwin_three⟩
    · have h5 : c = 5 := by
        have h4 := ht.1.two_le
        have : c - 2 ≠ 2 := fun h => not_isLowerTwin_two (h ▸ ht)
        omega
      subst h5
      exact ⟨5, c', hc, hc', hs, by constructor <;> norm_num⟩

/-- Section 1.2: if Pandey's statement holds, the case `E ≡ 0 (mod 6)` of the twin-member statement
alone is equivalent to the open half of the conjecture in A343974. -/
theorem zero_part_iff_modSix_of_pandey (hP : PandeyStatement) :
    (∀ E, 6 ≤ E → E % 6 = 0 → HasLowerTwinMember E) ↔ ExceptionalModSixConjecture := by
  rw [← lower_part_iff_modSix]
  constructor
  · intro h E hE h6 hmod
    have h2 := Nat.even_iff.1 hE
    rcases (by omega : E % 6 = 0 ∨ E % 6 = 4) with h0 | h4
    · exact h E h6 h0
    · obtain ⟨c, c', hc, hc', hs, ht⟩ := hP E hE h6
      exact lower_of_twin_member h4 hc hc' hs ht
  · exact fun h E h6 h0 => h E (Nat.even_iff.2 (by omega)) h6 (by omega)

/-! ### Section 2.1: comparison with a short-interval conjecture -/

/-- For every prime `r ≥ 5` there is a twin prime pair between `(r - 2)^2` and `r^2`. A conjecture
proposed by Morpurgo: stated, not proved. -/
def TwinShortIntervalConjecture : Prop :=
  ∀ r, r.Prime → 5 ≤ r → ∃ t, IsLowerTwin t ∧ (r - 2) ^ 2 ≤ t ∧ t + 2 ≤ r ^ 2

/-- Section 2.1: Conjecture 2.1 is no stronger than the short-interval conjecture, which implies
it. By Bertrand's postulate a whole short interval lies between consecutive Euclid numbers. -/
theorem between_euclid_of_short_interval (h : TwinShortIntervalConjecture) :
    TwinBetweenEuclidConjecture := by
  intro p q h3 hp hq hpq hcons
  have key : ∃ r, r.Prime ∧ 5 ≤ r ∧ primorial p + 1 < (r - 2) ^ 2 ∧ r ^ 2 ≤ primorial q := by
    have hmul : q * primorial p ≤ primorial q := by
      refine Nat.le_of_dvd (primorial_pos q) (Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_
        (prime_dvd_primorial hq le_rfl) (primorial_dvd hpq.le))
      exact (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd => by
        have := hq.dvd_primorial_iff.1 hd
        omega
    have p3 : primorial 3 = 6 := by decide
    have p5 : primorial 5 = 30 := by decide
    by_cases h7 : 7 ≤ p
    · have hP : 210 ≤ primorial p := by
        have p7 : primorial 7 = 210 := by decide
        exact p7 ▸ Nat.le_of_dvd (primorial_pos p) (primorial_dvd h7)
      set P := primorial p
      set s := Nat.sqrt P
      have hs1 : s * s ≤ P := Nat.sqrt_le P
      have hs2 : P < (s + 1) * (s + 1) := Nat.lt_succ_sqrt P
      have hs3 : 14 ≤ s := Nat.le_sqrt.2 (by omega)
      obtain ⟨r, hr, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (s + 3) (by omega)
      refine ⟨r, hr, by omega, ?_, ?_⟩
      · have : s + 2 ≤ r - 2 := by omega
        nlinarith [Nat.pow_le_pow_left this 2]
      · have h11 : 11 ≤ q := by
          by_contra hlt
          have : q = 8 ∨ q = 9 ∨ q = 10 := by omega
          rcases this with rfl | rfl | rfl <;> revert hq <;> decide
        have h1 : r ^ 2 ≤ (2 * (s + 3)) ^ 2 := Nat.pow_le_pow_left hle 2
        have h2 : 11 * P ≤ q * P := Nat.mul_le_mul_right P h11
        nlinarith
    · have : p = 3 ∨ p = 5 := by
        have : p ≠ 4 := by rintro rfl; revert hp; decide
        have : p ≠ 6 := by rintro rfl; revert hp; decide
        omega
      rcases this with rfl | rfl
      · exact ⟨5, by norm_num, le_rfl, by omega, by
          have : 5 * 6 ≤ q * primorial 3 := p3 ▸ Nat.mul_le_mul_right 6 (by
            by_contra hlt
            obtain rfl : q = 4 := by omega
            revert hq; decide)
          omega⟩
      · exact ⟨11, by norm_num, by norm_num, by omega, by
          have : 6 * 30 ≤ q * primorial 5 := p5 ▸ Nat.mul_le_mul_right 30 (by omega)
          omega⟩
  obtain ⟨r, hr, h5, hlo, hhi⟩ := key
  obtain ⟨t, ht, h1, h2⟩ := h r hr h5
  exact ⟨t, ht, by omega, by omega⟩

end MathResearch
