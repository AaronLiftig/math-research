import MathResearch.NumberTheory.Goldbach

/-!
# Counterexamples and corrected statements (research notes)

Each section names the statement on the page, shows in Lean where it fails as written, and proves
the corrected version where there is one.
-/

namespace MathResearch

/-! ### Proposition 1.3(a) -/

/-- A choice of primary representations below `E`: for every even `E'` with `6 ≤ E' < E`,
`sel E'` is a Goldbach pair of `E'`. Any tie-break rule gives one. -/
def IsSelection (sel : ℕ → ℕ × ℕ) (E : ℕ) : Prop :=
  ∀ E', Even E' → 6 ≤ E' → E' < E → IsGoldbachPair E' (sel E').1 (sel E').2

/-- Definition 1.2: `D(E) = 1` for the selection `sel`, that is, some Goldbach pair of `E` is at
distance 1 from the primary pair of some even `E'` with `6 ≤ E' < E`. Since twice the distance is
at least `E - E' ≥ 2`, this is the same as the minimum being 1, whether moves may go down or only
up. -/
def StepsBackOne (sel : ℕ → ℕ × ℕ) (E : ℕ) : Prop :=
  ∃ E' r s, Even E' ∧ 6 ≤ E' ∧ E' < E ∧ IsGoldbachPair E r s ∧
    twiceDist (sel E').1 (sel E').2 r s = 2

theorem sum_le_twiceDist (p q r s : ℕ) : ((r + s : ℕ) : ℤ) - (p + q : ℕ) ≤ twiceDist p q r s := by
  unfold twiceDist
  push_cast
  linarith [le_abs_self ((r : ℤ) - p), le_abs_self ((s : ℤ) - q)]

/-- Proposition 1.3(a), corrected: `D(E) = 1` exactly when a component of the primary pair of
`E - 2` is a lower twin prime. This holds for every tie-break rule. -/
theorem stepsBackOne_iff {sel : ℕ → ℕ × ℕ} {E : ℕ} (hE : Even E) (h8 : 8 ≤ E)
    (hsel : IsSelection sel E) :
    StepsBackOne sel E ↔ IsLowerTwin (sel (E - 2)).1 ∨ IsLowerTwin (sel (E - 2)).2 := by
  have hE2 : Even (E - 2) := by obtain ⟨m, hm⟩ := hE; exact ⟨m - 1, by omega⟩
  have hp := hsel (E - 2) hE2 (by omega) (by omega)
  constructor
  · rintro ⟨E', r, s, hE', h6, hlt, hrs, hd⟩
    have hp' := hsel E' hE' h6 hlt
    have hb := sum_le_twiceDist (sel E').1 (sel E').2 r s
    rw [hd, hrs.2.2.2, hp'.2.2.2] at hb
    obtain ⟨m, hm⟩ := hE
    obtain ⟨m', hm'⟩ := hE'
    have hEq : E' = E - 2 := by omega
    rw [hEq] at hd
    have hlt' : E - 2 < E := by omega
    exact (single_step_iff hE2 (by omega) hp).1 ⟨E, r, s, ⟨m, hm⟩, hlt', hrs, hd⟩
  · intro ht
    obtain ⟨E'', r, s, hE'', hlt, hrs, hd⟩ := (single_step_iff hE2 (by omega) hp).2 ht
    have hb := sum_le_twiceDist (sel (E - 2)).1 (sel (E - 2)).2 r s
    rw [hd, hrs.2.2.2, hp.2.2.2] at hb
    obtain ⟨m, hm⟩ := hE
    obtain ⟨m', hm'⟩ := hE''
    have hEq : E'' = E := by omega
    rw [hEq] at hrs
    have h6' : 6 ≤ E - 2 := by omega
    have hlt' : E - 2 < E := by omega
    exact ⟨E - 2, r, s, hE2, h6', hlt', hrs, hd⟩

/-- Proposition 1.3(a) as written ("a component of an earlier primary pair is a lower twin") is
false: the primary pair `3 + 3` of 6 always has the lower twin 3, yet `D(40) ≠ 1` for every
tie-break, because 38 is exceptional. -/
theorem prop_1_3a_as_written_fails {sel : ℕ → ℕ × ℕ} (hsel : IsSelection sel 40)
    (h6 : sel 6 = (3, 3)) : IsLowerTwin (sel 6).1 ∧ ¬ StepsBackOne sel 40 := by
  refine ⟨by rw [h6]; exact isLowerTwin_three, fun h => ?_⟩
  have hp := hsel 38 ⟨19, rfl⟩ (by norm_num) (by norm_num)
  have := (stepsBackOne_iff ⟨20, rfl⟩ (by norm_num) hsel).1 h
  obtain ⟨-, -, h3⟩ := exceptional_38
  have h4 := h3 _ _ hp
  rcases this with h | h
  · exact h4.1 h
  · exact h4.2 h

/-! ### Proposition 1.12(c) -/

/-- Proposition 1.12(c) is not contradicted by `E = 8 = 3 + 5`: 3 is a lower twin, so
`d(8) = 0`, and the right-hand side ("no component is a lower twin") fails too. -/
theorem backShift_eight : backShift 8 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact ⟨3, 5, by norm_num, by norm_num, rfl, by norm_num, by simpa using isLowerTwin_three⟩

/-! ### Section 1.2: shifted pairs -/

/-- Section 1.2, an earlier version of the page: "such pairs can occur only at multiples of 6 (for
`p > 3`) ... about two-thirds of even numbers can therefore never have them" overlooks `p = 3`: 10
(that version's own example), 16 and 22 have shifted pairs and are not multiples of 6. -/
theorem shifted_pairs_not_mod_six :
    HasShiftedPairs 10 ∧ HasShiftedPairs 16 ∧ HasShiftedPairs 22 ∧ ¬ 6 ∣ 10 ∧ ¬ 6 ∣ 16 ∧
      ¬ 6 ∣ 22 := by
  refine ⟨⟨3, 7, ?_, ?_⟩, ⟨3, 13, ?_, ?_⟩, ⟨3, 19, ?_, ?_⟩, by norm_num, by norm_num, by norm_num⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Section 4.2, T3 -/

/-- T3 ("A + B ≥ 2^n") with no hypotheses is false: `A = B = 1`, `n = 2`. The true reading with
`A^n + B^n = C^n` is `corner_bound` in `Beal.lean`. -/
theorem corner_bound_as_written_fails : ¬ ∀ A B n : ℕ, 0 < A → 0 < B → 2 ^ n ≤ A + B :=
  fun h => absurd (h 1 1 2 one_pos one_pos) (by norm_num)

/-! ### Problem 4.1, `k = 2` -/

/-- Problem 4.1, `k = 2`: "every odd `r`-th power occurs" needs "greater than 1": with `n ≥ 1`,
`(n+1)^2 - n^2 = 2n + 1 ≥ 3`, so the power `1 = 1^r` never occurs. -/
theorem k_two_one_missing (n : ℕ) (hn : 1 ≤ n) : (n + 1) ^ 2 - n ^ 2 ≠ 1 := by
  rw [show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, Nat.add_sub_cancel_left]
  omega

end MathResearch
