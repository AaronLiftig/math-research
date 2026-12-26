import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Fermat's theorem on `x^4 - y^4 = z^2` (used in research notes, section 4.3, Theorem 4.5)

The difference of two fourth powers of positive integers is never a positive square. The proof is
Fermat's descent on `x`, through the classification of coprime Pythagorean triples.
-/

namespace MathResearch

/-- A positive integer that is a square up to sign is the square of a positive integer. -/
theorem exists_pos_sq {r a : ℤ} (hr : 0 < r) (h : r = a ^ 2 ∨ r = -a ^ 2) :
    ∃ b : ℕ, 0 < b ∧ r = (b : ℤ) ^ 2 := by
  rcases h with h | h
  · refine ⟨a.natAbs, Int.natAbs_pos.2 ?_, by rw [Int.natAbs_sq, h]⟩
    rintro rfl
    norm_num at h
    omega
  · nlinarith [sq_nonneg a]

/-- Descent step for even `y`: if `x^2 = m^2 + n^2` and `y^2 = 2mn` with `m`, `n` positive and
coprime and `m` odd, there is a solution of `b^4 + c^2 = a^4` with `a < x`. -/
theorem descent_even {x y : ℕ} {m n : ℤ} (hx : 0 < x) (hm : 0 < m) (hn : 0 < n)
    (hodd : m % 2 = 1) (hcop : Int.gcd m n = 1) (h1 : (x : ℤ) ^ 2 = m ^ 2 + n ^ 2)
    (h2 : (y : ℤ) ^ 2 = 2 * m * n) :
    ∃ a b c : ℕ, a < x ∧ 0 < b ∧ 0 < c ∧ b ^ 4 + c ^ 2 = a ^ 4 := by
  have ht : PythagoreanTriple m n x := by unfold PythagoreanTriple; nlinarith
  obtain ⟨r, s, hr, hs, hxr, hrs, -, hr0⟩ :=
    ht.coprime_classification' hcop hodd (by exact_mod_cast hx)
  have hrs0 : 0 < r * s := by nlinarith
  have hrpos : 0 < r := lt_of_le_of_ne hr0 (by rintro rfl; simp at hrs0)
  have hspos : 0 < s := pos_of_mul_pos_right hrs0 hr0
  have hdpos : 0 < r ^ 2 - s ^ 2 := hr ▸ hm
  obtain ⟨w, hw⟩ : (2 : ℤ) ∣ y := by
    have : (2 : ℤ) ∣ (y : ℤ) ^ 2 := ⟨m * n, by rw [h2]; ring⟩
    exact Int.prime_two.dvd_of_dvd_pow this
  have hw2 : r * (s * (r ^ 2 - s ^ 2)) = w ^ 2 := by
    have : 4 * (r * (s * (r ^ 2 - s ^ 2))) = 4 * w ^ 2 := by
      have h3 := h2
      rw [hw, hr, hs] at h3
      linarith
    linarith
  have hc : IsCoprime r s := Int.isCoprime_iff_gcd_eq_one.2 hrs
  have hrd : IsCoprime r (r ^ 2 - s ^ 2) := by
    obtain ⟨u, v, huv⟩ := hc.pow_right (n := 2)
    exact ⟨u + v * r, -v, by linear_combination huv⟩
  have hsd : IsCoprime s (r ^ 2 - s ^ 2) := by
    obtain ⟨u, v, huv⟩ := hc.symm.pow_right (n := 2)
    exact ⟨u + v * s, v, by linear_combination huv⟩
  obtain ⟨a₀, ha₀⟩ := Int.sq_of_gcd_eq_one
    (Int.isCoprime_iff_gcd_eq_one.1 (hc.mul_right hrd)) hw2
  obtain ⟨b₀, hb₀⟩ := Int.sq_of_gcd_eq_one (a := s) (b := r * (r ^ 2 - s ^ 2)) (c := w)
    (Int.isCoprime_iff_gcd_eq_one.1 (hc.symm.mul_right hsd)) (by rw [← hw2]; ring)
  obtain ⟨c₀, hc₀⟩ := Int.sq_of_gcd_eq_one (a := r ^ 2 - s ^ 2) (b := r * s) (c := w)
    (Int.isCoprime_iff_gcd_eq_one.1 (hrd.symm.mul_right hsd.symm)) (by rw [← hw2]; ring)
  obtain ⟨a, ha, ha'⟩ := exists_pos_sq hrpos ha₀
  obtain ⟨b, hb, hb'⟩ := exists_pos_sq hspos hb₀
  obtain ⟨c, hc1, hc'⟩ := exists_pos_sq hdpos hc₀
  refine ⟨a, b, c, ?_, hb, hc1, ?_⟩
  · have : (a : ℤ) < x := by
      have h3 : (1 : ℤ) ≤ a := by exact_mod_cast ha
      rw [hxr, ha']
      nlinarith [pow_pos hspos 2, sq_nonneg ((a : ℤ) ^ 2 - a), pow_pos (lt_of_lt_of_le one_pos h3) 2]
    exact_mod_cast this
  · have : (b : ℤ) ^ 4 + (c : ℤ) ^ 2 = (a : ℤ) ^ 4 := by
      rw [← hc', ha', hb']; ring
    exact_mod_cast this

/-- Fermat's right triangle theorem: `x^4 - y^4 = z^2` has no solution in positive integers,
written without subtraction. -/
theorem fermat_right_triangle : ∀ x y z : ℕ, 0 < y → 0 < z → y ^ 4 + z ^ 2 ≠ x ^ 4 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro y z hy hz h
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · have := pow_pos hy 4; simp at h; omega
    · exact h0
  by_cases hcop : Nat.Coprime x y
  swap
  · obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcop
    obtain ⟨x', rfl⟩ := hpx
    obtain ⟨y', rfl⟩ := hpy
    have hpz : p ^ 2 ∣ z := by
      have h4 : (p ^ 2) ^ 2 ∣ z ^ 2 := by
        refine (Nat.dvd_add_right (show (p ^ 2) ^ 2 ∣ (p * y') ^ 4 from ⟨y' ^ 4, by ring⟩)).1 ?_
        rw [h]; exact ⟨x' ^ 4, by ring⟩
      exact (Nat.pow_dvd_pow_iff two_ne_zero).1 h4
    obtain ⟨z', rfl⟩ := hpz
    refine ih x' ?_ y' z' (Nat.pos_of_mul_pos_left hy) (Nat.pos_of_mul_pos_left hz) ?_
    · have := Nat.pos_of_mul_pos_left hx
      nlinarith [hp.two_le]
    · apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 4)
      linarith
  have hZ : ((y : ℤ) ^ 2) ^ 2 + (z : ℤ) ^ 2 = ((x : ℤ) ^ 2) ^ 2 := by
    have : (y : ℤ) ^ 4 + (z : ℤ) ^ 2 = (x : ℤ) ^ 4 := by exact_mod_cast h
    linear_combination this
  have hxy : IsCoprime (x : ℤ) y := Nat.isCoprime_iff_coprime.2 hcop
  have hyz : IsCoprime ((y : ℤ) ^ 2) z := by
    obtain ⟨u, v, huv⟩ := (hxy.symm.pow (m := 2) (n := 4))
    have h5 : IsCoprime ((y : ℤ) ^ 2) ((z : ℤ) ^ 2) :=
      ⟨u + v * (y : ℤ) ^ 2, v, by linear_combination huv + v * hZ⟩
    exact (IsCoprime.pow_right_iff two_pos).1 h5
  have hx2 : (0 : ℤ) < (x : ℤ) ^ 2 := by positivity
  rcases Nat.even_or_odd y with hye | hyo
  · -- `y` even
    have hzo : (z : ℤ) % 2 = 1 := by
      by_contra hne
      have h2z : (2 : ℤ) ∣ z := by omega
      have h2y : (2 : ℤ) ∣ (y : ℤ) ^ 2 :=
        dvd_pow (by exact_mod_cast hye.two_dvd) two_ne_zero
      exact Int.prime_two.not_isUnit (hyz.isUnit_of_dvd' h2y h2z)
    have ht : PythagoreanTriple (z : ℤ) ((y : ℤ) ^ 2) ((x : ℤ) ^ 2) := by
      unfold PythagoreanTriple; linear_combination hZ
    obtain ⟨m, n, hzm, hym, hxm, hmn, hpar, hm0⟩ :=
      ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.1 hyz.symm) hzo hx2
    have hy2 : (0 : ℤ) < (y : ℤ) ^ 2 := by positivity
    have hmn0 : 0 < m * n := by nlinarith
    have hm : 0 < m := lt_of_le_of_ne hm0 (by rintro rfl; simp at hmn0)
    have hn : 0 < n := pos_of_mul_pos_right hmn0 hm0
    obtain ⟨a, b, c, hax, hb, hc, habc⟩ : ∃ a b c : ℕ,
        a < x ∧ 0 < b ∧ 0 < c ∧ b ^ 4 + c ^ 2 = a ^ 4 := by
      rcases hpar with ⟨-, hno⟩ | ⟨hmo, -⟩
      · exact descent_even hx hn hm hno (by rw [Int.gcd_comm]; exact hmn)
          (by rw [hxm]; ring) (by rw [hym]; ring)
      · exact descent_even hx hm hn hmo hmn hxm hym
    exact ih a hax b c hb hc habc
  · -- `y` odd
    have hyo' : ((y : ℤ) ^ 2) % 2 = 1 := by
      have : Odd ((y : ℤ) ^ 2) := by exact_mod_cast hyo.pow
      exact Int.odd_iff.1 this
    have ht : PythagoreanTriple ((y : ℤ) ^ 2) (z : ℤ) ((x : ℤ) ^ 2) := by
      unfold PythagoreanTriple; linear_combination hZ
    obtain ⟨m, n, hym, hzm, hxm, -, -, -⟩ :=
      ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.1 hyz) hyo' hx2
    have hn : n ≠ 0 := by
      rintro rfl
      have : (z : ℤ) = 0 := by rw [hzm]; ring
      omega
    refine ih m.natAbs ?_ n.natAbs (x * y) (Int.natAbs_pos.2 hn) (Nat.mul_pos hx hy) ?_
    · have h3 : m ^ 2 < (x : ℤ) ^ 2 := by
        have := pow_pos (abs_pos.2 hn) 2
        rw [sq_abs] at this
        linarith
      have h4 := sq_lt_sq.1 h3
      rw [Nat.abs_cast, Int.abs_eq_natAbs] at h4
      exact_mod_cast h4
    · have h6 : ((n.natAbs : ℕ) : ℤ) ^ 4 + ((x : ℤ) * y) ^ 2 = ((m.natAbs : ℕ) : ℤ) ^ 4 := by
        rw [show ((n.natAbs : ℕ) : ℤ) ^ 4 = (((n.natAbs : ℕ) : ℤ) ^ 2) ^ 2 by ring,
          show ((m.natAbs : ℕ) : ℤ) ^ 4 = (((m.natAbs : ℕ) : ℤ) ^ 2) ^ 2 by ring,
          Int.natAbs_sq, Int.natAbs_sq, mul_pow, hxm, hym]
        ring
      exact_mod_cast h6

-- With `z = 0` allowed there are solutions, and squares cannot replace fourth powers.
example : 1 ^ 4 + 0 ^ 2 = 1 ^ 4 ∧ 4 ^ 2 + 3 ^ 2 = 5 ^ 2 := by norm_num

end MathResearch
