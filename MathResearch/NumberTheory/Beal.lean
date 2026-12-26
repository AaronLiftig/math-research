import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import MathResearch.NumberTheory.FourthPowers
import MathResearch.NumberTheory.Gnomons

/-!
# Consecutive powers and the remnant framework (research notes, sections 4.1 to 4.4)

Deep theorems that Mathlib does not have (Ljunggren's theorem, the theorem of Darmon and Merel,
Mihăilescu's theorem) appear as named `Prop` definitions and enter a result only as a visible
hypothesis.
-/

namespace MathResearch

/-! ### Section 4.1: Problem 4.1, known cases -/

theorem succ_sq_sub_sq (n : ℕ) : (n + 1) ^ 2 - n ^ 2 = 2 * n + 1 := by
  rw [show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, Nat.add_sub_cancel_left]

/-- Problem 4.1, `k = 2`: `(n+1)^2 - n^2 = 2n + 1`, so every odd `r`-th power greater than 1
occurs (the power 1 would need `n = 0`). -/
theorem k_two_every_odd_power {y r : ℕ} (hy : Odd y) (hy3 : 3 ≤ y) (hr : 1 ≤ r) :
    ∃ n, 1 ≤ n ∧ (n + 1) ^ 2 - n ^ 2 = y ^ r := by
  obtain ⟨m, hm⟩ := hy.pow (n := r)
  have hge : y ≤ y ^ r := Nat.le_self_pow (by omega) y
  exact ⟨m, by omega, by rw [succ_sq_sub_sq]; omega⟩

/-- Problem 4.1, `k = 2`: conversely every value is odd. -/
theorem k_two_odd (n : ℕ) : Odd ((n + 1) ^ 2 - n ^ 2) := by
  rw [succ_sq_sub_sq]; exact odd_two_mul_add_one n

/-- Problem 4.1, `r = k`: no solutions, given Fermat's Last Theorem for the exponent `k`. -/
theorem r_eq_k_no_solution {k n y : ℕ} (hk : FermatLastTheoremFor k) (hn : 1 ≤ n) (hy : 1 ≤ y) :
    (n + 1) ^ k - n ^ k ≠ y ^ k := by
  intro h
  have hle : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  exact hk n y (n + 1) (by omega) (by omega) (by omega) (by omega)

/-- Problem 4.1, `r = k = 3`, unconditional (Mathlib's proof of the case 3 of Fermat). -/
theorem r_eq_k_three {n y : ℕ} (hn : 1 ≤ n) (hy : 1 ≤ y) : (n + 1) ^ 3 - n ^ 3 ≠ y ^ 3 :=
  r_eq_k_no_solution fermatLastTheoremThree hn hy

/-- Problem 4.1, `r = k = 4`, unconditional (Mathlib's proof of the case 4 of Fermat). -/
theorem r_eq_k_four {n y : ℕ} (hn : 1 ≤ n) (hy : 1 ≤ y) : (n + 1) ^ 4 - n ^ 4 ≠ y ^ 4 :=
  r_eq_k_no_solution fermatLastTheoremFour hn hy

theorem succ_cube_sub_cube (n : ℕ) : (n + 1) ^ 3 - n ^ 3 = 3 * n ^ 2 + 3 * n + 1 := by
  rw [show (n + 1) ^ 3 = n ^ 3 + (3 * n ^ 2 + 3 * n + 1) by ring, Nat.add_sub_cancel_left]

/-- Problem 4.1, `k = 3`: the equation becomes `3 (2n + 1)^2 + 1 = 4 y^r`. -/
theorem k_three_form (n : ℕ) : 4 * ((n + 1) ^ 3 - n ^ 3) = 3 * (2 * n + 1) ^ 2 + 1 := by
  rw [succ_cube_sub_cube]; ring

/-- Ljunggren's theorem, as reported in the literature review: `3x^2 + 1 = 4y^m` with `m ≥ 3` has
only the solution `x = y = 1` in positive integers. Not proved here. -/
def LjunggrenStatement : Prop :=
  ∀ x y m : ℕ, 3 ≤ m → 3 * x ^ 2 + 1 = 4 * y ^ m → x = 1 ∧ y = 1

/-- Problem 4.1, `k = 3`, `r ≥ 3`: no solutions with `n ≥ 1`, given Ljunggren's theorem. -/
theorem k_three_no_solution (hL : LjunggrenStatement) {n r y : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r) :
    (n + 1) ^ 3 - n ^ 3 ≠ y ^ r := by
  intro h
  have := hL (2 * n + 1) y r hr (by rw [← k_three_form, h])
  omega

/-- Problem 4.1, `k = 3`, `r = 2`: one step of the Pell recursion preserves
`3n^2 + 3n + 1 = y^2`. -/
theorem pell_step {n y : ℕ} (h : 3 * n ^ 2 + 3 * n + 1 = y ^ 2) :
    3 * (7 * n + 4 * y + 3) ^ 2 + 3 * (7 * n + 4 * y + 3) + 1 = (12 * n + 7 * y + 6) ^ 2 := by
  zify at h ⊢
  linear_combination h

/-- Problem 4.1, `k = 3`, `r = 2`: infinitely many solutions, from `n = 7` (`3·7^2 + 3·7 + 1 = 13^2`)
by the Pell recursion `n ↦ 7n + 4y + 3`, `y ↦ 12n + 7y + 6` (giving 104, 1455, ...). -/
theorem k_three_squares_infinite (N : ℕ) : ∃ n, N ≤ n ∧ ∃ y, (n + 1) ^ 3 - n ^ 3 = y ^ 2 := by
  have key : ∀ N, ∃ n y, N ≤ n ∧ 3 * n ^ 2 + 3 * n + 1 = y ^ 2 := by
    intro N
    induction N with
    | zero => exact ⟨7, 13, by norm_num, by norm_num⟩
    | succ N ih =>
      obtain ⟨n, y, hn, h⟩ := ih
      exact ⟨7 * n + 4 * y + 3, 12 * n + 7 * y + 6, by omega, pell_step h⟩
  obtain ⟨n, y, hn, h⟩ := key N
  exact ⟨n, hn, y, by rw [succ_cube_sub_cube, h]⟩

example : (7 + 1) ^ 3 - 7 ^ 3 = 13 ^ 2 ∧ (104 + 1) ^ 3 - 104 ^ 3 = 181 ^ 2 ∧
    (1455 + 1) ^ 3 - 1455 ^ 3 = 2521 ^ 2 := by norm_num

/-- The case `y = 1` of the theorem of Darmon and Merel (1997): for `r ≥ 3`, `x^r + 1 = 2z^r` in
positive integers forces `x = 1`. Not proved here. -/
def DarmonMerelStatement : Prop :=
  ∀ r x z : ℕ, 3 ≤ r → 0 < x → x ^ r + 1 = 2 * z ^ r → x = 1

theorem succ_four_sub_four (n : ℕ) :
    (n + 1) ^ 4 - n ^ 4 = (2 * n + 1) * (2 * n ^ 2 + 2 * n + 1) := by
  rw [show (n + 1) ^ 4 = n ^ 4 + (2 * n + 1) * (2 * n ^ 2 + 2 * n + 1) by ring,
    Nat.add_sub_cancel_left]

/-- Problem 4.1, `k = 4`, `r ≥ 3`: no solutions with `n ≥ 1`, given the theorem of Darmon and Merel.
The two factors `2n + 1` and `2n^2 + 2n + 1` are coprime, so both are `r`-th powers, `u^r` and
`v^r`, and `(u^2)^r + 1 = 2 v^r`. -/
theorem k_four_no_solution (hDM : DarmonMerelStatement) {n r y : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r) :
    (n + 1) ^ 4 - n ^ 4 ≠ y ^ r := by
  intro h
  rw [succ_four_sub_four] at h
  have hcop : Nat.Coprime (2 * n + 1) (2 * n ^ 2 + 2 * n + 1) := by
    rw [← Nat.isCoprime_iff_coprime]
    refine ⟨-(2 * n + 1), 2, ?_⟩
    push_cast; ring
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hcop) h
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hcop.symm)
    (by rw [mul_comm]; exact h)
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | h0
    · rw [zero_pow (by omega)] at hu; omega
    · exact h0
  have key : (u ^ 2) ^ r + 1 = 2 * v ^ r := by
    rw [← pow_mul, mul_comm 2 r, pow_mul, ← hu, ← hv]; ring
  have h1 := hDM r (u ^ 2) v hr (by positivity) key
  have hu1 : u = 1 := by
    rcases Nat.lt_or_ge u 2 with h2 | h2
    · omega
    · have : 4 ≤ u ^ 2 := by nlinarith
      omega
  rw [hu1, one_pow] at hu
  omega

/-! ### Perfect powers through exponents of primes -/

/-- If `g` divides every exponent in the factorization of `N ≠ 0`, then `N` is a `g`-th power. -/
theorem exists_pow_of_dvd_factorization {N g : ℕ} (hN : N ≠ 0)
    (h : ∀ p, g ∣ N.factorization p) : ∃ M, N = M ^ g := by
  refine ⟨N.factorization.prod fun p e => p ^ (e / g), ?_⟩
  unfold Finsupp.prod
  rw [← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN]
  unfold Finsupp.prod
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul, Nat.div_mul_cancel (h p)]

/-- The core of Theorem 4.4 and the scaffolding dichotomy: for `L, z ≥ 1` and `N ≥ 1`, some
`w^L · N` with `w ≥ 1` is a `z`-th power exactly when `gcd(L, z)` divides the exponent of every
prime in `N`. -/
theorem exists_pow_mul_eq_pow_iff {L z N : ℕ} (hL : 0 < L) (hz : 0 < z) (hN : N ≠ 0) :
    (∃ w C, 0 < w ∧ w ^ L * N = C ^ z) ↔ ∀ p, Nat.gcd L z ∣ N.factorization p := by
  constructor
  · rintro ⟨w, C, hw, h⟩ p
    have hC : C ≠ 0 := by
      rintro rfl
      rw [zero_pow hz.ne'] at h
      exact (mul_ne_zero (pow_ne_zero _ hw.ne') hN) h
    have e := congrArg (fun n => n.factorization p) h
    simp only [Nat.factorization_mul (pow_ne_zero _ hw.ne') hN, Nat.factorization_pow,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    have h1 : Nat.gcd L z ∣ L * w.factorization p := (Nat.gcd_dvd_left L z).mul_right _
    have h2 : Nat.gcd L z ∣ z * C.factorization p := (Nat.gcd_dvd_right L z).mul_right _
    rw [← e] at h2
    exact (Nat.dvd_add_right h1).1 h2
  · intro h
    obtain ⟨M, rfl⟩ := exists_pow_of_dvd_factorization hN h
    have hg : 0 < Nat.gcd L z := Nat.gcd_pos_of_pos_left z hL
    have hM : M ≠ 0 := by rintro rfl; exact hN (zero_pow hg.ne')
    rcases Nat.lt_or_ge (Nat.gcd L z) z with hlt | hge
    · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hlt
      have hdm := Nat.div_add_mod (L * m) z
      rw [hm] at hdm
      obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
      refine ⟨M ^ (m * z'), M ^ (L * m / (z' + 1) * z' + Nat.gcd L (z' + 1)),
        pow_pos (Nat.pos_of_ne_zero hM) _, ?_⟩
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      set q := L * m / (z' + 1)
      set g := Nat.gcd L (z' + 1)
      have : L * m = (z' + 1) * q + g := hdm.symm
      nlinarith
    · have hgz : Nat.gcd L z = z := le_antisymm (Nat.gcd_le_right _ hz) hge
      exact ⟨1, M, one_pos, by rw [one_pow, one_mul, hgz]⟩

/-! ### Section 4.3: Theorem 4.4, the absorption criterion -/

/-- Theorem 4.4 (absorption criterion). "A common factor absorbs the remnant" is read as: the
equation `a^x + b^y = N` is multiplied through by one factor `F ≥ 1` such that `F a^x = A^x`,
`F b^y = B^y` and `F N = C^z`. This is possible exactly when `g = gcd(lcm(x, y), z)` divides the
exponent of every prime in `N`; since `g` divides `z`, that is the page's condition that `g`
divides `h`, the gcd of the exponents of the remnant. Coprimality of `a` and `b` is not needed. -/
theorem absorption_criterion {a b x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) :
    (∃ F A B C, 0 < F ∧ F * a ^ x = A ^ x ∧ F * b ^ y = B ^ y ∧ F * (a ^ x + b ^ y) = C ^ z) ↔
      ∀ p, Nat.gcd (Nat.lcm x y) z ∣ (a ^ x + b ^ y).factorization p := by
  have hN : a ^ x + b ^ y ≠ 0 := by positivity
  have hL : 0 < Nat.lcm x y := Nat.lcm_pos hx hy
  constructor
  · rintro ⟨F, A, B, C, hF, hA, hB, hC⟩
    have hdiv : ∀ {c e D : ℕ}, 0 < c → 0 < e → F * c ^ e = D ^ e → ∀ p, e ∣ F.factorization p := by
      intro c e D hc he hD p
      have hD0 : D ≠ 0 := by
        rintro rfl
        rw [zero_pow he.ne'] at hD
        exact (mul_ne_zero hF.ne' (pow_ne_zero _ hc.ne')) hD
      have e1 := congrArg (fun n => n.factorization p) hD
      simp only [Nat.factorization_mul hF.ne' (pow_ne_zero _ hc.ne'), Nat.factorization_pow,
        FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1
      exact (Nat.dvd_add_left (dvd_mul_right e _)).1 (e1 ▸ dvd_mul_right e _)
    have hLF : ∀ p, Nat.lcm x y ∣ F.factorization p := fun p =>
      Nat.lcm_dvd (hdiv ha hx hA p) (hdiv hb hy hB p)
    have hFw : ∃ w C', 0 < w ∧ w ^ Nat.lcm x y * (a ^ x + b ^ y) = C' ^ z := by
      obtain ⟨w, hw⟩ := exists_pow_of_dvd_factorization hF.ne' hLF
      refine ⟨w, C, Nat.pos_of_ne_zero (by rintro rfl; rw [zero_pow hL.ne'] at hw; omega), ?_⟩
      rw [← hw, hC]
    exact (exists_pow_mul_eq_pow_iff hL hz hN).1 hFw
  · intro h
    obtain ⟨w, C, hw, hC⟩ := (exists_pow_mul_eq_pow_iff hL hz hN).2 h
    refine ⟨w ^ Nat.lcm x y, w ^ (Nat.lcm x y / x) * a, w ^ (Nat.lcm x y / y) * b, C,
      pow_pos hw _, ?_, ?_, hC⟩
    · rw [mul_pow, ← pow_mul, Nat.div_mul_cancel (Nat.dvd_lcm_left x y)]
    · rw [mul_pow, ← pow_mul, Nat.div_mul_cancel (Nat.dvd_lcm_right x y)]

/-- Theorem 4.4, first example: `2^3 + 3^4 = 89` lifts to `(2·89^8)^3 + (3·89^6)^4 = (89^5)^5`,
by the common factor `89^24 = (89^2)^12`. -/
theorem lift_eighty_nine : 2 ^ 3 + 3 ^ 4 = 89 ∧
    (2 * 89 ^ 8) ^ 3 + (3 * 89 ^ 6) ^ 4 = (89 ^ 5) ^ 5 := by norm_num

/-- Theorem 4.4, second example: `5^4 + 7^3 = 11^2 · 2^3`, and its lift for `z = 5`. -/
theorem lift_nine_six_eight : 5 ^ 4 + 7 ^ 3 = 11 ^ 2 * 2 ^ 3 ∧
    (5 * 2 ^ 3 * 11 ^ 12) ^ 4 + (7 * 2 ^ 4 * 11 ^ 16) ^ 3 = (2 ^ 3 * 11 ^ 10) ^ 5 := by norm_num

theorem factorization_968 : (968 : ℕ).factorization 2 = 3 ∧ (968 : ℕ).factorization 11 = 2 := by
  have h : (968 : ℕ) = 2 ^ 3 * 11 ^ 2 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow,
    Nat.factorization_pow, Nat.prime_two.factorization, (show (11 : ℕ).Prime by norm_num).factorization]
  simp

/-- Theorem 4.4, second example: `5^4 + 7^3` cannot be lifted to any `z` with `gcd(12, z) > 1`. -/
theorem no_lift_nine_six_eight {z : ℕ} (hz : 0 < z) (hg : 1 < Nat.gcd 12 z) :
    ¬ ∃ F A B C, 0 < F ∧ F * 5 ^ 4 = A ^ 4 ∧ F * 7 ^ 3 = B ^ 3 ∧ F * (5 ^ 4 + 7 ^ 3) = C ^ z := by
  rw [absorption_criterion (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz]
  intro h
  have h2 := h 2
  have h11 := h 11
  rw [show (5 : ℕ) ^ 4 + 7 ^ 3 = 968 by norm_num, factorization_968.1] at h2
  rw [show (5 : ℕ) ^ 4 + 7 ^ 3 = 968 by norm_num, factorization_968.2] at h11
  rw [show Nat.lcm 4 3 = 12 by norm_num] at h2 h11
  have : Nat.gcd 12 z ∣ Nat.gcd 3 2 := Nat.dvd_gcd h2 h11
  rw [show Nat.gcd 3 2 = 1 by norm_num, Nat.dvd_one] at this
  omega

/-! ### Section 4.2: the scaffolding dichotomy -/

/-- Section 4.2, scaffolding dichotomy. For signature `(z, y, z)`, a gnomon block
`G_z(a, b) = b^z - a^z` (`a < b`) can be scaled into a solution `(λa)^z + B^y = (λb)^z` with
`λ ≥ 1` exactly when `gcd(z, y)` divides the exponent of every prime in the block. "Depth" is read
as that exponent; the page does not define it. Coprimality of `a` and `b` is not needed. -/
theorem scaffolding_iff {a b y z : ℕ} (hy : 0 < y) (hz : 0 < z) (hab : a < b) :
    (∃ l B, 0 < l ∧ (l * a) ^ z + B ^ y = (l * b) ^ z) ↔
      ∀ p, Nat.gcd z y ∣ (b ^ z - a ^ z).factorization p := by
  have hlt : a ^ z < b ^ z := Nat.pow_lt_pow_left hab hz.ne'
  rw [← exists_pow_mul_eq_pow_iff hz hy (by omega)]
  constructor
  · rintro ⟨l, B, hl, h⟩
    refine ⟨l, B, hl, ?_⟩
    rw [mul_pow, mul_pow] at h
    rw [Nat.mul_sub, ← h]; omega
  · rintro ⟨l, B, hl, h⟩
    refine ⟨l, B, hl, ?_⟩
    rw [mul_pow, mul_pow, ← h, Nat.mul_sub]
    have : l ^ z * a ^ z ≤ l ^ z * b ^ z := Nat.mul_le_mul_left _ hlt.le
    omega

/-! ### Section 4.2: Proposition 4.3 -/

/-- Beal's conjecture for one signature `(x, y, z)`. -/
def BealFor (x y z : ℕ) : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A ^ x + B ^ y = C ^ z → ∃ p, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C

theorem bealConjecture_iff : BealConjecture ↔ ∀ x y z, 3 ≤ x → 3 ≤ y → 3 ≤ z → BealFor x y z :=
  ⟨fun h x y z hx hy hz A B C hA hB hC e => h A B C x y z hA hB hC hx hy hz e,
    fun h A B C x y z hA hB hC hx hy hz e => h x y z hx hy hz A B C hA hB hC e⟩

/-- Proposition 4.3: Beal's conjecture for the signature `(z, y, z)` holds exactly when no
coprime gnomon block `G_z(a, b) = b^z - a^z` with `1 ≤ a < b` is a perfect `y`-th power. The
page's extra hypothesis `gcd(z, y) = 1` is not needed. -/
theorem bealFor_iff_no_block {y z : ℕ} (hy : 0 < y) (hz : 0 < z) :
    BealFor z y z ↔ ∀ a b B : ℕ, 1 ≤ a → a < b → Nat.Coprime a b → b ^ z - a ^ z ≠ B ^ y := by
  constructor
  · intro h a b B ha hab hcop hB
    have hlt : a ^ z < b ^ z := Nat.pow_lt_pow_left hab hz.ne'
    have hB0 : 0 < B := by
      rcases Nat.eq_zero_or_pos B with rfl | h0
      · rw [zero_pow hy.ne'] at hB; omega
      · exact h0
    obtain ⟨p, hp, hpa, -, hpb⟩ := h a B b ha hB0 (by omega) (by omega)
    exact hp.one_lt.ne' (Nat.dvd_one.1 (hcop ▸ Nat.dvd_gcd hpa hpb))
  · intro h A B C hA hB hC e
    by_contra hno
    push Not at hno
    have hcop : Nat.Coprime A C := Nat.coprime_of_dvd fun p hp hpA hpC => by
      have hpB : p ∣ B :=
        (prime_dvd_third hp hz.ne' hy.ne' hz.ne' e).2.1 hpA hpC
      exact hno p hp hpA hpB hpC
    have hlt : A ^ z < C ^ z := by
      have : 0 < B ^ y := pow_pos hB y
      omega
    have hAC : A < C := lt_of_pow_lt_pow_left₀ z (Nat.zero_le _) hlt
    exact h A C B hA hAC hcop (by omega)

/-- Proposition 4.3: Problem 4.1 is the case of a block of length 1, `G_z(n, n + 1)`, which is
always coprime. -/
theorem block_length_one (n : ℕ) : Nat.Coprime n (n + 1) := by simp

/-! ### Section 4.3: Theorem 4.5, consequences -/

/-- Theorem 4.5, one term: if `a^x = D α`, `b^y = D β`, `c^z = D γ` and every prime factor of `α`
divides neither `β` nor `γ`, then `gcd(x, lcm(y, z))` divides every exponent of `α`. -/
theorem descent_aux {α β γ D a b c x y z : ℕ} (hD : D ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (ea : a ^ x = D * α) (eb : b ^ y = D * β) (ec : c ^ z = D * γ)
    (hcop : ∀ p, p.Prime → p ∣ α → ¬ p ∣ β ∧ ¬ p ∣ γ) :
    ∀ p, Nat.gcd x (Nat.lcm y z) ∣ α.factorization p := by
  intro p
  by_cases hp : p.Prime ∧ p ∣ α
  swap
  · rcases not_and_or.1 hp with h | h
    · rw [Nat.factorization_eq_zero_of_not_prime _ h]; exact dvd_zero _
    · rw [Nat.factorization_eq_zero_of_not_dvd h]; exact dvd_zero _
  obtain ⟨hnb, hnc⟩ := hcop p hp.1 hp.2
  have fa := congrArg (fun n => n.factorization p) ea
  have fb := congrArg (fun n => n.factorization p) eb
  have fc := congrArg (fun n => n.factorization p) ec
  simp only [Nat.factorization_pow, Nat.factorization_mul hD hα, Nat.factorization_mul hD hβ,
    Nat.factorization_mul hD hγ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hnb,
    Nat.factorization_eq_zero_of_not_dvd hnc, add_zero] at fa fb fc
  have hDl : Nat.lcm y z ∣ D.factorization p :=
    Nat.lcm_dvd ⟨_, fb.symm⟩ ⟨_, fc.symm⟩
  have h1 : Nat.gcd x (Nat.lcm y z) ∣ D.factorization p := (Nat.gcd_dvd_right _ _).trans hDl
  have h2 : Nat.gcd x (Nat.lcm y z) ∣ x * a.factorization p := (Nat.gcd_dvd_left _ _).mul_right _
  rw [fa] at h2
  exact (Nat.dvd_add_right h1).1 h2

/-- Theorem 4.5 (descent): dividing a solution of `A^x + B^y = C^z` (all positive) by
`D = gcd(A^x, B^y, C^z)` gives `u^g₁ + v^g₂ = w^g₃` with `u, v, w` pairwise coprime, where
`g₁ = gcd(x, lcm(y, z))`, `g₂ = gcd(y, lcm(x, z))`, `g₃ = gcd(z, lcm(x, y))`. -/
theorem descent {A B C x y z : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (h : A ^ x + B ^ y = C ^ z) :
    ∃ u v w : ℕ,
      A ^ x / Nat.gcd (A ^ x) (Nat.gcd (B ^ y) (C ^ z)) = u ^ Nat.gcd x (Nat.lcm y z) ∧
      B ^ y / Nat.gcd (A ^ x) (Nat.gcd (B ^ y) (C ^ z)) = v ^ Nat.gcd y (Nat.lcm x z) ∧
      C ^ z / Nat.gcd (A ^ x) (Nat.gcd (B ^ y) (C ^ z)) = w ^ Nat.gcd z (Nat.lcm x y) ∧
      u ^ Nat.gcd x (Nat.lcm y z) + v ^ Nat.gcd y (Nat.lcm x z) = w ^ Nat.gcd z (Nat.lcm x y) ∧
      Nat.Coprime u v ∧ Nat.Coprime u w ∧ Nat.Coprime v w := by
  set D := Nat.gcd (A ^ x) (Nat.gcd (B ^ y) (C ^ z)) with hDdef
  have hD : D ≠ 0 := (Nat.gcd_pos_of_pos_left _ (pow_pos hA x)).ne'
  obtain ⟨α, ea⟩ : D ∣ A ^ x := Nat.gcd_dvd_left _ _
  obtain ⟨β, eb⟩ : D ∣ B ^ y := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  obtain ⟨γ, ec⟩ : D ∣ C ^ z := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hα : α ≠ 0 := by rintro rfl; rw [mul_zero] at ea; exact (pow_pos hA x).ne' ea
  have hβ : β ≠ 0 := by rintro rfl; rw [mul_zero] at eb; exact (pow_pos hB y).ne' eb
  have hγ : γ ≠ 0 := by rintro rfl; rw [mul_zero] at ec; exact (pow_pos hC z).ne' ec
  have hsum : α + β = γ := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hD)
    rw [mul_add, ← ea, ← eb, ← ec, h]
  have hg3 : Nat.gcd α (Nat.gcd β γ) = 1 := by
    have : D * Nat.gcd α (Nat.gcd β γ) = D * 1 := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← ea, ← eb, ← ec, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hD) this
  have no3 : ∀ p, p.Prime → p ∣ α → p ∣ β → p ∣ γ → False := fun p hp h1 h2 h3 =>
    hp.one_lt.ne' (Nat.dvd_one.1 (hg3 ▸ Nat.dvd_gcd h1 (Nat.dvd_gcd h2 h3)))
  have cab : ∀ p, p.Prime → p ∣ α → p ∣ β → False := fun p hp h1 h2 =>
    no3 p hp h1 h2 (hsum ▸ Nat.dvd_add h1 h2)
  have cag : ∀ p, p.Prime → p ∣ α → p ∣ γ → False := fun p hp h1 h3 =>
    no3 p hp h1 ((Nat.dvd_add_right h1).1 (hsum ▸ h3)) h3
  have cbg : ∀ p, p.Prime → p ∣ β → p ∣ γ → False := fun p hp h2 h3 =>
    no3 p hp ((Nat.dvd_add_left h2).1 (hsum ▸ h3)) h2 h3
  obtain ⟨u, hu⟩ := exists_pow_of_dvd_factorization hα
    (descent_aux hD hα hβ hγ ea eb ec fun p hp h1 => ⟨fun h2 => cab p hp h1 h2, fun h3 => cag p hp h1 h3⟩)
  obtain ⟨v, hv⟩ := exists_pow_of_dvd_factorization hβ
    (descent_aux (x := y) (y := x) (z := z) hD hβ hα hγ eb ea ec
      fun p hp h2 => ⟨fun h1 => cab p hp h1 h2, fun h3 => cbg p hp h2 h3⟩)
  obtain ⟨w, hw⟩ := exists_pow_of_dvd_factorization hγ
    (descent_aux (x := z) (y := x) (z := y) hD hγ hα hβ ec ea eb
      fun p hp h3 => ⟨fun h1 => cag p hp h1 h3, fun h2 => cbg p hp h2 h3⟩)
  have hDpos := Nat.pos_of_ne_zero hD
  have g1 : 0 < Nat.gcd x (Nat.lcm y z) := Nat.gcd_pos_of_pos_left _ hx
  have g2 : 0 < Nat.gcd y (Nat.lcm x z) := Nat.gcd_pos_of_pos_left _ hy
  have g3 : 0 < Nat.gcd z (Nat.lcm x y) := Nat.gcd_pos_of_pos_left _ hz
  have cp : ∀ {m n : ℕ} {e f : ℕ}, 0 < e → 0 < f →
      (∀ p, p.Prime → p ∣ m ^ e → p ∣ n ^ f → False) → Nat.Coprime m n := by
    intro m n e f he hf H
    exact Nat.coprime_of_dvd fun p hp h1 h2 =>
      H p hp (dvd_pow h1 he.ne') (dvd_pow h2 hf.ne')
  refine ⟨u, v, w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ea, Nat.mul_div_cancel_left _ hDpos, hu]
  · rw [eb, Nat.mul_div_cancel_left _ hDpos, hv]
  · rw [ec, Nat.mul_div_cancel_left _ hDpos, hw]
  · rw [← hu, ← hv, ← hw, hsum]
  · exact cp g1 g2 fun p hp h1 h2 => cab p hp (hu ▸ h1) (hv ▸ h2)
  · exact cp g1 g3 fun p hp h1 h3 => cag p hp (hu ▸ h1) (hw ▸ h3)
  · exact cp g2 g3 fun p hp h2 h3 => cbg p hp (hv ▸ h2) (hw ▸ h3)

example : Nat.gcd 3 (Nat.lcm 3 6) = 3 ∧ Nat.gcd 6 (Nat.lcm 3 3) = 3 ∧
    Nat.gcd 6 (Nat.lcm 4 4) = 2 ∧ Nat.gcd 4 (Nat.lcm 6 4) = 4 := by norm_num

/-- Theorem 4.5: the signature `(3, 3, 6)` has no solutions, since `C^6 = (C^2)^3` (Mathlib's proof
of the case 3 of Fermat). -/
theorem no_solution_three_three_six {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    A ^ 3 + B ^ 3 ≠ C ^ 6 := by
  intro h
  exact fermatLastTheoremThree A B (C ^ 2) hA.ne' hB.ne' (by positivity) (by rw [← pow_mul]; exact h)

/-- Theorem 4.5: the signature `(6, 4, 4)` has no solutions, since `A^6 = (A^3)^2` and
`x^4 - y^4 = z^2` has none (`fermat_right_triangle`). -/
theorem no_solution_six_four_four {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) :
    A ^ 6 + B ^ 4 ≠ C ^ 4 := by
  intro h
  exact fermat_right_triangle C B (A ^ 3) hB (by positivity) (by rw [← pow_mul, ← h]; ring)

/-- Theorem 4.5: `C^4 - A^4 = B^6`, that is `A^4 + B^6 = C^4`, is the signature `(6, 4, 4)` with
the terms swapped, and has no solutions. -/
theorem no_solution_four_six_four {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) :
    A ^ 4 + B ^ 6 ≠ C ^ 4 := by
  rw [add_comm]; exact no_solution_six_four_four hB hA

/-- Section 4.3, degrees of freedom: `a^4 + b^4 = p^2 c^4` has no solutions with `a, b ≠ 0`, since
the right side is the square `(p c^2)^2` (Mathlib: `not_fermat_42`). -/
theorem no_solution_four_four_square {a b p c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 4 + b ^ 4 ≠ p ^ 2 * c ^ 4 := by
  rw [show p ^ 2 * c ^ 4 = (p * c ^ 2) ^ 2 by ring]
  exact not_fermat_42 ha hb

/-! ### Section 4.3: prime Beal numbers -/

/-- Rule 1, for a prime value: if `a^x + b^y = p` is prime and an odd prime `q` divides both `x`
and `y`, then `a = b = 1` (the case `1 + 1 = 2`). So `gcd(x, y)` has no odd prime factor, that
is, it is a power of 2. Elementary: no Zsigmondy-type result is needed. The prime-power version
with the exception `1 + 8 = 3^2` is `rule_one_prime_pow`. -/
theorem rule_one_prime {a b x y p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hp : p.Prime) (h : a ^ x + b ^ y = p) (hq : q.Prime) (hq2 : q ≠ 2) (hqx : q ∣ x)
    (hqy : q ∣ y) : a = 1 ∧ b = 1 := by
  obtain ⟨i, rfl⟩ := hqx
  obtain ⟨j, rfl⟩ := hqy
  have hodd : Odd q := hq.eq_two_or_odd'.resolve_left hq2
  set u := a ^ i
  set v := b ^ j
  have hu : 0 < u := pow_pos ha i
  have hv : 0 < v := pow_pos hb j
  have e : u ^ q + v ^ q = p := by rw [← pow_mul, ← pow_mul, mul_comm i, mul_comm j]; exact h
  have hd : u + v ∣ p := e ▸ hodd.nat_add_dvd_pow_add_pow u v
  have hq1 : 2 ≤ q := hq.two_le
  have huq : u ≤ u ^ q := Nat.le_self_pow (by omega) u
  have hvq : v ≤ v ^ q := Nat.le_self_pow (by omega) v
  rcases (Nat.dvd_prime hp).1 hd with h1 | h1
  · omega
  · have hu1 : u = 1 := by
      by_contra hne
      have h2 : 2 ≤ u := by omega
      have : u * u ≤ u ^ q := by
        calc u * u = u ^ 2 := by ring
          _ ≤ u ^ q := Nat.pow_le_pow_right hu hq1
      nlinarith
    have hv1 : v = 1 := by
      by_contra hne
      have h2 : 2 ≤ v := by omega
      have : v * v ≤ v ^ q := by
        calc v * v = v ^ 2 := by ring
          _ ≤ v ^ q := Nat.pow_le_pow_right hv hq1
      nlinarith
    have hi : i ≠ 0 := by rintro rfl; omega
    have hj : j ≠ 0 := by rintro rfl; omega
    exact ⟨(pow_eq_one_iff.1 hu1).resolve_right hi, (pow_eq_one_iff.1 hv1).resolve_right hj⟩

/-- Rule 2, for a prime value: if `a^x + b^y = p` is an odd prime and `2^j` divides both `x` and
`y`, then `p ≡ 1 (mod 2^(j+1))`. The page states it for `gcd(x, y) = 2^j ≥ 2`. -/
theorem rule_two_prime {a b x y p j : ℕ} (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hp2 : p ≠ 2)
    (h : a ^ x + b ^ y = p) (hjx : 2 ^ j ∣ x) (hjy : 2 ^ j ∣ y) : p ≡ 1 [MOD 2 ^ (j + 1)] := by
  have := Fact.mk hp
  have : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  obtain ⟨i, rfl⟩ := hjx
  obtain ⟨k, rfl⟩ := hjy
  set u := a ^ i
  set v := b ^ k
  have e : u ^ 2 ^ j + v ^ 2 ^ j = p := by
    rw [← pow_mul, ← pow_mul, mul_comm i, mul_comm k]; exact h
  have hu : 0 < u ^ 2 ^ j := pow_pos (pow_pos ha i) _
  have hvlt : v < p := by
    have : v ≤ v ^ 2 ^ j := Nat.le_self_pow (by positivity) v
    omega
  have hv0 : 0 < v := pow_pos hb k
  have hvz : (v : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.le_of_dvd hv0 hd) (by omega)
  have ez : (u : ZMod p) ^ 2 ^ j + (v : ZMod p) ^ 2 ^ j = 0 := by
    have := congrArg (fun n : ℕ => (n : ZMod p)) e
    push_cast at this
    rw [this, ZMod.natCast_self]
  set w := (u : ZMod p) * (v : ZMod p)⁻¹
  have hw : w ^ 2 ^ j = -1 := by
    have hvp : (v : ZMod p) ^ 2 ^ j ≠ 0 := pow_ne_zero _ hvz
    rw [mul_pow, inv_pow, eq_neg_iff_add_eq_zero]
    field_simp
    linear_combination ez
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, zero_pow (by positivity)] at hw
    exact (neg_ne_zero.2 one_ne_zero) hw.symm
  have hord : orderOf w = 2 ^ (j + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hw]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hw]; norm_num
  have hdvd : 2 ^ (j + 1) ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hw0
  exact ((Nat.modEq_iff_dvd' hp.one_lt.le).2 hdvd).symm

/-- Theorem 1 (prime Beal numbers), the page's example of the failing converse:
`1250^3 + 1250^3 = 250^4`; dividing by `2^3 · 5^12` leaves the core `1 + 1 = 2`, but
`250 = 2 · 5^3` is not a power of one prime. -/
theorem converse_example : 1250 ^ 3 + 1250 ^ 3 = 250 ^ 4 ∧ 250 = 2 * 5 ^ 3 ∧
    1250 ^ 3 = 2 ^ 3 * 5 ^ 12 * 1 ∧ 250 ^ 4 = 2 ^ 3 * 5 ^ 12 * 2 := by norm_num

/-! ### Section 4.4: the lone-prime formulation -/

/-- Statement 4.6, read with "sharing no prime" as pairwise coprimality of `a`, `b`, `c` and `p`,
and with `p ≥ 1` any number (the page allows `p^m = 1` and reports that `p` is often composite).
Whichever term holds `p^m`, `p^m ≠ 1` and `m` is not a multiple of that term's exponent. -/
def LonePrimeStatement : Prop :=
  ∀ a b c p m x y z : ℕ, 3 ≤ x → 3 ≤ y → 3 ≤ z → 0 < a → 0 < b → 0 < c → 0 < p →
    Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c → Nat.Coprime p (a * b * c) →
    (p ^ m * a ^ x + b ^ y = c ^ z → p ^ m ≠ 1 ∧ ¬ x ∣ m) ∧
    (a ^ x + p ^ m * b ^ y = c ^ z → p ^ m ≠ 1 ∧ ¬ y ∣ m) ∧
    (a ^ x + b ^ y = p ^ m * c ^ z → p ^ m ≠ 1 ∧ ¬ z ∣ m)

/-- In each case of Statement 4.6, `p^m = 1` or `e ∣ m` makes `p^m · t^e` an `e`-th power. -/
theorem lone_absorb {p m e t : ℕ} (h : p ^ m = 1 ∨ e ∣ m) : ∃ T, 0 < t → 0 < p →
    0 < T ∧ p ^ m * t ^ e = T ^ e := by
  rcases h with h | ⟨k, rfl⟩
  · exact ⟨t, fun ht _ => ⟨ht, by rw [h, one_mul]⟩⟩
  · exact ⟨p ^ k * t, fun ht hp => ⟨by positivity, by rw [mul_pow, ← pow_mul, mul_comm k]⟩⟩

/-- Section 4.4: Statement 4.6 is equivalent to Beal's conjecture. -/
theorem lonePrime_iff_beal : LonePrimeStatement ↔ BealConjecture := by
  constructor
  · intro h A B C x y z hA hB hC hx hy hz e
    by_contra hno
    push Not at hno
    have cop : ∀ {m n : ℕ}, (∀ p, p.Prime → p ∣ m → p ∣ n → False) → Nat.Coprime m n :=
      fun H => Nat.coprime_of_dvd fun p hp h1 h2 => H p hp h1 h2
    have hAB : Nat.Coprime A B := cop fun p hp h1 h2 =>
      hno p hp h1 h2 ((prime_dvd_third hp (by omega) (by omega) (by omega) e).1 h1 h2)
    have hAC : Nat.Coprime A C := cop fun p hp h1 h2 =>
      hno p hp h1 ((prime_dvd_third hp (by omega) (by omega) (by omega) e).2.1 h1 h2) h2
    have hBC : Nat.Coprime B C := cop fun p hp h1 h2 =>
      hno p hp ((prime_dvd_third hp (by omega) (by omega) (by omega) e).2.2 h1 h2) h1 h2
    have := (h A B C 1 0 x y z hx hy hz hA hB hC one_pos hAB hAC hBC (Nat.coprime_one_left _)).1
      (by rw [pow_zero, one_mul]; exact e)
    exact this.1 (pow_zero 1)
  · intro h a b c p m x y z hx hy hz ha hb hc hp hab hac hbc _
    have common : ∀ {q : ℕ}, q.Prime → ∀ {s t : ℕ}, Nat.Coprime s t → q ∣ s → q ∣ t → False :=
      fun hq _ _ hst h1 h2 => hq.one_lt.ne' (Nat.dvd_one.1 (hst ▸ Nat.dvd_gcd h1 h2))
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · by_contra hc'
      have hor : p ^ m = 1 ∨ x ∣ m := by tauto
      obtain ⟨T, hT⟩ := lone_absorb (t := a) hor
      obtain ⟨hT0, hTe⟩ := hT ha hp
      obtain ⟨q, hq, -, hqb, hqc⟩ := h T b c x y z hT0 hb hc hx hy hz (hTe ▸ e)
      exact common hq hbc hqb hqc
    · by_contra hc'
      have hor : p ^ m = 1 ∨ y ∣ m := by tauto
      obtain ⟨T, hT⟩ := lone_absorb (t := b) hor
      obtain ⟨hT0, hTe⟩ := hT hb hp
      obtain ⟨q, hq, hqa, -, hqc⟩ := h a T c x y z ha hT0 hc hx hy hz (hTe ▸ e)
      exact common hq hac hqa hqc
    · by_contra hc'
      have hor : p ^ m = 1 ∨ z ∣ m := by tauto
      obtain ⟨T, hT⟩ := lone_absorb (t := c) hor
      obtain ⟨hT0, hTe⟩ := hT hc hp
      obtain ⟨q, hq, hqa, hqb, -⟩ := h a b T x y z ha hb hT0 hx hy hz (hTe ▸ e)
      exact common hq hab hqa hqb

/-- Example 4.7: `(2^28·3^10)^4 + (2^23·3^8)^5 = (2^16·3^6)^7`; removing the common factor
`2^112·3^40` leaves `1 + 2^3 = 3^2`, with leftovers in two terms. -/
theorem example_4_7 : (2 ^ 28 * 3 ^ 10) ^ 4 + (2 ^ 23 * 3 ^ 8) ^ 5 = (2 ^ 16 * 3 ^ 6) ^ 7 ∧
    (2 ^ 28 * 3 ^ 10) ^ 4 = 2 ^ 112 * 3 ^ 40 * 1 ∧ (2 ^ 23 * 3 ^ 8) ^ 5 = 2 ^ 112 * 3 ^ 40 * 2 ^ 3 ∧
    (2 ^ 16 * 3 ^ 6) ^ 7 = 2 ^ 112 * 3 ^ 40 * 3 ^ 2 ∧ 1 + 2 ^ 3 = 3 ^ 2 := by norm_num

/-! ### Section 4.2: Family A -/

/-- Mihăilescu's theorem (Catalan's conjecture): `x^a = y^b + 1` with `x, y, a, b ≥ 2` only for
`3^2 = 2^3 + 1`. Not proved here. -/
def CatalanStatement : Prop :=
  ∀ x a y b : ℕ, 2 ≤ x → 2 ≤ a → 2 ≤ y → 2 ≤ b → x ^ a = y ^ b + 1 → x = 3 ∧ a = 2 ∧ y = 2 ∧ b = 3

/-- Family A, given Mihăilescu's theorem: if `B^y = v^a (v^m - 1)` with `m, y ≥ 2` and `B ≥ 1`
(the two factors are automatically coprime), then `v = 3`, `m = 2`, `y = 3`, `a = 3j` and
`B = 2·3^j`, which is `3^(3j) + (2·3^j)^3 = 3^(3j+2)`. -/
theorem family_A (hC : CatalanStatement) {v a m y B : ℕ} (hm : 2 ≤ m) (hy : 2 ≤ y) (hB : 0 < B)
    (h : B ^ y = v ^ a * (v ^ m - 1)) :
    v = 3 ∧ m = 2 ∧ y = 3 ∧ ∃ j, a = 3 * j ∧ B = 2 * 3 ^ j := by
  have hBy : 0 < B ^ y := pow_pos hB y
  have hv : 2 ≤ v := by
    rcases Nat.lt_or_ge v 2 with hv | hv
    · interval_cases v <;> simp_all [zero_pow (by omega : m ≠ 0)]
    · exact hv
  have hvm : 4 ≤ v ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ v ^ 2 := Nat.pow_le_pow_left hv 2
      _ ≤ v ^ m := Nat.pow_le_pow_right (by omega) hm
  have hcop : Nat.Coprime (v ^ a) (v ^ m - 1) := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_of_dvd
    intro k hk h1 h2
    have h3 : k ∣ v ^ m := dvd_pow h1 (by omega)
    have : k ∣ 1 := by
      have := Nat.dvd_sub h3 h2
      rwa [show v ^ m - (v ^ m - 1) = 1 by omega] at this
    exact hk.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hcop) h.symm
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hcop.symm)
    (by rw [mul_comm]; exact h.symm)
  have ht2 : 2 ≤ t := by
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · interval_cases t
      · rw [zero_pow (by omega)] at ht; omega
      · rw [one_pow] at ht; omega
    · exact h2
  obtain ⟨rfl, rfl, -, rfl⟩ := hC v m t y hv hm ht2 hy (by omega)
  refine ⟨rfl, rfl, rfl, ?_⟩
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1
    (show s ∣ 3 ^ a from ⟨s ^ 2, by rw [hs]; ring⟩)
  have ha : a = 3 * i := by
    apply Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num : 2 ≤ 3))
    simp only
    rw [hs, ← pow_mul, mul_comm]
  refine ⟨i, ha, ?_⟩
  apply Nat.pow_left_injective (show 3 ≠ 0 by norm_num)
  simp only
  rw [h, hs, mul_pow, ← pow_mul]
  norm_num
  ring

example : ∀ j : ℕ, 3 ^ (3 * j) + (2 * 3 ^ j) ^ 3 = 3 ^ (3 * j + 2) := fun j => by ring

/-! ### Section 4.2: T3 -/

/-- T3, the one natural reading found that is true: in a solution of `A^n + B^n = C^n` in positive
integers, `A + B ≥ 2^n`. For `n ≥ 3` this is vacuous by Fermat's Last Theorem (taken as a
hypothesis here); the bound has content only for `n ≤ 2`. -/
theorem corner_bound {A B C n : ℕ} (hA : 0 < A) (hB : 0 < B) (h : A ^ n + B ^ n = C ^ n)
    (hn : n ≤ 2 ∨ FermatLastTheoremFor n) : 2 ^ n ≤ A + B := by
  rcases hn with hn | hF
  · interval_cases n
    · simp at h
    · simp; omega
    · by_contra hlt
      have hA2 : A ≤ 2 := by nlinarith
      have hB2 : B ≤ 2 := by nlinarith
      have hC3 : C ≤ 3 := by nlinarith
      interval_cases A <;> interval_cases B <;> interval_cases C <;> simp_all
  · rcases Nat.eq_zero_or_pos C with rfl | hC
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at h
      · rw [zero_pow hn.ne'] at h; have := pow_pos hA n; omega
    · exact absurd h (hF A B C hA.ne' hB.ne' hC.ne')

/-- Problem 4.1 for every `k ≥ 3`, from Beal's conjecture: `(n + 1)^k - n^k` is never an `r`-th
power with `r ≥ 3`, because `n` and `n + 1` have no common prime factor. -/
theorem consecutive_powers_of_beal (hB : BealConjecture) {n k r y : ℕ} (hn : 0 < n) (hy : 0 < y)
    (hk : 3 ≤ k) (hr : 3 ≤ r) : n ^ k + y ^ r ≠ (n + 1) ^ k := by
  intro h
  obtain ⟨p, hp, h1, -, h2⟩ := hB n y (n + 1) k r k hn hy (Nat.succ_pos n) hk hr hk h
  exact no_shared_prime hp h1 h2

end MathResearch
