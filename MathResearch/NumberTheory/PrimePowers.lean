import Mathlib.NumberTheory.Multiplicity
import MathResearch.NumberTheory.Beal

/-!
# Prime powers and Beal's conjecture (research notes, section 4.3)

Rules 1 and 2 for a value that is a power of one prime, Theorem 1 (which assumes Beal's
conjecture as a visible hypothesis), and the condition under which a common factor `p^k` repairs
a remnant `p^m`. The versions for a prime value are in `MathResearch.Beal`.
-/

namespace MathResearch

/-! ### Rule 1 -/

/-- If `n ≥ 2`, `v ≥ 1` and `v^n ≤ v`, then `v = 1`. -/
theorem eq_one_of_pow_le_self {v n : ℕ} (hn : 2 ≤ n) (hv : 0 < v) (h : v ^ n ≤ v) : v = 1 := by
  by_contra hne
  have : v ^ 1 < v ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [pow_one] at this
  omega

/-- The size argument of Rule 1: if `1 ≤ u ≤ v`, `q ≥ 3` divides `u + v` and
`u^q + v^q = (u + v) q`, then `u = 1`, `v = 2` and `q = 3`. -/
theorem size_bound {u v q : ℕ} (hu : 0 < u) (huv : u ≤ v) (hq : 3 ≤ q) (hd : q ∣ u + v)
    (h : u ^ q + v ^ q = (u + v) * q) : u = 1 ∧ v = 2 ∧ q = 3 := by
  have hv : 2 ≤ v := by have := Nat.le_of_dvd (by omega) hd; omega
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 3 := ⟨q - 3, by omega⟩
  have hlt : v ^ (n + 2) < 2 * (n + 3) := by
    have h1 : 0 < u ^ (n + 3) := pow_pos hu _
    have h2 : v ^ (n + 3) = v ^ (n + 2) * v := pow_succ _ _
    have h3 : (u + v) * (n + 3) ≤ 2 * (n + 3) * v := by nlinarith
    exact lt_of_mul_lt_mul_right (a := v) (by omega) (Nat.zero_le _)
  have hn : n = 0 := by
    by_contra hn
    have h1 : 2 ^ (n + 2) ≤ v ^ (n + 2) := Nat.pow_le_pow_left hv _
    have h2 : ∀ m : ℕ, 2 * (m + 1 + 3) ≤ 2 ^ (m + 1 + 2) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        calc 2 * (m + 1 + 1 + 3) ≤ 2 ^ (m + 1 + 2) * 2 := by
              generalize 2 ^ (m + 1 + 2) = t at ih ⊢
              omega
          _ = 2 ^ (m + 1 + 1 + 2) := by ring
    have := h2 (n - 1)
    rw [show n - 1 + 1 = n by omega] at this
    omega
  subst hn
  have hv2 : v < 3 := by
    by_contra h3
    have : 3 ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at hlt this
    omega
  omega

/-- The step of Rule 1 that uses the lifting-the-exponent lemma: for coprime `u, v ≥ 1` and an odd
prime `q`, if `u^q + v^q` is a power of a prime `p`, then it equals `u + v`, or it equals
`(u + v) q` and `q` divides `u + v`. -/
theorem odd_prime_quotient {u v p q k : ℕ} (hu : 0 < u) (hv : 0 < v) (hcop : Nat.Coprime u v)
    (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (h : u ^ q + v ^ q = p ^ k) :
    u ^ q + v ^ q = u + v ∨ (u ^ q + v ^ q = (u + v) * q ∧ q ∣ u + v) := by
  have hodd : Odd q := hq.eq_two_or_odd'.resolve_left hq2
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (h ▸ hodd.nat_add_dvd_pow_add_pow u v)
  have hi0 : i ≠ 0 := by rintro rfl; rw [pow_zero] at hi; omega
  have hps : p ∣ u + v := hi ▸ dvd_pow_self p hi0
  have hpu : ¬ p ∣ u := fun h1 =>
    hp.one_lt.ne' (Nat.dvd_one.1 (hcop ▸ Nat.dvd_gcd h1 ((Nat.dvd_add_right h1).1 hps)))
  have hself : ∀ n : ℕ, emultiplicity p (p ^ n) = n := fun n =>
    emultiplicity_pow_self_of_prime hp.prime n
  by_cases hpq : p ∣ q
  · obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 hpq
    right
    have e := Nat.emultiplicity_pow_add_pow hp hodd hps hpu hodd
    have e1 := hself 1
    rw [pow_one] at e1
    rw [h, hi, hself, hself, e1] at e
    have hk : k = i + 1 := by exact_mod_cast e
    exact ⟨by rw [h, hi, hk, pow_succ], hps⟩
  · left
    have e := emultiplicity_pow_sub_pow_of_prime (R := ℤ) (p := (p : ℤ)) (x := (u : ℤ))
      (y := -(v : ℤ)) (n := q) (Nat.prime_iff_prime_int.1 hp)
      (by rw [sub_neg_eq_add]; exact_mod_cast hps) (by exact_mod_cast hpu) (by exact_mod_cast hpq)
    rw [hodd.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at e
    have e2 : emultiplicity (p : ℤ) ((u ^ q + v ^ q : ℕ) : ℤ) =
        emultiplicity (p : ℤ) ((u + v : ℕ) : ℤ) := by push_cast; exact e
    rw [Int.natCast_emultiplicity, Int.natCast_emultiplicity, h, hi, hself, hself] at e2
    have hk : k = i := by exact_mod_cast e2
    rw [h, hi, hk]

/-- Rule 1, for a prime power: let `a, b ≥ 1` be coprime and `x, y ≥ 1`, and let `a^x + b^y = p^k`
with `p` prime. If an odd prime `q` divides both `x` and `y`, then `a = b = 1` (the sum
`1 + 1 = 2`), or the two terms are 1 and 8 in some order (the sum `1 + 8 = 3^2`). The condition
`k ≥ 1` is not assumed because it is automatic: the sum is at least 2. -/
theorem rule_one_prime_pow {a b x y p q k : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hx : 0 < x) (hy : 0 < y) (hp : p.Prime) (h : a ^ x + b ^ y = p ^ k) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqx : q ∣ x) (hqy : q ∣ y) :
    (a = 1 ∧ b = 1) ∨ (a ^ x = 1 ∧ b ^ y = 8) ∨ (a ^ x = 8 ∧ b ^ y = 1) := by
  obtain ⟨i, rfl⟩ := hqx
  obtain ⟨j, rfl⟩ := hqy
  have hi : i ≠ 0 := by rintro rfl; simp at hx
  have hj : j ≠ 0 := by rintro rfl; simp at hy
  have hu : 0 < a ^ i := pow_pos ha i
  have hv : 0 < b ^ j := pow_pos hb j
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rw [mul_comm q i, mul_comm q j, pow_mul, pow_mul] at h ⊢
  rcases odd_prime_quotient hu hv (hab.pow i j) hp hq hq2 h with h1 | ⟨h1, hd⟩
  · left
    have hu' := Nat.le_self_pow (show q ≠ 0 by omega) (a ^ i)
    have hv' := Nat.le_self_pow (show q ≠ 0 by omega) (b ^ j)
    have hu1 := eq_one_of_pow_le_self (n := q) (by omega) hu (by omega)
    have hv1 := eq_one_of_pow_le_self (n := q) (by omega) hv (by omega)
    exact ⟨(pow_eq_one_iff.1 hu1).resolve_right hi, (pow_eq_one_iff.1 hv1).resolve_right hj⟩
  · right
    rcases Nat.le_total (a ^ i) (b ^ j) with hle | hle
    · obtain ⟨e1, e2, rfl⟩ := size_bound hu hle hq3 hd h1
      left; rw [e1, e2]; norm_num
    · obtain ⟨e1, e2, rfl⟩ := size_bound hv hle hq3 (by rwa [add_comm]) (by rw [add_comm, h1]; ring)
      right; rw [e1, e2]; norm_num

/-- Rule 1 in the words of the page: a coprime sum `a^x + b^y` that is a power of one prime has
`gcd(x, y)` equal to a power of 2 (with `2^0 = 1` allowed), apart from the sums `1 + 1` and
`1 + 8`. The exceptions are stated through the values of the two terms. -/
theorem rule_one_gcd {a b x y p k : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hx : 0 < x) (hy : 0 < y) (hp : p.Prime) (h : a ^ x + b ^ y = p ^ k)
    (h11 : ¬ (a ^ x = 1 ∧ b ^ y = 1)) (h18 : ¬ (a ^ x = 1 ∧ b ^ y = 8))
    (h81 : ¬ (a ^ x = 8 ∧ b ^ y = 1)) : ∃ j, Nat.gcd x y = 2 ^ j := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.gcd_pos_of_pos_left _ hx).ne' ?_⟩
  intro q hq hd
  by_contra hq2
  rcases rule_one_prime_pow ha hb hab hx hy hp h hq hq2 (hd.trans (Nat.gcd_dvd_left x y))
    (hd.trans (Nat.gcd_dvd_right x y)) with ⟨rfl, rfl⟩ | h1 | h1
  · exact h11 ⟨one_pow x, one_pow y⟩
  · exact h18 h1
  · exact h81 h1

/-- Rule 1 with the exceptions stated through the sum: if the sum is neither 2 nor 9, then
`gcd(x, y)` is a power of 2. -/
theorem rule_one_gcd_of_sum {a b x y p k : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hx : 0 < x) (hy : 0 < y) (hp : p.Prime) (h : a ^ x + b ^ y = p ^ k)
    (h2 : a ^ x + b ^ y ≠ 2) (h9 : a ^ x + b ^ y ≠ 9) : ∃ j, Nat.gcd x y = 2 ^ j :=
  rule_one_gcd ha hb hab hx hy hp h (by omega) (by omega) (by omega)

/-- Both exceptions of Rule 1 occur, with `gcd(x, y) = 3`. -/
example : 1 ^ 3 + 1 ^ 3 = 2 ^ 1 ∧ 1 ^ 3 + 2 ^ 3 = 3 ^ 2 ∧ Nat.gcd 3 3 = 3 := by norm_num

/-! ### Rule 2 -/

/-- Rule 2, for a power of an odd prime: if `a, b ≥ 1` are coprime, `a^x + b^y = p^k` and `2^j`
divides both `x` and `y`, then `p ≡ 1 (mod 2^(j+1))`. The condition `k ≥ 1` is automatic, since
the sum is at least 2. -/
theorem rule_two_prime_pow {a b x y p j k : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hp : p.Prime) (hp2 : p ≠ 2) (h : a ^ x + b ^ y = p ^ k) (hjx : 2 ^ j ∣ x) (hjy : 2 ^ j ∣ y) :
    p ≡ 1 [MOD 2 ^ (j + 1)] := by
  have := Fact.mk hp
  have : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  have hk : k ≠ 0 := by
    rintro rfl
    have := pow_pos ha x
    have := pow_pos hb y
    rw [pow_zero] at h; omega
  obtain ⟨i, rfl⟩ := hjx
  obtain ⟨m, rfl⟩ := hjy
  have hcop : Nat.Coprime (a ^ i) (b ^ m) := hab.pow i m
  rw [mul_comm _ i, mul_comm _ m, pow_mul, pow_mul] at h
  generalize a ^ i = u at h hcop
  generalize b ^ m = v at h hcop
  have hpv : ¬ p ∣ v := by
    intro h1
    have h2 : p ∣ v ^ 2 ^ j := dvd_pow h1 (by positivity)
    have h3 : p ∣ u := hp.dvd_of_dvd_pow ((Nat.dvd_add_left h2).1 (h ▸ dvd_pow_self p hk))
    exact hp.one_lt.ne' (Nat.dvd_one.1 (hcop ▸ Nat.dvd_gcd h3 h1))
  have hvz : (v : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have ez : (u : ZMod p) ^ 2 ^ j + (v : ZMod p) ^ 2 ^ j = 0 := by
    have := congrArg (fun n : ℕ => (n : ZMod p)) h
    push_cast at this
    rw [this, ZMod.natCast_self, zero_pow hk]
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

/-- Rule 2, the prime 2: if `a, b ≥ 1` are coprime, `gcd(x, y)` is even and `a^x + b^y` is a power
of 2, then both terms are 1, so the sum is `1 + 1 = 2`. Two odd squares never add up to a multiple
of 4. -/
theorem rule_two_two_pow {a b x y k : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hg : 2 ∣ Nat.gcd x y) (h : a ^ x + b ^ y = 2 ^ k) : a ^ x = 1 ∧ b ^ y = 1 := by
  obtain ⟨i, rfl⟩ := hg.trans (Nat.gcd_dvd_left x y)
  obtain ⟨m, rfl⟩ := hg.trans (Nat.gcd_dvd_right _ y)
  have hu := pow_pos ha (2 * i)
  have hv := pow_pos hb (2 * m)
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> omega
  · exfalso
    have h4 : 4 ∣ a ^ (2 * i) + b ^ (2 * m) := by
      rw [h]; exact pow_dvd_pow 2 hk
    have hcop : Nat.Coprime (a ^ i) (b ^ m) := hab.pow i m
    rw [mul_comm 2 i, mul_comm 2 m, pow_mul, pow_mul] at h4
    generalize a ^ i = u at h4 hcop
    generalize b ^ m = v at h4 hcop
    have hsq : ∀ n : ℕ, (2 ∣ n ∧ n ^ 2 % 4 = 0) ∨ n ^ 2 % 4 = 1 := by
      intro n
      rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩
      · left; exact ⟨dvd_mul_right 2 c, by rw [mul_pow]; omega⟩
      · right; rw [show (2 * c + 1) ^ 2 = 4 * (c ^ 2 + c) + 1 by ring]; omega
    rcases hsq u with ⟨h1, h2⟩ | h2 <;> rcases hsq v with ⟨h3, h5⟩ | h5
    · have := Nat.dvd_gcd h1 h3
      rw [hcop] at this
      omega
    all_goals omega

/-- Rule 2 in the words of the page: if a coprime sum `a^x + b^y` is a power of one prime `p` and
`gcd(x, y) = 2^j ≥ 2`, then `p ≡ 1 (mod 2^(j+1))`, apart from `1 + 1 = 2`. -/
theorem rule_two_gcd {a b x y p j k : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hp : p.Prime) (h : a ^ x + b ^ y = p ^ k) (hg : Nat.gcd x y = 2 ^ j) (hj : 1 ≤ j)
    (h11 : ¬ (a ^ x = 1 ∧ b ^ y = 1)) : p ≡ 1 [MOD 2 ^ (j + 1)] := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact h11 (rule_two_two_pow ha hb hab (hg ▸ dvd_pow_self 2 (by omega)) h)
  exact rule_two_prime_pow ha hb hab hp hp2 h (hg ▸ Nat.gcd_dvd_left x y)
    (hg ▸ Nat.gcd_dvd_right x y)

/-! ### Theorem 1 -/

/-- If `p^m U + p^n V` is a power of the prime `p`, with `U, V ≥ 1` and `p` not dividing `U`, then
`n ≤ m`: otherwise the sum would have the smaller exponent `m` and a second factor above 1 that
`p` does not divide. -/
theorem exponent_le_of_sum {p m n N U V : ℕ} (hp : p.Prime) (hU : 0 < U) (hV : 0 < V)
    (hpU : ¬ p ∣ U) (h : p ^ m * U + p ^ n * V = p ^ N) : n ≤ m := by
  by_contra hlt
  obtain ⟨d, rfl⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
  have hpm : 0 < p ^ m := pow_pos hp.pos m
  have e : p ^ m * (U + p ^ (d + 1) * V) = p ^ N := by rw [← h, pow_add]; ring
  have hmN : m ≤ N := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (e ▸ dvd_mul_right _ _)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmN
  rw [pow_add p m r] at e
  have e2 := Nat.eq_of_mul_eq_mul_left hpm e
  have hpos : 0 < p ^ (d + 1) * V := Nat.mul_pos (pow_pos hp.pos _) hV
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [pow_zero] at e2; omega
  · have h1 : p ∣ p ^ (d + 1) * V := (dvd_pow_self p (Nat.succ_ne_zero d)).mul_right V
    exact hpU ((Nat.dvd_add_left h1).1 (e2 ▸ dvd_pow_self p hr.ne'))

/-- Theorem 1 (prime Beal numbers), conditional on Beal's conjecture, which is the hypothesis `hB`
and is not proved here: if `A^x + B^y = C^z` with `A, B ≥ 1`, `x, y ≥ 3` and `C = p^c` a power of
one prime, then the core is `p` or `p^2`. The core is read as the value left on the right side
after dividing the equation by the greatest common divisor of its three terms. The condition
`c ≥ 1` is automatic, since the sum is at least 2, and the page's condition `z ≥ 3` is not
needed. -/
theorem theorem_one_prime_beal (hB : BealConjecture) {A B C x y z p c : ℕ} (hA : 0 < A)
    (hB0 : 0 < B) (hx : 3 ≤ x) (hy : 3 ≤ y) (hp : p.Prime) (hC : C = p ^ c)
    (h : A ^ x + B ^ y = C ^ z) :
    C ^ z / Nat.gcd (Nat.gcd (A ^ x) (B ^ y)) (C ^ z) = p ∨
      C ^ z / Nat.gcd (Nat.gcd (A ^ x) (B ^ y)) (C ^ z) = p ^ 2 := by
  obtain ⟨s, u, hpu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hA.ne' p hp.ne_one
  obtain ⟨t, v, hpv, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hB0.ne' p hp.ne_one
  have hu : 0 < u := Nat.pos_of_mul_pos_left hA
  have hv : 0 < v := Nat.pos_of_mul_pos_left hB0
  have hU : 0 < u ^ x := pow_pos hu x
  have hV : 0 < v ^ y := pow_pos hv y
  have hpU : ¬ p ∣ u ^ x := fun h1 => hpu (hp.dvd_of_dvd_pow h1)
  have hpV : ¬ p ∣ v ^ y := fun h1 => hpv (hp.dvd_of_dvd_pow h1)
  rw [hC, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h ⊢
  have hst : s * x = t * y := le_antisymm
    (exponent_le_of_sum hp hV hU hpV (by rw [add_comm]; exact h))
    (exponent_le_of_sum hp hU hV hpU h)
  rw [← hst] at h ⊢
  generalize s * x = e at h ⊢
  generalize c * z = N at h ⊢
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  rw [← mul_add] at h
  have heN : e ≤ N := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (h ▸ dvd_mul_right _ _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le heN
  rw [pow_add] at h ⊢
  have hcore : u ^ x + v ^ y = p ^ k := Nat.eq_of_mul_eq_mul_left hpe h
  have hk : k ≠ 0 := by rintro rfl; rw [pow_zero] at hcore; omega
  have hcop : Nat.Coprime (u ^ x) (v ^ y) := Nat.coprime_of_dvd fun r hr h1 h2 => by
    have h3 : r ∣ p ^ k := hcore ▸ Nat.dvd_add h1 h2
    exact hpU ((Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow h3) ▸ h1)
  rw [Nat.gcd_mul_left, hcop, Nat.gcd_mul_left, Nat.gcd_one_left, mul_one,
    Nat.mul_div_cancel_left _ hpe]
  have hk3 : k < 3 := by
    by_contra h3
    obtain ⟨r, hr, h1, -, h2⟩ := hB u v p x y k hu hv hp.pos hx hy (by omega) hcore
    exact hpu ((Nat.prime_dvd_prime_iff_eq hr hp).1 h2 ▸ h1)
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · left; exact pow_one p
  · right; rfl

/-! ### Repairing a remnant -/

/-- For `a ≥ 1` not divisible by the prime `p`, the number `p^k a^x` is a perfect `x`-th power
exactly when `x` divides `k`. With `z` and `c` in place of `x` and `a`, this is also the page's
remark that a remnant `p^m` with `m` not a multiple of `z` leaves the box of `C` lopsided:
`p^m c^z` is then not a `z`-th power. -/
theorem prime_pow_mul_eq_pow_iff {p k a x : ℕ} (hp : p.Prime) (ha : 0 < a) (hpa : ¬ p ∣ a) :
    (∃ A, p ^ k * a ^ x = A ^ x) ↔ x ∣ k := by
  constructor
  · rintro ⟨A, h⟩
    have e := congrArg (fun n => n.factorization p) h
    simp only [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ ha.ne'),
      Nat.factorization_pow, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hpa, hp.factorization_self, mul_one,
      mul_zero, add_zero] at e
    exact ⟨_, e⟩
  · rintro ⟨n, rfl⟩
    exact ⟨p ^ n * a, by rw [mul_pow, ← pow_mul, mul_comm n]⟩

/-- Section 4.3, repairing a remnant: take the equation `a^x + b^y = p^m c^z` with `a, b, c ≥ 1`
not divisible by the prime `p`, and multiply it by `p^k`. The three terms become a perfect `x`-th,
`y`-th and `z`-th power exactly when `k` is a multiple of `x` and of `y` and `k ≡ -m (mod z)`, that
is, `z` divides `k + m`. The page states the "only if" half; both halves hold. The equation itself
is not a hypothesis, because the proof does not use it,
and the exponents need not be positive. -/
theorem repair_condition {a b c x y z p k m : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b) (hpc : ¬ p ∣ c) :
    ((∃ A, p ^ k * a ^ x = A ^ x) ∧ (∃ B, p ^ k * b ^ y = B ^ y) ∧
      ∃ C, p ^ k * (p ^ m * c ^ z) = C ^ z) ↔ x ∣ k ∧ y ∣ k ∧ z ∣ k + m := by
  rw [prime_pow_mul_eq_pow_iff hp ha hpa, prime_pow_mul_eq_pow_iff hp hb hpb,
    ← prime_pow_mul_eq_pow_iff (k := k + m) hp hc hpc]
  simp only [pow_add, mul_assoc]

end MathResearch
