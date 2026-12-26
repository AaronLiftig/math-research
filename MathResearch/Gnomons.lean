import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# Layers, gnomons and power identities (research notes, section 4.2)
-/

open Finset

namespace MathResearch

/-- Definition 4.2: the layer `L_k(i) = (i + 1)^k - i^k`. -/
def layer (k i : ℕ) : ℤ := ((i : ℤ) + 1) ^ k - (i : ℤ) ^ k

example : layer 2 3 = 7 := by norm_num [layer]
example : layer 3 1 = 7 := by norm_num [layer]

/-- Definition 4.2: a gnomon block, `L_k(a) + ... + L_k(b - 1) = b^k - a^k`. -/
theorem gnomon_block (k : ℕ) {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ Ico a b, layer k i = (b : ℤ) ^ k - (a : ℤ) ^ k := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih, layer]
    push_cast
    ring

/-- Definition 4.2: the first `n` layers add up to `n^k`, for `k ≥ 1`. -/
theorem layer_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : ∑ i ∈ range n, layer k i = (n : ℤ) ^ k := by
  rw [range_eq_Ico, gnomon_block k (Nat.zero_le n)]
  simp [show k ≠ 0 by omega]

/-- Definition 4.2: the `d` layers starting at `d * r` form one scaled layer. -/
theorem scaled_layer (k d r : ℕ) :
    ∑ i ∈ range d, layer k (d * r + i) = (d : ℤ) ^ k * layer k r := by
  have h := gnomon_block k (Nat.le_add_right (d * r) d)
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
  rw [h, layer, mul_sub, ← mul_pow, ← mul_pow]
  push_cast
  ring

/-- T1: a prime that divides two of `A`, `B`, `C` in `A^x + B^y = C^z` divides the third. -/
theorem prime_dvd_third {A B C x y z p : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : A ^ x + B ^ y = C ^ z) :
    (p ∣ A → p ∣ B → p ∣ C) ∧ (p ∣ A → p ∣ C → p ∣ B) ∧ (p ∣ B → p ∣ C → p ∣ A) := by
  refine ⟨fun ha hb => ?_, fun ha hc => ?_, fun hb hc => ?_⟩
  · exact hp.dvd_of_dvd_pow (h ▸ Nat.dvd_add (dvd_pow ha hx) (dvd_pow hb hy))
  · exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow ha hx)).1 (h ▸ dvd_pow hc hz))
  · exact hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hb hy)).1 (h ▸ dvd_pow hc hz))

/-- T2 (pivot): if `p` divides `A` and `A + t`, then `p` divides `t`. -/
theorem pivot {p A t : ℕ} (h1 : p ∣ A) (h2 : p ∣ A + t) : p ∣ t := (Nat.dvd_add_right h1).1 h2

/-- T2: a single-layer gap admits no shared prime. -/
theorem no_shared_prime {p A : ℕ} (hp : p.Prime) (h1 : p ∣ A) : ¬ p ∣ A + 1 :=
  fun h2 => hp.one_lt.ne' (Nat.dvd_one.1 (pivot h1 h2))

/-- The flip construction: for odd `n`, `a + b` divides `a^n + b^n`. -/
theorem flip (a b : ℕ) {n : ℕ} (hn : Odd n) : a + b ∣ a ^ n + b ^ n := hn.nat_add_dvd_pow_add_pow a b

/-- Family B: `d^(n+1) + (d i)^n = (d (i + 1))^n` with `d = (i + 1)^n - i^n`. -/
theorem family_B (i n : ℕ) :
    ((i + 1) ^ n - i ^ n) ^ (n + 1) + (((i + 1) ^ n - i ^ n) * i) ^ n =
      (((i + 1) ^ n - i ^ n) * (i + 1)) ^ n := by
  have h : i ^ n ≤ (i + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ i) n
  generalize hd : (i + 1) ^ n - i ^ n = d
  have h' : d + i ^ n = (i + 1) ^ n := by omega
  rw [pow_succ, mul_pow, mul_pow, ← mul_add, h']

example : 7 ^ 4 + 7 ^ 3 = 14 ^ 3 := by norm_num
example : 19 ^ 4 + 38 ^ 3 = 57 ^ 3 := by norm_num

/-- The falsification suite: six true identities that any layer argument must survive. Each has
an exponent equal to 2, so none contradicts Beal's conjecture. -/
theorem falsification_suite :
    1 + 2 ^ 3 = 3 ^ 2 ∧ 2 ^ 5 + 7 ^ 2 = 3 ^ 4 ∧ 7 ^ 3 + 13 ^ 2 = 8 ^ 3 ∧
    17 ^ 3 + 2 ^ 7 = 71 ^ 2 ∧ 3 ^ 5 + 11 ^ 4 = 122 ^ 2 ∧ 104 ^ 3 + 181 ^ 2 = 105 ^ 3 := by
  norm_num

/-- Beal's conjecture. Open: stated, not proved. -/
def BealConjecture : Prop :=
  ∀ A B C x y z : ℕ, 0 < A → 0 < B → 0 < C → 3 ≤ x → 3 ≤ y → 3 ≤ z →
    A ^ x + B ^ y = C ^ z → ∃ p, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C

end MathResearch
