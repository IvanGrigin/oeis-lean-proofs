import Mathlib

/-!
# OEIS A373308 (P. D. Hanna, 2024): expansion of ∏_{n≥0} (1 − x^(2^n))³

Conjectures of the entry proved here:
* `oeis_A373308_conj1`: a(3n) ≡ A001285(n) (mod 3), A001285 = Thue–Morse 1, 2, 2, 1, …;
* `oeis_A373308_conj2`: a(3n+1) ≡ a(3n+2) ≡ 0 (mod 3).
(The third conjecture, on the exact zeros, is not addressed.)

Definition: a(n) is the coefficient of xⁿ in the finite product ∏_{k ≤ n} (1 − x^(2^k))³; the
factors with 2^k > n do not change the coefficient of xⁿ, so this is the coefficient of the
infinite product.

Proof: in characteristic 3, (1 − y)³ = 1 − y³, so modulo 3 the product is
∏ (1 − x^(3·2^k)) = expand 3 (∏ (1 − x^(2^k))), and the coefficients of ∏_{k<K} (1 − x^(2^k)) are the
signed Thue–Morse numbers (−1)^(s₂(j)) for j < 2^K (`coeff_P`).
-/

open Polynomial

namespace A373308

/-- A373308, from the defining product (truncated, see the header). -/
noncomputable def a (n : ℕ) : ℤ :=
  (∏ k ∈ Finset.range (n + 1), ((1 : ℤ[X]) - X ^ (2 ^ k)) ^ 3).coeff n

/-- Binary digit sum. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- A001285: Thue–Morse sequence 1, 2, 2, 1, 2, 1, 1, 2, … (= 1 + A010060). -/
def A001285 (n : ℕ) : ℕ := 1 + s2 n % 2

lemma s2_double (i : ℕ) : s2 (2 * i) = s2 i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [s2]
  · unfold s2
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left i (by norm_num : 0 < 2)]

lemma s2_double_add_one (i : ℕ) : s2 (2 * i + 1) = s2 i + 1 := by
  unfold s2
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [h1, h2, List.sum_cons]; ring

/-- `P K = ∏_{k<K} (1 − X^(2^k))`. -/
noncomputable def P (K : ℕ) : ℤ[X] := ∏ k ∈ Finset.range K, ((1 : ℤ[X]) - X ^ (2 ^ k))

lemma P_succ (K : ℕ) : P (K + 1) = (1 - X) * expand ℤ 2 (P K) := by
  unfold P
  rw [Finset.prod_range_succ', map_prod, mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp only [map_sub, map_one, map_pow, expand_X, ← pow_mul, pow_succ]
    ring_nf

/-- Coefficients of `P K` are the signed Thue–Morse numbers. -/
lemma coeff_P (K j : ℕ) : (P K).coeff j = if j < 2 ^ K then (-1) ^ (s2 j) else 0 := by
  induction K generalizing j with
  | zero =>
    simp only [P, Finset.range_zero, Finset.prod_empty, pow_zero, coeff_one]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [s2]
    · simp [show j ≠ 0 by omega, show ¬ j < 1 by omega]
  | succ K ih =>
    rw [P_succ, sub_mul, one_mul, coeff_sub]
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · -- j = 2i
      have hE : (expand ℤ 2 (P K)).coeff (2 * i) = (P K).coeff i := by
        rw [coeff_expand (by norm_num), if_pos (dvd_mul_right 2 i),
          Nat.mul_div_cancel_left i (by norm_num)]
      have hX : (X * expand ℤ 2 (P K)).coeff (2 * i) = 0 := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp
        · rw [show 2 * i = (2 * i - 1) + 1 by omega, coeff_X_mul, coeff_expand (by norm_num),
            if_neg (by omega)]
      rw [hE, hX, sub_zero, ih, s2_double, pow_succ]
      by_cases h : i < 2 ^ K
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    · -- j = 2i+1
      have hE : (expand ℤ 2 (P K)).coeff (2 * i + 1) = 0 := by
        rw [coeff_expand (by norm_num), if_neg (by omega)]
      have hX : (X * expand ℤ 2 (P K)).coeff (2 * i + 1) = (P K).coeff i := by
        rw [coeff_X_mul, coeff_expand (by norm_num), if_pos (dvd_mul_right 2 i),
          Nat.mul_div_cancel_left i (by norm_num)]
      rw [hE, hX, zero_sub, ih, s2_double_add_one, pow_succ]
      by_cases h : i < 2 ^ K
      · rw [if_pos h, if_pos (by omega), pow_succ]; ring
      · rw [if_neg h, if_neg (by omega)]; ring

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Modulo 3 the defining product is `expand 3 (P (n+1))`. -/
lemma map_prod_mod3 (n : ℕ) :
    (∏ k ∈ Finset.range (n + 1), ((1 : ℤ[X]) - X ^ (2 ^ k)) ^ 3).map (Int.castRingHom (ZMod 3)) =
      expand (ZMod 3) 3 ((P (n + 1)).map (Int.castRingHom (ZMod 3))) := by
  unfold P
  rw [Polynomial.map_prod, Polynomial.map_prod, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Polynomial.map_pow]
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
  rw [sub_pow_char, one_pow, ← pow_mul]
  simp [expand_X, ← pow_mul, mul_comm]

lemma cast_a (n : ℕ) :
    (a n : ZMod 3) = if 3 ∣ n then (((P (n + 1)).coeff (n / 3) : ℤ) : ZMod 3) else 0 := by
  have h := congrArg (fun p : (ZMod 3)[X] => p.coeff n) (map_prod_mod3 n)
  simp only [coeff_map, eq_intCast] at h
  rw [a, h, coeff_expand (by norm_num), coeff_map, eq_intCast]

/-- **Conjecture 1**: `a(3n) ≡ A001285(n) (mod 3)`. -/
theorem oeis_A373308_conj1 (m : ℕ) : a (3 * m) ≡ (A001285 m : ℤ) [ZMOD 3] := by
  have h : (a (3 * m) : ZMod 3) = ((A001285 m : ℤ) : ZMod 3) := by
    rw [cast_a, if_pos (dvd_mul_right 3 m), Nat.mul_div_cancel_left m (by norm_num), coeff_P, if_pos]
    · unfold A001285
      rcases Nat.even_or_odd (s2 m) with h | h
      · rw [h.neg_one_pow, Nat.even_iff.mp h]; simp
      · rw [h.neg_one_pow, Nat.odd_iff.mp h]; push_cast; decide
    · calc m < 2 ^ m := Nat.lt_two_pow_self
        _ ≤ 2 ^ (3 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simpa using (ZMod.intCast_eq_intCast_iff _ _ 3).mp h

/-- **Conjecture 2**: `3 ∣ a(3n+1)` and `3 ∣ a(3n+2)`. -/
theorem oeis_A373308_conj2 (m : ℕ) : (3 : ℤ) ∣ a (3 * m + 1) ∧ (3 : ℤ) ∣ a (3 * m + 2) := by
  constructor
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a (3 * m + 1)) 3).mp
      (by rw [cast_a, if_neg (by omega)])
    exact_mod_cast this
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a (3 * m + 2)) 3).mp
      (by rw [cast_a, if_neg (by omega)])
    exact_mod_cast this

end A373308

#print axioms A373308.oeis_A373308_conj1
#print axioms A373308.oeis_A373308_conj2
