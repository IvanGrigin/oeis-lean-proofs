import Mathlib

/-!
# A375439 — parity

The g.f. `A(x) = Σ_{n≥1} a(n) xⁿ` satisfies `A(x) = x + x² + (2·A(x)³ + A(x³))/3`.
Conjecture (entry): `a(n)` is odd iff `n ∈ A038754`, i.e. `n = 3^k` or `n = 2·3^k`.

Coefficientwise the equation reads `3·a(n) = 3·[n=1] + 3·[n=2] + 2·[xⁿ](Q_n³) + [3∣n]·a(n/3)`, where
`Q_n = Σ_{i<n} a(i) xⁱ` (the coefficient `a(n)` itself does not enter `[xⁿ]A³` since `a(0) = 0`).
* Integrality: modulo 3, `Q_n³ = Q_n(x³)` (Frobenius), so `2·[xⁿ]Q_n³ + [3∣n]a(n/3) ≡ 3·[3∣n]a(n/3) ≡ 0`.
* Parity: modulo 2, `a(n) ≡ [n=1] + [n=2] + [3∣n]·a(n/3)`, which gives the claim by induction.

We define the integer sequence `b` by this recursion, prove `gf_eq` (the defining functional equation
over `ℚ`, so `b` is the entry's sequence), and prove the parity statement.
-/

open Finset

namespace A375439

/-- Indicator of the `x + x²` part. -/
def ind (n : ℕ) : ℤ := (if n = 1 then 1 else 0) + (if n = 2 then 1 else 0)

/-- The recursion (exact division by 3 is proved in `three_dvd`). -/
noncomputable def b : ℕ → ℤ
  | n => (3 * ind n
      + 2 * ((∑ i : Fin n, Polynomial.C (b i.val) * Polynomial.X ^ i.val) ^ 3).coeff n
      + (if h : 3 ∣ n ∧ 0 < n then b (n / 3) else 0)) / 3
decreasing_by
  all_goals first | exact i.isLt | omega

/-- The truncation `Q_n = Σ_{i<n} b(i) xⁱ`. -/
noncomputable def Q (n : ℕ) : Polynomial ℤ := ∑ i ∈ range n, Polynomial.C (b i) * Polynomial.X ^ i

/-- Numerator of the recursion. -/
noncomputable def num (n : ℕ) : ℤ :=
  3 * ind n + 2 * ((Q n) ^ 3).coeff n + (if 3 ∣ n ∧ 0 < n then b (n / 3) else 0)

lemma b_eq (n : ℕ) : b n = num n / 3 := by
  rw [b]
  simp only [num, Q, Finset.sum_range, dite_eq_ite]

lemma b_zero : b 0 = 0 := by
  rw [b_eq]; simp [num, Q, ind]

lemma Q_coeff (n m : ℕ) (hm : m < n) : (Q n).coeff m = b m := by
  simp [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hm]

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Frobenius modulo 3: `[xⁿ]Q³ ≡ [3∣n]·[x^{n/3}]Q`. -/
lemma coeff_cube_mod3 (n : ℕ) :
    ((((Q n) ^ 3).coeff n : ℤ) : ZMod 3) = if 3 ∣ n then (((Q n).coeff (n / 3) : ℤ) : ZMod 3) else 0 := by
  have h := congrArg (fun p : Polynomial (ZMod 3) => p.coeff n)
    (ZMod.expand_card ((Q n).map (Int.castRingHom (ZMod 3))))
  simp only [Polynomial.coeff_expand (by norm_num : 0 < 3), ← Polynomial.map_pow,
    Polynomial.coeff_map, eq_intCast] at h
  exact h.symm

lemma three_dvd (n : ℕ) : (3 : ℤ) ∣ num n := by
  have h30 : (3 : ZMod 3) = 0 := by decide
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [num, Q, ind]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (num n) 3).mp
  unfold num
  have hc := coeff_cube_mod3 n
  by_cases h3 : 3 ∣ n
  · rw [if_pos ⟨h3, hn⟩]
    rw [if_pos h3, Q_coeff n (n / 3) (Nat.div_lt_self hn (by norm_num))] at hc
    push_cast
    rw [hc]
    linear_combination ((ind n : ZMod 3) + (b (n / 3) : ZMod 3)) * h30
  · rw [if_neg (fun h => h3 h.1)]
    rw [if_neg h3] at hc
    push_cast
    rw [hc]
    linear_combination (ind n : ZMod 3) * h30

lemma b_mul (n : ℕ) : b n * 3 = num n := by
  rw [b_eq]; exact Int.ediv_mul_cancel (three_dvd n)

/-- Modulo 2: `b(n) ≡ [n=1] + [n=2] + [3∣n, n>0]·b(n/3)`. -/
lemma b_mod2 (n : ℕ) :
    (b n : ZMod 2) = (ind n : ZMod 2) + if 3 ∣ n ∧ 0 < n then (b (n / 3) : ZMod 2) else 0 := by
  have h := congrArg (fun z : ℤ => (z : ZMod 2)) (b_mul n)
  simp only [num] at h
  have h2 : (2 : ZMod 2) = 0 := by decide
  split_ifs at h ⊢ with hc
  · push_cast at h
    linear_combination h + (-(b n : ZMod 2) + (ind n : ZMod 2) + (((Q n) ^ 3).coeff n : ZMod 2)) * h2
  · push_cast at h
    linear_combination h + (-(b n : ZMod 2) + (ind n : ZMod 2) + (((Q n) ^ 3).coeff n : ZMod 2)) * h2

/-- Membership in A038754: `n = 3^k` or `n = 2·3^k`. -/
def inS (n : ℕ) : Prop := ∃ k, n = 3 ^ k ∨ n = 2 * 3 ^ k

lemma inS_mul3 (m : ℕ) (hm : 0 < m) : inS (3 * m) ↔ inS m := by
  constructor
  · rintro ⟨k, hk | hk⟩
    · rcases k with _ | k
      · rw [pow_zero] at hk; omega
      · exact ⟨k, Or.inl (by rw [pow_succ] at hk; omega)⟩
    · rcases k with _ | k
      · rw [pow_zero] at hk; omega
      · exact ⟨k, Or.inr (by rw [pow_succ] at hk; omega)⟩
  · rintro ⟨k, hk | hk⟩
    · exact ⟨k + 1, Or.inl (by rw [hk, pow_succ]; ring)⟩
    · exact ⟨k + 1, Or.inr (by rw [hk, pow_succ]; ring)⟩

lemma inS_not3 (n : ℕ) (h : ¬ (3 ∣ n ∧ 0 < n)) : inS n ↔ (n = 1 ∨ n = 2) := by
  constructor
  · rintro ⟨k, hk | hk⟩
    · rcases k with _ | k
      · left; simpa using hk
      · exfalso; apply h
        exact ⟨⟨3 ^ k, by rw [hk, pow_succ]; ring⟩, by rw [hk]; positivity⟩
    · rcases k with _ | k
      · right; simpa using hk
      · exfalso; apply h
        exact ⟨⟨2 * 3 ^ k, by rw [hk, pow_succ]; ring⟩, by rw [hk]; positivity⟩
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨0, Or.inr rfl⟩

lemma parity_aux (n : ℕ) : (b n : ZMod 2) ≠ 0 ↔ inS n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [b_mod2]
  by_cases h : 3 ∣ n ∧ 0 < n
  · rw [if_pos h]
    obtain ⟨⟨m, rfl⟩, hpos⟩ := h
    have hm : 0 < m := by omega
    have hind : ind (3 * m) = 0 := by unfold ind; split_ifs <;> omega
    rw [hind, Int.cast_zero, zero_add, Nat.mul_div_cancel_left m (by norm_num), ih m (by omega),
      inS_mul3 m hm]
  · rw [if_neg h, add_zero, inS_not3 n h]
    unfold ind
    by_cases h1 : n = 1
    · subst h1; simp
    · by_cases h2 : n = 2
      · subst h2; simp
      · simp [h1, h2]

/-- **A375439, parity conjecture**: `a(n)` is odd iff `n = 3^k` or `n = 2·3^k` (n ∈ A038754). -/
theorem oeis_A375439_parity (n : ℕ) : Odd (b n) ↔ ∃ k, n = 3 ^ k ∨ n = 2 * 3 ^ k := by
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (b n) 2
  push_cast at h
  rw [← Int.not_even_iff_odd, even_iff_two_dvd, ← h]
  exact parity_aux n

/-! ## The g.f. satisfies the entry's defining equation -/

/-- The g.f. `A(x) = Σ b(n) xⁿ` over `ℚ`. -/
noncomputable def A : PowerSeries ℚ := PowerSeries.mk fun n => (b n : ℚ)

lemma coeff_A3 (n : ℕ) : PowerSeries.coeff n (A ^ 3) = ((((Q n) ^ 3).coeff n : ℤ) : ℚ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [A, Q, b_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  set P : PowerSeries ℚ := (((Q n).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) with hPdef
  have hdvd : (PowerSeries.X : PowerSeries ℚ) ^ n ∣ A - P := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    simp [hPdef, A, Polynomial.coeff_map, Q_coeff n m hm]
  obtain ⟨R, hR⟩ := hdvd
  have hA : A = P + PowerSeries.X ^ n * R := by rw [← hR]; ring
  have hP0 : PowerSeries.constantCoeff P = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hPdef, Polynomial.coeff_coe,
      Polynomial.coeff_map, Q_coeff n 0 hn, b_zero]
    simp
  have hX0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℚ) ^ n) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  rw [hA, show (P + PowerSeries.X ^ n * R) ^ 3 = P ^ 3 + PowerSeries.X ^ n *
      (3 * P ^ 2 * R + 3 * P * R ^ 2 * PowerSeries.X ^ n + R ^ 3 * (PowerSeries.X ^ n) ^ 2) by ring,
    map_add, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [map_add, map_mul, map_pow, hP0, hX0]
  rw [hPdef, ← Polynomial.coe_pow, Polynomial.coeff_coe, ← Polynomial.map_pow, Polynomial.coeff_map]
  simp

/-- The entry's defining equation `A = x + x² + (2A³ + A(x³))/3`. -/
theorem gf_eq : A = PowerSeries.X + PowerSeries.X ^ 2 +
    (1 / 3 : ℚ) • (2 * A ^ 3 + PowerSeries.expand 3 (by norm_num) A) := by
  ext n
  have hb := congrArg (fun z : ℤ => (z : ℚ)) (b_mul n)
  simp only [num, ind] at hb
  push_cast at hb
  rw [two_mul]
  simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul]
  rw [coeff_A3, PowerSeries.coeff_expand]
  simp only [A, PowerSeries.coeff_mk, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [b_zero, Q]
  · by_cases h3 : 3 ∣ n
    · simp only [h3, hn, and_self, if_true] at hb ⊢
      linarith
    · simp only [h3, false_and, if_false] at hb ⊢
      linarith

end A375439

#print axioms A375439.oeis_A375439_parity
#print axioms A375439.gf_eq
