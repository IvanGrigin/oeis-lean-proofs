/-
OEIS A025191 (Fav 5.2, OEIS-B4 PROOFS.md, Theorem 4, both formulas):
  a(n) = A027914(n) − A027914(n−1) for n ≥ 1, stated without subtraction as
  a(n) + S(n−1) = S(n).

Definitions as in the entries:
  A025177: T(n,k) with rows [1] and [1,0,1] and T(n,k) = T(n−1,k−2) + T(n−1,k−1) + T(n−1,k)
           for n ≥ 2 (entries with negative k are 0; `T` below spells out k = 0, 1, k+2);
  A025191: a(n) = Σ_{k=0}^{n} T(n,k);
  tri(n,k): coefficient of x^k in (1 + x + x²)^n (A027907);
  A027914: S(n) = Σ_{k=0}^{n} tri(n,k).
Second formula (`oeis_A025191_second`): a(n) = (A081673(n) − A081673(n−1))/2 for n ≥ 1, where
  A081673(n) = n!·[x^n](e^(3x) − e^x·(1 − I_0(2x))), I_0(2x) = Σ_m x^(2m)/(m!)² (`egf`, `A081673`).

Main results: `oeis_A025191 : ∀ n ≥ 1, a n + S (n - 1) = S n` and `oeis_A025191_second`.
-/
import Mathlib

open Finset Polynomial

namespace A025191


def T : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 ∨ k = 2 then 1 else 0
  | n + 2, 0 => T (n + 1) 0
  | n + 2, 1 => T (n + 1) 0 + T (n + 1) 1
  | n + 2, k + 2 => T (n + 1) k + T (n + 1) (k + 1) + T (n + 1) (k + 2)

def a (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), T n k

noncomputable def tri (n k : ℕ) : ℕ := ((1 + X + X ^ 2 : ℕ[X]) ^ n).coeff k

noncomputable def S (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), tri n k

theorem tri_step (n k : ℕ) : tri (n + 1) k =
    tri n k + (if 1 ≤ k then tri n (k - 1) else 0) + (if 2 ≤ k then tri n (k - 2) else 0) := by
  unfold tri
  have : (1 + X + X ^ 2 : ℕ[X]) ^ (n + 1)
      = (1 + X + X ^ 2) ^ n + (1 + X + X ^ 2) ^ n * X ^ 1 + (1 + X + X ^ 2) ^ n * X ^ 2 := by ring
  rw [this, coeff_add, coeff_add, coeff_mul_X_pow', coeff_mul_X_pow']

theorem tri_zero (n : ℕ) : tri n 0 = 1 := by
  induction n with
  | zero => simp [tri]
  | succ n ih => rw [tri_step]; simp [ih]

theorem tri_one (n : ℕ) : tri (n + 1) 1 = tri n 0 + tri n 1 := by
  rw [tri_step]; simp; ring

theorem tri_add_two (n k : ℕ) : tri (n + 1) (k + 2) = tri n k + tri n (k + 1) + tri n (k + 2) := by
  rw [tri_step]; simp; ring

theorem tri_base (k : ℕ) : tri 0 k = if k = 0 then 1 else 0 := by
  simp [tri, coeff_one]

/-- T(n+1, k+1) + tri(n, k) = tri(n+1, k+1) and T(n+1, 0) = tri(n+1, 0). -/
theorem key (n : ℕ) : T (n + 1) 0 = tri (n + 1) 0 ∧
    ∀ k, T (n + 1) (k + 1) + tri n k = tri (n + 1) (k + 1) := by
  induction n with
  | zero =>
    refine ⟨by simp [T, tri_zero], fun k => ?_⟩
    rcases k with _ | _ | k
    · simp [T, tri_one, tri_base]
    · rw [tri_add_two]; simp [T, tri_base]
    · rw [tri_add_two]; simp [T, tri_base]
  | succ n ih =>
    obtain ⟨h0, hk⟩ := ih
    have tz0 : tri n 0 = 1 := tri_zero n
    have tz1 : tri (n + 1) 0 = 1 := tri_zero (n + 1)
    refine ⟨by rw [T, h0, tri_zero, tri_zero], fun k => ?_⟩
    rcases k with _ | _ | k
    · show T (n + 2) 1 + tri (n + 1) 0 = tri (n + 2) 1
      have hT : T (n + 2) 1 = T (n + 1) 0 + T (n + 1) 1 := by rw [T]
      have e : T (n + 1) 1 + tri n 0 = tri (n + 1) 1 := hk 0
      have t1 : tri (n + 2) 1 = tri (n + 1) 0 + tri (n + 1) 1 := tri_one (n + 1)
      omega
    · show T (n + 2) 2 + tri (n + 1) 1 = tri (n + 2) 2
      have hT : T (n + 2) 2 = T (n + 1) 0 + T (n + 1) 1 + T (n + 1) 2 := by rw [T]
      have t2 : tri (n + 2) 2 = tri (n + 1) 0 + tri (n + 1) 1 + tri (n + 1) 2 := tri_add_two (n + 1) 0
      have e1 : T (n + 1) 1 + tri n 0 = tri (n + 1) 1 := hk 0
      have e2 : T (n + 1) 2 + tri n 1 = tri (n + 1) 2 := hk 1
      have t1 : tri (n + 1) 1 = tri n 0 + tri n 1 := tri_one n
      omega
    · show T (n + 2) (k + 3) + tri (n + 1) (k + 2) = tri (n + 2) (k + 3)
      have hT : T (n + 2) (k + 3) = T (n + 1) (k + 1) + T (n + 1) (k + 2) + T (n + 1) (k + 3) := by
        rw [T]
      have t2 : tri (n + 2) (k + 3) = tri (n + 1) (k + 1) + tri (n + 1) (k + 2) + tri (n + 1) (k + 3) :=
        tri_add_two (n + 1) (k + 1)
      have e0 : T (n + 1) (k + 1) + tri n k = tri (n + 1) (k + 1) := hk k
      have e1 : T (n + 1) (k + 2) + tri n (k + 1) = tri (n + 1) (k + 2) := hk (k + 1)
      have e2 : T (n + 1) (k + 3) + tri n (k + 2) = tri (n + 1) (k + 3) := hk (k + 2)
      have t3 : tri (n + 1) (k + 2) = tri n k + tri n (k + 1) + tri n (k + 2) := tri_add_two n k
      omega

theorem a_add_S (n : ℕ) : a (n + 1) + S n = S (n + 1) := by
  obtain ⟨h0, hk⟩ := key n
  unfold a S
  rw [sum_range_succ' (fun k => T (n + 1) k), sum_range_succ' (fun k => tri (n + 1) k), h0]
  rw [show ∑ k ∈ range (n + 1), tri (n + 1) (k + 1)
      = ∑ k ∈ range (n + 1), (T (n + 1) (k + 1) + tri n k) from
      sum_congr rfl (fun k _ => (hk k).symm), sum_add_distrib]
  ring

/-- OEIS A025191: a(n) = A027914(n) − A027914(n−1) for n ≥ 1. -/
theorem oeis_A025191 (n : ℕ) (hn : 1 ≤ n) : a n + S (n - 1) = S n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using a_add_S m


/-! ## Second formula: a(n) = (A081673(n) − A081673(n−1))/2

A081673 is defined from its e.g.f. e^(3x) − e^x·(1 − I_0(2x)), I_0(2x) = Σ_m x^(2m)/(m!)².
Proof: A081673(n) = 3^n − 1 + tri(n,n) (coefficients of the e.g.f.; the coefficient of
e^x·I_0(2x) is the central trinomial coefficient Σ_k C(n,k)C(k,n−k)), and 2S(n) = 3^n + tri(n,n)
(symmetry tri(n,k) = tri(n,2n−k) and Σ_k tri(n,k) = 3^n). -/

theorem tri_gt : ∀ n k, 2 * n < k → tri n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; rw [tri_base, if_neg (by omega)]
  | succ n ih =>
    intro k hk
    rw [tri_step, ih k (by omega), if_pos (by omega), ih (k - 1) (by omega), if_pos (by omega),
      ih (k - 2) (by omega)]

theorem P3_deg : (1 + X + X ^ 2 : ℕ[X]).natDegree ≤ 2 := by
  compute_degree

theorem P3_pow_deg (n : ℕ) : ((1 + X + X ^ 2 : ℕ[X]) ^ n).natDegree ≤ 2 * n :=
  natDegree_pow_le.trans (by have := P3_deg; nlinarith)

theorem P3_refl : reflect 2 (1 + X + X ^ 2 : ℕ[X]) = 1 + X + X ^ 2 := by
  rw [show (1 + X + X ^ 2 : ℕ[X]) = C 1 * X ^ 0 + C 1 * X ^ 1 + C 1 * X ^ 2 by simp]
  rw [reflect_add, reflect_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow, reflect_C_mul_X_pow,
    revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  norm_num
  ring

theorem pow_refl : ∀ n, reflect (2 * n) ((1 + X + X ^ 2 : ℕ[X]) ^ n) = (1 + X + X ^ 2) ^ n
  | 0 => by
    rw [pow_zero, show (1 : ℕ[X]) = C 1 by simp, reflect_C]
    simp
  | n + 1 => by
    rw [pow_succ, show 2 * (n + 1) = 2 * n + 2 by ring, reflect_mul _ _ (P3_pow_deg n) P3_deg,
      pow_refl n, P3_refl]

theorem tri_symm (n k : ℕ) (hk : k ≤ 2 * n) : tri n k = tri n (2 * n - k) := by
  unfold tri
  conv_lhs => rw [← pow_refl n]
  rw [coeff_reflect, revAt_le hk]

theorem tri_sum (n : ℕ) : ∑ k ∈ range (2 * n + 1), tri n k = 3 ^ n := by
  have h := eval_eq_sum_range' (p := (1 + X + X ^ 2 : ℕ[X]) ^ n) (n := 2 * n + 1)
    (by have := P3_pow_deg n; omega) 1
  simp only [eval_pow, eval_add, eval_one, eval_X, one_pow, mul_one] at h
  norm_num at h
  unfold tri
  exact h.symm

theorem two_S (n : ℕ) : 2 * S n = 3 ^ n + tri n n := by
  rw [← tri_sum]
  unfold S
  rw [show 2 * n + 1 = (n + 1) + n by ring, Finset.sum_range_add (fun k => tri n k) (n + 1) n]
  have h1 : ∑ x ∈ range n, tri n (n + 1 + x) = ∑ x ∈ range n, tri n x := by
    calc ∑ x ∈ range n, tri n (n + 1 + x) = ∑ x ∈ range n, tri n (n - 1 - x) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp only [Finset.mem_range] at hx
          rw [tri_symm n (n + 1 + x) (by omega)]
          congr 1
          omega
      _ = ∑ x ∈ range n, tri n x := Finset.sum_range_reflect (fun j => tri n j) n
  have h2 : ∑ k ∈ range (n + 1), tri n k = ∑ k ∈ range n, tri n k + tri n n :=
    Finset.sum_range_succ _ _
  rw [h1]
  omega

/-- Central trinomial coefficient: tri(n,n) = Σ_k C(n,k)·C(k,n−k). -/
theorem tri_center (n : ℕ) : tri n n = ∑ k ∈ range (n + 1), n.choose k * k.choose (n - k) := by
  unfold tri
  rw [show (1 + X + X ^ 2 : ℕ[X]) = X * (X + 1) + 1 by ring, add_pow, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [one_pow, mul_one, ← C_eq_natCast, coeff_mul_C, mul_pow, coeff_X_pow_mul',
    if_pos (by omega), coeff_X_add_one_pow]
  simp only [Nat.cast_id]
  ring

noncomputable def I0 : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k % 2 = 0 then 1 / ((k / 2).factorial : ℚ) ^ 2 else 0

/-- A081673: e.g.f. e^(3x) − e^x·(1 − I_0(2x)). -/
noncomputable def egf : PowerSeries ℚ :=
  PowerSeries.rescale 3 (PowerSeries.exp ℚ) - PowerSeries.exp ℚ * (1 - I0)

noncomputable def A081673 (n : ℕ) : ℚ := (n.factorial : ℚ) * PowerSeries.coeff n egf

theorem fact_ne (m : ℕ) : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

theorem cent (n : ℕ) : (n.factorial : ℚ) *
    PowerSeries.coeff n (PowerSeries.exp ℚ * I0) = (tri n n : ℚ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, tri_center]
  push_cast
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij_ne_zero (fun k _ _ => 2 * k - n)
  · intro k hk _
    simp only [Finset.mem_range] at hk ⊢
    omega
  · intro k1 hk1 hne1 k2 hk2 hne2 h
    have e1 : n - k1 ≤ k1 := by
      by_contra hc
      apply hne1
      rw [Nat.choose_eq_zero_of_lt (show k1 < n - k1 by omega)]
      simp
    have e2 : n - k2 ≤ k2 := by
      by_contra hc
      apply hne2
      rw [Nat.choose_eq_zero_of_lt (show k2 < n - k2 by omega)]
      simp
    simp only [Finset.mem_range] at hk1 hk2
    omega
  · intro i hi hne
    simp only [Finset.mem_range] at hi
    have hev : (n - i) % 2 = 0 := by
      by_contra hc
      apply hne
      simp only [I0, PowerSeries.coeff_mk, if_neg hc, mul_zero]
    refine ⟨(n + i) / 2, by simp only [Finset.mem_range]; omega, ?_, by omega⟩
    have h1 : 0 < n.choose ((n + i) / 2) := Nat.choose_pos (by omega)
    have h2 : 0 < ((n + i) / 2).choose (n - (n + i) / 2) := Nat.choose_pos (by omega)
    positivity
  · intro k hk hne
    simp only [Finset.mem_range] at hk
    have e1 : n - k ≤ k := by
      by_contra hc
      apply hne
      rw [Nat.choose_eq_zero_of_lt (show k < n - k by omega)]
      simp
    have hev : (n - (2 * k - n)) % 2 = 0 := by omega
    have hhalf : (n - (2 * k - n)) / 2 = n - k := by omega
    simp only [I0, PowerSeries.coeff_mk, if_pos hev, hhalf, PowerSeries.coeff_exp,
      Algebra.algebraMap_self_apply]
    rw [Nat.cast_choose ℚ (show k ≤ n by omega), Nat.cast_choose ℚ e1,
      show k - (n - k) = 2 * k - n by omega]
    have := fact_ne n; have := fact_ne k; have := fact_ne (n - k); have := fact_ne (2 * k - n)
    field_simp

theorem A081673_eq (n : ℕ) : A081673 n = 3 ^ n - 1 + (tri n n : ℚ) := by
  unfold A081673 egf
  rw [mul_sub, mul_one, map_sub, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_self_apply, mul_sub, mul_sub, ← cent n]
  have := fact_ne n
  field_simp
  ring

/-- OEIS A025191, second formula: a(n) = (A081673(n) − A081673(n−1))/2 for n ≥ 1. -/
theorem oeis_A025191_second (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (A081673 n - A081673 (n - 1)) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega, A081673_eq, A081673_eq]
  have h1 : (2 * S (m + 1) : ℚ) = 3 ^ (m + 1) + tri (m + 1) (m + 1) := by exact_mod_cast two_S (m + 1)
  have h2 : (2 * S m : ℚ) = 3 ^ m + tri m m := by exact_mod_cast two_S m
  have h3 : (a (m + 1) : ℚ) + S m = S (m + 1) := by exact_mod_cast a_add_S m
  linarith

end A025191

#print axioms A025191.oeis_A025191
#print axioms A025191.oeis_A025191_second
