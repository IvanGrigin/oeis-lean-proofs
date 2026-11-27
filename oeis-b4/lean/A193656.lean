/-
OEIS A193656 (Fav 5.2, OEIS-B4 PROOFS.md, Theorem 2): the Q-residue of
  p_n(x) = Σ_{k=0}^{n} 2^(n-k) · 5^k · x^(n-k)
for the triangle t(i,j) = 1 equals 3·5^n − 2·4^n.

Definitions follow A193649:
  q(k,x) = Σ_{j=0}^{k} t(k,j) x^(k-j);
  D(p)   = p(0)·q(n-1,x) + … + p(n-1)·q(0,x) + p(n) for p = p(0)x^n + … + p(n),
           and D(p) = p for constants.
Writing the coefficient of x^m as c_m, this is D(p) = c_0 + Σ_{m≥1} c_m · q(m-1,x), i.e.
D is the ℤ-linear map with D(x^m) = q(m-1,x) for m ≥ 1 and D(1) = 1 (`D` below; the
equivalence is this re-indexing of the same sum, not a different definition).
The Q-residue of p_n is the constant D^n(p_n) (n = deg p_n, the leading coefficient 2^n ≠ 0).

Main results: `residue_poly` (D^n(p_n) is the constant polynomial 3·5^n − 2·4^n) and
`oeis_A193656` (its constant coefficient a(n) equals 3·5^n − 2·4^n).
-/
import Mathlib

open Polynomial Finset

namespace A193656

/-- The triangle t(i,j) = 1. -/
def t (_ _ : ℕ) : ℤ := 1

/-- q(k,x) = Σ_{j=0}^{k} t(k,j) x^(k-j). -/
noncomputable def q (k : ℕ) : ℤ[X] := ∑ j ∈ range (k + 1), C (t k j) * X ^ (k - j)

/-- Image of x^m under the downstep. -/
noncomputable def img (m : ℕ) : ℤ[X] := if m = 0 then 1 else q (m - 1)

/-- The Q-downstep, extended linearly from D(x^m) = img m. -/
noncomputable def D : ℤ[X] →ₗ[ℤ] ℤ[X] :=
  Polynomial.lsum (fun m => LinearMap.smulRight (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (img m))

/-- p_n = Σ_{k=0}^{n} 2^(n-k) 5^k x^(n-k). -/
noncomputable def p (n : ℕ) : ℤ[X] := ∑ k ∈ range (n + 1), C ((2 : ℤ) ^ (n - k) * 5 ^ k) * X ^ (n - k)

/-- A193656(n): the constant term of D^n(p_n). -/
noncomputable def a (n : ℕ) : ℤ := ((D ^ n) (p n)).coeff 0

theorem D_monomial (m : ℕ) (c : ℤ) : D (monomial m c) = c • img m := by
  simp [D, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

theorem D_X_pow (m : ℕ) : D (X ^ m) = img m := by
  rw [← monomial_one_right_eq_X_pow, D_monomial, one_smul]

theorem q_eq (k : ℕ) : q k = ∑ j ∈ range (k + 1), (X : ℤ[X]) ^ j := by
  unfold q t
  simp only [map_one, one_mul]
  have := Finset.sum_range_reflect (fun j => (X : ℤ[X]) ^ j) (k + 1)
  simpa using this

/-- Residue of x^m: ρ(0) = 1, ρ(m) = 2^(m-1). -/
def ρ (m : ℕ) : ℤ := if m = 0 then 1 else 2 ^ (m - 1)

theorem sum_ρ (m : ℕ) : ∑ j ∈ range (m + 1), ρ j = 2 ^ m := by
  induction m with
  | zero => simp [ρ]
  | succ m ih =>
    rw [sum_range_succ, ih]
    simp [ρ, pow_succ]
    ring

theorem iter (k : ℕ) : ∀ m, m ≤ k → (D ^ k) (X ^ m) = C (ρ m) := by
  induction k with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this
    simp [ρ]
  | succ k ih =>
    intro m hm
    rw [pow_succ, Module.End.mul_apply, D_X_pow]
    rcases m with _ | m
    · simp only [img]
      have := ih 0 (Nat.zero_le _)
      simpa [ρ] using this
    · simp only [img, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, q_eq, map_sum]
      rw [Finset.sum_congr rfl (fun j hj => ih j (by simp at hj; omega)), ← map_sum, sum_ρ]
      simp [ρ]

theorem image_term (n k : ℕ) (hk : k ≤ n) :
    (D ^ n) (C ((2 : ℤ) ^ (n - k) * 5 ^ k) * X ^ (n - k))
      = C ((2 : ℤ) ^ (n - k) * 5 ^ k * ρ (n - k)) := by
  rw [← smul_eq_C_mul, map_smul, iter n (n - k) (by omega), smul_eq_C_mul, ← C_mul]

theorem numeric_refl (n : ℕ) :
    ∑ i ∈ range (n + 1), (2 : ℤ) ^ i * 5 ^ (n - i) * ρ i = 3 * 5 ^ n - 2 * 4 ^ n := by
  induction n with
  | zero => simp [ρ]
  | succ n ih =>
    rw [sum_range_succ]
    have hs : ∑ i ∈ range (n + 1), (2 : ℤ) ^ i * 5 ^ (n + 1 - i) * ρ i
        = 5 * ∑ i ∈ range (n + 1), (2 : ℤ) ^ i * 5 ^ (n - i) * ρ i := by
      rw [mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have : n + 1 - i = (n - i) + 1 := by simp at hi; omega
      rw [this, pow_succ]
      ring
    rw [hs, ih]
    simp [ρ]
    simp only [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring

theorem numeric (n : ℕ) :
    ∑ k ∈ range (n + 1), (2 : ℤ) ^ (n - k) * 5 ^ k * ρ (n - k) = 3 * 5 ^ n - 2 * 4 ^ n := by
  rw [← numeric_refl n, ← Finset.sum_range_reflect (fun i => (2 : ℤ) ^ i * 5 ^ (n - i) * ρ i) (n + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  have : n + 1 - 1 - k = n - k := by omega
  have h2 : n - (n - k) = k := by simp at hk; omega
  simp only [this, h2]

/-- D^n(p_n) is the constant polynomial 3·5^n − 2·4^n. -/
theorem residue_poly (n : ℕ) : (D ^ n) (p n) = C (3 * 5 ^ n - 2 * 4 ^ n) := by
  unfold p
  rw [map_sum, Finset.sum_congr rfl (fun k hk => image_term n k (by simp at hk; omega)),
    ← map_sum, numeric]

/-- OEIS A193656: a(n) = 3·5^n − 2·4^n for all n ≥ 0. -/
theorem oeis_A193656 (n : ℕ) : a n = 3 * 5 ^ n - 2 * 4 ^ n := by
  rw [a, residue_poly, coeff_C_zero]

end A193656

#print axioms A193656.residue_poly
#print axioms A193656.oeis_A193656
