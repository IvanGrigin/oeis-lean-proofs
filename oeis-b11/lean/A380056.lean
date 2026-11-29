import Mathlib

/-!
# OEIS A380056 (P. D. Hanna, 2025): expansion of the e.g.f. (exp(x) − 1)/cos(2x)

a(n) = n! · [xⁿ] (exp(x) − 1)·cos(2x)⁻¹ (computed in ℚ⟦x⟧).
Conjecture 1 of the entry, proved here (`oeis_A380056_conj1`): a(n) ≡ 1 (mod 4) for n ≥ 1
(in particular a(n) is an integer).
Conjecture 2 (5 ∣ a(4n)) is not addressed.

Proof: let s_k = k!·[x^k] sec(2x).  From cos(2x)·sec(2x) = 1,
s_n = −Σ_{i<n, n−i even} C(n,i)·(−1)^((n−i)/2)·2^(n−i)·s_i, so 4 ∣ s_n for n ≥ 1, and
a(n) = Σ_{j<n} C(n,j)·s_j ≡ s_0 = 1 (mod 4).
-/

open PowerSeries Finset Nat

namespace A380056

/-- cos(2x). -/
noncomputable def C2 : ℚ⟦X⟧ := rescale (2 : ℚ) (cos ℚ)

/-- The e.g.f. (exp(x) − 1)/cos(2x). -/
noncomputable def A : ℚ⟦X⟧ := (exp ℚ - 1) * C2⁻¹

/-- A380056. -/
noncomputable def a (n : ℕ) : ℚ := (n ! : ℚ) * coeff n A

/-- The sign/size factor of cos(2x): `j! [x^j] cos(2x)`. -/
def cc (j : ℕ) : ℤ := if Even j then (-1) ^ (j / 2) * 2 ^ j else 0

/-- `s k = k! [x^k] sec(2x)`, by the recursion coming from cos(2x)·sec(2x) = 1. -/
def s : ℕ → ℤ
  | 0 => 1
  | n + 1 => -(∑ i : Fin (n + 1), ((n + 1).choose i.val : ℤ) * cc (n + 1 - i.val) * s i.val)
decreasing_by exact i.isLt

lemma s_succ (n : ℕ) :
    s (n + 1) = -(∑ i ∈ range (n + 1), ((n + 1).choose i : ℤ) * cc (n + 1 - i) * s i) := by
  rw [s]; congr 1; exact (Finset.sum_range (fun i => ((n + 1).choose i : ℤ) * cc (n + 1 - i) * s i)).symm

lemma coeff_C2 (j : ℕ) : coeff j C2 = (cc j : ℚ) / (j ! : ℚ) := by
  rw [C2, coeff_rescale, cos, coeff_mk, cc]
  split_ifs with h
  · simp only [Algebra.algebraMap_self_apply]; push_cast; ring
  · simp

/-- The series of `s k / k!` is the inverse of cos(2x). -/
lemma sec_eq : C2⁻¹ = PowerSeries.mk (fun k => (s k : ℚ) / (k ! : ℚ)) := by
  symm
  rw [eq_inv_iff_mul_eq_one (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_C2]; simp [cc])]
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i (PowerSeries.mk fun k => (s k : ℚ) / (k ! : ℚ)) * coeff j C2), coeff_one]
  simp only [coeff_mk, coeff_C2]
  rcases n with _ | n
  · simp [s, cc]
  · rw [if_neg (by omega)]
    have hterm : ∀ i ∈ range (n + 1 + 1),
        (s i : ℚ) / (i ! : ℚ) * ((cc (n + 1 - i) : ℚ) / ((n + 1 - i) ! : ℚ)) =
          ((n + 1).choose i : ℚ) * (cc (n + 1 - i) : ℚ) * (s i : ℚ) / ((n + 1) ! : ℚ) := by
      intro i hi
      have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [Nat.cast_choose ℚ hi']
      have h1 : (i ! : ℚ) ≠ 0 := by positivity
      have h2 : ((n + 1 - i) ! : ℚ) ≠ 0 := by positivity
      have h3 : ((n + 1) ! : ℚ) ≠ 0 := by positivity
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_range_succ]
    have hs := s_succ n
    have hsq : ((s (n + 1) : ℤ) : ℚ) =
        -(∑ i ∈ range (n + 1), ((n + 1).choose i : ℚ) * (cc (n + 1 - i) : ℚ) * (s i : ℚ)) := by
      rw [hs]; push_cast; rfl
    rw [Nat.choose_self, Nat.sub_self, hsq]
    simp [cc]

/-- `a(n) = Σ_{j<n} C(n,j) s_j`. -/
lemma a_eq (n : ℕ) : a n = ((∑ j ∈ range n, (n.choose j : ℤ) * s j : ℤ) : ℚ) := by
  unfold a A
  rw [sec_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i (exp ℚ - 1) * coeff j (PowerSeries.mk fun k => (s k : ℚ) / (k ! : ℚ)))]
  simp only [map_sub, coeff_exp, coeff_one, coeff_mk, Algebra.algebraMap_self_apply]
  rw [Finset.sum_range_succ', mul_add]
  have h0 : (1 / ((0 ! : ℕ) : ℚ) - if (0 : ℕ) = 0 then (1 : ℚ) else 0) = 0 := by simp
  rw [h0, zero_mul, mul_zero, add_zero, Finset.mul_sum]
  push_cast
  rw [← Finset.sum_range_reflect (fun j => (n.choose j : ℚ) * (s j : ℚ)) n]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < n := mem_range.mp hk
  rw [sub_zero]
  rw [show n - (k + 1) = n - 1 - k by omega, Nat.cast_choose ℚ (show n - 1 - k ≤ n by omega),
    show n - (n - 1 - k) = k + 1 by omega]
  have h1 : ((k + 1) ! : ℚ) ≠ 0 := by positivity
  have h2 : ((n - 1 - k) ! : ℚ) ≠ 0 := by positivity
  field_simp

lemma four_dvd_s (n : ℕ) (hn : 1 ≤ n) : (4 : ℤ) ∣ s n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [s_succ]
  refine Dvd.dvd.neg_right (Finset.dvd_sum fun i hi => ?_)
  have hi' : i < m + 1 := mem_range.mp hi
  unfold cc
  split_ifs with he
  · obtain ⟨r, hr⟩ := he
    have hr1 : 1 ≤ r := by omega
    rw [hr, show r + r = 2 * r by ring, pow_mul]
    have : (4 : ℤ) ∣ (2 ^ 2) ^ r := by
      rw [show (2 : ℤ) ^ 2 = 4 by norm_num]; exact dvd_pow_self 4 (by omega)
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_left this _) _) _
  · simp

/-- **A380056, Conjecture 1**: `a(n) ≡ 1 (mod 4)` for `n ≥ 1` (an integer). -/
theorem oeis_A380056_conj1 (n : ℕ) (hn : 1 ≤ n) : ∃ m : ℤ, a n = 4 * m + 1 := by
  rw [a_eq]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hdiv : (4 : ℤ) ∣ ∑ j ∈ range k, ((k + 1).choose (j + 1) : ℤ) * s (j + 1) :=
    Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (four_dvd_s (j + 1) (by omega)) _
  obtain ⟨m, hm⟩ := hdiv
  refine ⟨m, ?_⟩
  rw [hm]
  simp [s]

end A380056

#print axioms A380056.oeis_A380056_conj1
