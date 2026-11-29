import Mathlib

/-!
# OEIS A382437

`a(0) = 2`, `a(n) = a(n-1)^2 + 4 a(n-1)`.  Conjecture of the entry:
`a(n) = Σ_{k=1..2^n} 2^n · 2^k · C(2^n + k - 1, 2k - 1) / k`.

Proof: `a(n) + 2` satisfies `b ↦ b^2 - 2` with start `4 = 2·T_1(2)`, so `a(n) = 2 T_{2^n}(2) - 2`
(`T` = Chebyshev polynomial, `2 T_{2m} = (2 T_m)^2 - 2`).  With `b_m = Σ_k C(m+k, 2k) 2^k`
(a Morgan-Voyce number) one has `b_{m+2} = 4 b_{m+1} - b_m` (Pascal twice) and
`b_{m+1} + b_m = 2 T_{m+1}(2)`; finally `(m/k) C(m+k-1, 2k-1) = C(m+k, 2k) + C(m+k-1, 2k)`, so the
sum of the entry equals `b_M + b_{M-1} - 2 = 2 T_M(2) - 2` for every `M ≥ 1`.
-/

open Finset Polynomial Polynomial.Chebyshev

namespace A382437

def a : ℕ → ℕ
  | 0 => 2
  | n + 1 => a n ^ 2 + 4 * a n

/-- `T_m(2)`. -/
noncomputable def tv (m : ℤ) : ℤ := (T ℤ m).eval 2

theorem tv_add_two (m : ℤ) : tv (m + 2) = 4 * tv (m + 1) - tv m := by
  simp only [tv, T_add_two, eval_sub, eval_mul, eval_X, eval_ofNat]; ring

theorem tv_double (m : ℤ) : tv (m + m) = 2 * tv m ^ 2 - 1 := by
  have h := congrArg (eval (2 : ℤ)) (T_mul_T ℤ m m)
  simp only [eval_mul, eval_add, sub_self, T_zero, eval_one, eval_ofNat] at h
  simp only [tv]; linear_combination -h

theorem a_eq (n : ℕ) : (a n : ℤ) = 2 * tv ((2 : ℤ) ^ n) - 2 := by
  induction n with
  | zero => norm_num [a, tv, T_one]
  | succ n ih =>
    rw [a, show (2 : ℤ) ^ (n + 1) = 2 ^ n + 2 ^ n by ring, tv_double]
    push_cast; rw [ih]; ring

/-- Morgan-Voyce numbers `b_m = Σ_k C(m+k, 2k) 2^k`. -/
def b (m : ℕ) : ℤ := ∑ k ∈ range (m + 1), ((m + k).choose (2 * k) : ℤ) * 2 ^ k

theorem b_ext (m N : ℕ) (hN : m + 1 ≤ N) :
    b m = ∑ k ∈ range N, ((m + k).choose (2 * k) : ℤ) * 2 ^ k := by
  rw [b]
  apply sum_subset (range_subset_range.2 hN)
  intro k _ hk
  simp only [mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem term (m k : ℕ) :
    ((m + 2 + (k + 1)).choose (2 * (k + 1)) : ℤ) =
      2 * ((m + 1 + (k + 1)).choose (2 * (k + 1))) - ((m + (k + 1)).choose (2 * (k + 1))) +
        ((m + 1 + k).choose (2 * k)) := by
  have p1 : (m + 3 + k).choose (2 * k + 2) = (m + 2 + k).choose (2 * k + 1) + (m + 2 + k).choose (2 * k + 2) := by
    rw [show m + 3 + k = (m + 2 + k) + 1 by ring, show 2 * k + 2 = (2 * k + 1) + 1 by ring]
    exact Nat.choose_succ_succ' _ _
  have p2 : (m + 2 + k).choose (2 * k + 1) = (m + 1 + k).choose (2 * k) + (m + 1 + k).choose (2 * k + 1) := by
    rw [show m + 2 + k = (m + 1 + k) + 1 by ring]
    exact Nat.choose_succ_succ' _ _
  have p3 : (m + 2 + k).choose (2 * k + 2) = (m + 1 + k).choose (2 * k + 1) + (m + 1 + k).choose (2 * k + 2) := by
    rw [show m + 2 + k = (m + 1 + k) + 1 by ring, show 2 * k + 2 = (2 * k + 1) + 1 by ring]
    exact Nat.choose_succ_succ' _ _
  rw [show m + 2 + (k + 1) = m + 3 + k by ring, show 2 * (k + 1) = 2 * k + 2 by ring,
    show m + 1 + (k + 1) = m + 2 + k by ring, show m + (k + 1) = m + 1 + k by ring]
  push_cast [p1, p2, p3]; ring

theorem shift (m' N : ℕ) (hN : m' + 1 ≤ N + 1) :
    b m' = 1 + ∑ k ∈ range N, ((m' + (k + 1)).choose (2 * (k + 1)) : ℤ) * 2 ^ (k + 1) := by
  rw [b_ext m' (N + 1) hN, sum_range_succ']
  simp only [add_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
  ring

theorem b_rec (m : ℕ) : b (m + 2) = 4 * b (m + 1) - b m := by
  have S2 := shift (m + 2) (m + 2) le_rfl
  have S1 := shift (m + 1) (m + 2) (by omega)
  have S0 := shift m (m + 2) (by omega)
  have Sb1 := b_ext (m + 1) (m + 2) le_rfl
  rw [S2, sum_congr rfl (fun k _ => by rw [term])]
  have hsplit : ∑ k ∈ range (m + 2),
      (2 * ((m + 1 + (k + 1)).choose (2 * (k + 1)) : ℤ) - ((m + (k + 1)).choose (2 * (k + 1)) : ℤ) +
        ((m + 1 + k).choose (2 * k) : ℤ)) * 2 ^ (k + 1) =
      2 * ∑ k ∈ range (m + 2), ((m + 1 + (k + 1)).choose (2 * (k + 1)) : ℤ) * 2 ^ (k + 1) -
        ∑ k ∈ range (m + 2), ((m + (k + 1)).choose (2 * (k + 1)) : ℤ) * 2 ^ (k + 1) +
        2 * ∑ k ∈ range (m + 2), ((m + 1 + k).choose (2 * k) : ℤ) * 2 ^ k := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro k _; ring
  rw [hsplit]
  linear_combination -2 * S1 + S0 - 2 * Sb1

theorem b_sum (m : ℕ) : b (m + 1) + b m = 2 * tv ((m : ℤ) + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp [b, tv, T_one, sum_range_succ]
    · simp [b, tv, T_two, sum_range_succ]
    · have r1 := b_rec (m + 1)
      have r0 := b_rec m
      rw [show m + 1 + 2 = m + 1 + 1 + 1 by ring] at r1
      rw [show m + 2 = m + 1 + 1 by ring] at r0
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have ht := tv_add_two ((m : ℤ) + 1)
      push_cast at h1 h0 ⊢
      rw [show (m : ℤ) + 1 + 1 + 1 = (m : ℤ) + 1 + 2 by ring]
      rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 1 + 1 from rfl] at h1
      linear_combination r1 + r0 + 4 * h1 - h0 - 2 * ht

/-- `(m+1)/(j+1) · C(m+j+1, 2j+1) = C(m+j+2, 2j+2) + C(m+j+1, 2j+2)` for `j ≤ m`. -/
theorem coeff (m j : ℕ) (hj : j ≤ m) :
    ((m + 1 : ℚ) / (j + 1)) * ((m + j + 1).choose (2 * j + 1) : ℚ) =
      ((m + j + 2).choose (2 * j + 2) : ℚ) + ((m + j + 1).choose (2 * j + 2) : ℚ) := by
  have e1 := Nat.add_one_mul_choose_eq (m + j + 1) (2 * j + 1)
  have e2 := Nat.choose_succ_right_eq (m + j + 1) (2 * j + 1)
  rw [show m + j + 1 + 1 = m + j + 2 by ring, show 2 * j + 1 + 1 = 2 * j + 2 by ring] at e1
  rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring, show m + j + 1 - (2 * j + 1) = m - j by omega] at e2
  have e1' : ((m + j + 2 : ℕ) : ℚ) * ((m + j + 1).choose (2 * j + 1) : ℚ) =
      ((m + j + 2).choose (2 * j + 2) : ℚ) * (2 * j + 2) := by exact_mod_cast e1
  have e2' : ((m + j + 1).choose (2 * j + 2) : ℚ) * (2 * j + 2) =
      ((m + j + 1).choose (2 * j + 1) : ℚ) * ((m - j : ℕ) : ℚ) := by exact_mod_cast e2
  rw [Nat.cast_sub hj] at e2'
  push_cast at e1'
  have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  nlinarith [e1', e2']

/-- The sum of the entry, for general `M`. -/
noncomputable def E (M : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 M, (M : ℚ) * 2 ^ k * ((M + k - 1).choose (2 * k - 1) : ℚ) / k

theorem E_eq (m : ℕ) : E (m + 1) = b (m + 1) + b m - 2 := by
  rw [E, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show m + 1 + 1 - 1 = m + 1 by omega]
  have hterm : ∀ j ∈ range (m + 1),
      ((m + 1 : ℕ) : ℚ) * 2 ^ (1 + j) * ((m + 1 + (1 + j) - 1).choose (2 * (1 + j) - 1) : ℚ) / ((1 + j : ℕ) : ℚ) =
        (((m + j + 2).choose (2 * j + 2) : ℚ) + ((m + j + 1).choose (2 * j + 2) : ℚ)) * 2 ^ (j + 1) := by
    intro j hj
    have hj' : j ≤ m := by simp at hj; omega
    rw [show m + 1 + (1 + j) - 1 = m + j + 1 by omega, show 2 * (1 + j) - 1 = 2 * j + 1 by omega,
      ← coeff m j hj', add_comm 1 j]
    push_cast; field_simp
  rw [sum_congr rfl hterm]
  have hb1 : (b (m + 1) : ℚ) = 1 + ∑ j ∈ range (m + 1), ((m + j + 2).choose (2 * j + 2) : ℚ) * 2 ^ (j + 1) := by
    rw [b, sum_range_succ']; push_cast
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_zero, add_zero]
    rw [add_comm]; congr 1; apply sum_congr rfl; intro j _
    simp only [show m + 1 + (j + 1) = m + j + 2 by ring, show 2 * (j + 1) = 2 * j + 2 by ring]
  have hb0 : (b m : ℚ) = 1 + ∑ j ∈ range (m + 1), ((m + j + 1).choose (2 * j + 2) : ℚ) * 2 ^ (j + 1) := by
    rw [b_ext m (m + 2) (by omega), sum_range_succ']; push_cast
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_zero, add_zero]
    rw [add_comm]; congr 1
  rw [hb1, hb0]
  rw [show ∑ j ∈ range (m + 1), (((m + j + 2).choose (2 * j + 2) : ℚ) + ((m + j + 1).choose (2 * j + 2) : ℚ)) * 2 ^ (j + 1) =
    ∑ j ∈ range (m + 1), ((m + j + 2).choose (2 * j + 2) : ℚ) * 2 ^ (j + 1) +
      ∑ j ∈ range (m + 1), ((m + j + 1).choose (2 * j + 2) : ℚ) * 2 ^ (j + 1) by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun j _ => by ring)]
  ring

/-- **Conjecture of A382437.** -/
theorem conj (n : ℕ) : (a n : ℚ) = ∑ k ∈ Icc 1 (2 ^ n : ℕ),
    (2 : ℚ) ^ n * 2 ^ k * (((2 ^ n + k - 1 : ℕ).choose (2 * k - 1) : ℕ) : ℚ) / (k : ℚ) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
  have hE : E (m + 1) = ∑ k ∈ Icc 1 (2 ^ n : ℕ),
      (2 : ℚ) ^ n * 2 ^ k * (((2 ^ n + k - 1 : ℕ).choose (2 * k - 1) : ℕ) : ℚ) / (k : ℚ) := by
    rw [E, ← hm]; push_cast; rfl
  rw [← hE, E_eq]
  have h1 := b_sum m
  have h2 := a_eq n
  rw [show ((2 : ℤ) ^ n) = (m : ℤ) + 1 by exact_mod_cast hm] at h2
  have : (a n : ℤ) = b (m + 1) + b m - 2 := by rw [h2, h1]
  exact_mod_cast this

end A382437

#print axioms A382437.conj
