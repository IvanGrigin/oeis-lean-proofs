import Mathlib

/-!
# OEIS A371898

Triangle `T(n,k) = n·k·(T(n-1,k-1) + T(n-1,k))` for `k > 0`, `T(n,0) = 1`, `T(i,j) = 0` for
`j > i`.  Conjecture of the entry: `Σ_{k=0..n} (-1)^(n-k) T(n,k) = A000166(n)` (derangements).
(The other conjecture, on the e.g.f. of the columns, is not treated.)

Proof: with `E(n) = Σ_k (-1)^k T(n,k)` the recurrence gives `E(n+1) = 1 - (n+1) E(n)`, i.e.
`D(n) = (-1)^n E(n)` satisfies `D(n+1) = (n+1) D(n) - (-1)^n`, the recurrence of derangements.
-/

open Finset

namespace A371898

/-- The triangle (with `T(i,j) = 0` for `j > i`). -/
def T : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => 1
  | n + 1, k + 1 => (n + 1) * (k + 1) * (T n k + T n (k + 1))

theorem T_zero_of_lt : ∀ n k, n < k → T n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; simp [T]; omega
  | succ n ih =>
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show k ≠ 0 by omega)
    simp only [T, ih k (by omega), ih (k + 1) (by omega), add_zero, mul_zero]

/-- `E(n) = Σ_k (-1)^k T(n,k)`. -/
def E (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (-1) ^ k * T n k

theorem E_succ (n : ℕ) : E (n + 1) = 1 - (n + 1) * E n := by
  have hA : ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((k + 1) * T n (k + 1)) =
      -∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (k * T n k) := by
    have h := sum_range_succ' (fun j => (-1 : ℤ) ^ j * (j * T n j)) (n + 1)
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at h
    rw [sum_range_succ, T_zero_of_lt n (n + 1) (by omega)] at h
    simp only [mul_zero, add_zero] at h
    rw [h, ← sum_neg_distrib]
    apply sum_congr rfl; intro k _; push_cast; ring
  rw [E, sum_range_succ']
  simp only [T, pow_zero, one_mul]
  have : ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (k + 1) * ((n + 1 : ℤ) * (k + 1) * (T n k + T n (k + 1))) =
      -(n + 1) * (∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((k + 1) * T n k) +
        ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((k + 1) * T n (k + 1))) := by
    rw [← sum_add_distrib, mul_sum]; apply sum_congr rfl; intro k _; ring
  push_cast at this ⊢
  rw [this, hA, E, ← sum_neg_distrib, ← sum_add_distrib]
  rw [show ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ k * ((k + 1) * T n k) + -((-1) ^ k * (k * T n k))) =
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * T n k from sum_congr rfl (fun k _ => by ring)]
  ring

/-- **Conjecture of A371898**: `Σ_{k=0..n} (-1)^(n-k) T(n,k) = A000166(n)`. -/
theorem conj (n : ℕ) : ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - k) * T n k = numDerangements n := by
  have hD : ∀ n, ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - k) * T n k = (-1) ^ n * E n := by
    intro n
    rw [E, mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by simp at hk; omega
    rw [← mul_assoc, show (-1 : ℤ) ^ n = (-1) ^ (n - k) * (-1) ^ k by rw [← pow_add, Nat.sub_add_cancel hk'],
      mul_assoc ((-1 : ℤ) ^ (n - k)), ← pow_add, ← two_mul, pow_mul]
    simp
  rw [hD]
  induction n with
  | zero => simp [E, T]
  | succ n ih =>
    rw [E_succ, numDerangements_succ, ← ih]
    push_cast; ring

end A371898

#print axioms A371898.conj
