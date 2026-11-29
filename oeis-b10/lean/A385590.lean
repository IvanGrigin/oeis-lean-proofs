import Mathlib

/-!
# OEIS A385590

Triangle: for `n ≥ 1` let `i > 1` with `F(i) ≤ n < F(i+1)` (`i = A130233(n)`), and for `1 ≤ k ≤ n`
`T(n,k) = F(i-1)^2 + 1 - (i-1) mod 2 + (n - F(i))·F(i-2) + (k-1)·F(i-1)`.
Conjecture of the entry: `Σ_{k=1..n} (-1)^k C(n-1,k-1) T(n,k) = 0` for `n > 2`, `(-1)^n` for
`n < 3`.  (The other conjecture of the entry, that `T` is a permutation of ℕ, is not treated.)

Proof: `T(n,k) = α + (k-1)β` is linear in `k`, and `Σ_j (-1)^j C(m,j) = Σ_j (-1)^j j C(m,j) = 0`
for `m ≥ 2`.
-/

open Finset

namespace A385590

/-- `i = A130233(n)`: the largest `i ≤ n + 2` with `F(i) ≤ n` (for `n ≥ 1` this is the `i > 1`
with `F(i) ≤ n < F(i+1)`). -/
def idx (n : ℕ) : ℕ := Nat.findGreatest (fun i => Nat.fib i ≤ n) (n + 2)

/-- The entry. -/
def T (n k : ℕ) : ℤ :=
  let i := idx n
  (Nat.fib (i - 1) : ℤ) ^ 2 + 1 - ((i - 1) % 2 : ℕ) + ((n : ℤ) - Nat.fib i) * Nat.fib (i - 2) +
    ((k : ℤ) - 1) * Nat.fib (i - 1)

theorem alt_sum (m : ℕ) (hm : 1 ≤ m) : ∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * m.choose j = 0 := by
  have := Int.alternating_sum_range_choose (n := m)
  rw [if_neg (by omega)] at this
  exact this

theorem alt_sum_mul (m : ℕ) (hm : 2 ≤ m) :
    ∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * (j * m.choose j) = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  have key : ∀ j, ((j + 1 : ℕ) : ℤ) * ((m' + 1).choose (j + 1) : ℕ) = (m' + 1 : ℤ) * (m'.choose j : ℕ) := by
    intro j
    have := Nat.add_one_mul_choose_eq m' j
    exact_mod_cast (by rw [mul_comm]; exact this.symm : (j + 1) * (m' + 1).choose (j + 1) = (m' + 1) * m'.choose j)
  rw [sum_congr rfl (fun j _ => by rw [key j])]
  have h := alt_sum m' (by omega)
  calc ∑ j ∈ range (m' + 1), (-1 : ℤ) ^ (j + 1) * ((m' + 1 : ℤ) * (m'.choose j : ℕ))
      = -(m' + 1 : ℤ) * ∑ j ∈ range (m' + 1), (-1 : ℤ) ^ j * m'.choose j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    _ = 0 := by rw [h, mul_zero]

/-- **Conjecture of A385590.** -/
theorem conj (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (-1 : ℤ) ^ k * ((n - 1).choose (k - 1) : ℕ) * T n k =
      if 2 < n then 0 else (-1) ^ n := by
  set α : ℤ := (Nat.fib (idx n - 1) : ℤ) ^ 2 + 1 - ((idx n - 1) % 2 : ℕ) +
    ((n : ℤ) - Nat.fib (idx n)) * Nat.fib (idx n - 2) with hα
  set β : ℤ := (Nat.fib (idx n - 1) : ℤ) with hβ
  have hT : ∀ k, T n k = α + ((k : ℤ) - 1) * β := fun k => by simp only [T, hα, hβ]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hre : ∑ k ∈ Icc 1 (m + 1), (-1 : ℤ) ^ k * ((m + 1 - 1).choose (k - 1) : ℕ) * T (m + 1) k =
      -(α * ∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * m.choose j) -
        β * ∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * (j * m.choose j) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, mul_sum, mul_sum, ← sum_neg_distrib,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [hT]
    simp only [Nat.add_sub_cancel, show 1 + j - 1 = j by omega, add_comm 1 j]
    push_cast
    ring
  rw [hre]
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m
    · have h1 : idx 1 = 2 := by decide
      simp [hα, hβ, h1]
    · have h2 : idx 2 = 3 := by decide
      simp [hα, hβ, h2, sum_range_succ]
  · rw [alt_sum m (by omega), alt_sum_mul m h, if_pos (by omega)]; ring

end A385590

#print axioms A385590.conj
