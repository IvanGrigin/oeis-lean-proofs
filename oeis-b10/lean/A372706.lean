import Mathlib

/-!
# OEIS A372706

`a(n) = Σ_{k=1..n} μ(n k)`.  Conjecture (J. Morken): `a(n) = μ(n) · A112399(n)`, where
`A112399(n) = Σ_{k ≤ n, gcd(k,n) = 1} μ(k)`.  The entry already states that the conjecture is
correct (P. Bala, Sep 22 2026); here we only formalize the (short) argument: `μ(nk) = μ(n)μ(k)`
for coprime `n, k`, and `μ(nk) = 0` otherwise since `nk` is then not squarefree.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace A372706

def a (n : ℕ) : ℤ := ∑ k ∈ Icc 1 n, μ (n * k)

def A112399 (n : ℕ) : ℤ := ∑ k ∈ (Icc 1 n).filter (fun k => Nat.Coprime k n), μ k

theorem moebius_mul (n k : ℕ) : μ (n * k) = if Nat.Coprime k n then μ n * μ k else 0 := by
  split_ifs with h
  · exact isMultiplicative_moebius.map_mul_of_coprime h.symm
  · apply moebius_eq_zero_of_not_squarefree
    rw [Nat.squarefree_mul_iff]
    exact fun h' => h h'.1.symm

/-- **Conjecture of A372706** (proved in the entry by P. Bala). -/
theorem conj (n : ℕ) : a n = μ n * A112399 n := by
  rw [a, A112399, mul_sum, sum_filter]
  exact sum_congr rfl (fun k _ => moebius_mul n k)

end A372706

#print axioms A372706.conj
