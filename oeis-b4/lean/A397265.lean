/-
OEIS A397265 (Fav 5.2, OEIS-B4 PROOFS.md, Theorem 1): a(n) + n! = A007808(n) for n ≥ 1.

Definitions as in the entries:
  r(m,0,0) = 1, r(m,0,k) = 0 for k ≥ 1, r(m,n,-1) = 0, and for n ≥ 1
  r(m,n,k) = Σ_{i=1}^{m-1} C(n,i) r(m,n-i,k) + Σ_{i=m}^{n} C(n,i) r(m,n-i,k-1);
  a(n) = r(2,n,1);
  A007808: c(1) = 1, c(k+1) = (k+1)·c(k) + c(1) + … + c(k).
In `r` below, for n+1 the summation index is i = j+1 with j : Fin (n+1) (so 1 ≤ i ≤ n+1);
the term goes to the first sum when i ≤ m-1 and to the second when i ≥ m; the value
r(m,·,-1) = 0 is the `k = 0` branch. Terms with i > n of the entry's first sum have
C(n,i) = 0 and are omitted. `c 0 = 0` is an unused placeholder (A007808 starts at 1).

Main result: `oeis_A397265 : ∀ n ≥ 1, a n + n ! = c n`.
-/
import Mathlib

open Finset
open scoped Nat

namespace A397265

def r (m : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => ∑ j : Fin (n + 1), (n + 1).choose (j + 1) *
      (if j.val + 1 ≤ m - 1 then r m (n - j) k
       else if k = 0 then 0 else r m (n - j) (k - 1))
termination_by n => n
decreasing_by all_goals omega

def a (n : ℕ) : ℕ := r 2 n 1

def c : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => (k + 2) * c (k + 1) + ∑ i : Fin (k + 1), c (i + 1)
decreasing_by all_goals omega

theorem r_succ (m n k : ℕ) : r m (n + 1) k = ∑ j : Fin (n + 1), (n + 1).choose (j + 1) *
      (if j.val + 1 ≤ m - 1 then r m (n - j) k
       else if k = 0 then 0 else r m (n - j) (k - 1)) := by
  rw [r]

theorem r2_zero (n : ℕ) : r 2 n 0 = n ! := by
  induction n with
  | zero => simp [r]
  | succ n ih =>
    rw [r_succ, Fin.sum_univ_succ]
    simp [ih, Nat.factorial_succ]

/-- g(n) = Σ_{s=2}^{n+1} C(n+1,s)(n+1-s)!, written with s = j+2. -/
def g (n : ℕ) : ℕ := ∑ j ∈ range n, (n + 1).choose (j + 2) * (n - (j + 1))!

theorem a_succ (n : ℕ) : a (n + 1) = (n + 1) * a n + g n := by
  unfold a g
  rw [r_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.choose_one_right]
  simp [r2_zero, Fin.sum_univ_eq_sum_range (fun j => (n + 1).choose (j + 1 + 1) * (n - (j + 1))!)]

theorem choose_fact (N s : ℕ) (h : s ≤ N) :
    (N + 1).choose s * (N + 1 - s)! = (N + 1) * (N.choose s * (N - s)!) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos s)
  have h1 := Nat.choose_mul_factorial_mul_factorial (show s ≤ N + 1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial h
  calc (N + 1).choose s * (N + 1 - s)! * s ! = (N + 1).choose s * s ! * (N + 1 - s)! := by ring
    _ = (N + 1)! := h1
    _ = (N + 1) * N ! := Nat.factorial_succ N
    _ = (N + 1) * (N.choose s * s ! * (N - s)!) := by rw [h2]
    _ = (N + 1) * (N.choose s * (N - s)!) * s ! := by ring

theorem g_succ (n : ℕ) : g (n + 1) = (n + 2) * g n + 1 := by
  unfold g
  rw [sum_range_succ, mul_sum]
  have hlast : (n + 1 + 1).choose (n + 2) * (n + 1 - (n + 1))! = 1 := by simp
  rw [hlast]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' : j < n := mem_range.mp hj
  have := choose_fact (n + 1) (j + 2) (by omega)
  have e1 : n + 1 - (j + 1) = n + 1 + 1 - (j + 2) := by omega
  have e2 : n - (j + 1) = n + 1 - (j + 2) := by omega
  rw [e1, e2, this]

theorem A_closed (n : ℕ) : a (n + 1) + (n + 1)! = (n + 1) * g n + 1 := by
  induction n with
  | zero => simp [a_succ, a, g, r]
  | succ n ih =>
    calc a (n + 2) + (n + 2)! = (n + 2) * (a (n + 1) + (n + 1)!) + g (n + 1) := by
          rw [a_succ, Nat.factorial_succ (n + 1)]; ring
      _ = (n + 1 + 1) * g (n + 1) + 1 := by rw [ih, g_succ]; ring

theorem g_sum (n : ℕ) : g n = ∑ i ∈ range n, (a (i + 1) + (i + 1)!) := by
  induction n with
  | zero => simp [g]
  | succ n ih =>
    rw [sum_range_succ, ← ih, A_closed, g_succ]; ring

theorem main (n : ℕ) : a (n + 1) + (n + 1)! = c (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | k
    · simp [a, r, c]
    · have hs : (∑ i : Fin (k + 1), c (i + 1)) = g (k + 1) := by
        rw [g_sum, Fin.sum_univ_eq_sum_range (fun i => c (i + 1))]
        apply sum_congr rfl
        intro i hi
        exact (ih i (by simp at hi; omega)).symm
      rw [show k + 1 + 1 = k + 2 from rfl, c, hs, a_succ (k + 1), Nat.factorial_succ (k + 1),
        ← ih k (by omega)]
      ring

/-- OEIS A397265: a(n) = A007808(n) − n!, i.e. a(n) + n! = c(n), for all n ≥ 1. -/
theorem oeis_A397265 (n : ℕ) (hn : 1 ≤ n) : a n + n ! = c n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact main m

end A397265

#print axioms A397265.oeis_A397265
