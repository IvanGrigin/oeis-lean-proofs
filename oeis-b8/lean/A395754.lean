import Mathlib

/-!
# OEIS A395754 and A395721

`m = A005117(n)` (the `n`-th squarefree number, offset 1, i.e. `Nat.nth Squarefree (n - 1)`).
* A395754(n) = number of `k < m^2` (`k ≥ 1`, as in the data: `a(1) = 0`) with `rad k ∣ m` and
  `rad (k+1) ∣ m`;
* A395721(n) = the largest such `k`, or `-1` if there is none.

Conjectures of the entries: for odd `A005117(n)`, A395754(n) = 0 and A395721(n) = -1.
Proof: one of `k`, `k+1` is even, so its radical is even and cannot divide the odd `m`.
-/

open Finset

namespace A395754

def rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

/-- `A005117(n)`, offset 1. -/
noncomputable def sqf (n : ℕ) : ℕ := Nat.nth Squarefree (n - 1)

/-- The set of `k` counted by A395754 / maximized by A395721. -/
noncomputable def S (n : ℕ) : Finset ℕ :=
  (Ico 1 (sqf n ^ 2)).filter (fun k => rad k ∣ sqf n ∧ rad (k + 1) ∣ sqf n)

/-- A395754. -/
noncomputable def a (n : ℕ) : ℕ := (S n).card

open Classical in
/-- A395721. -/
noncomputable def b (n : ℕ) : ℤ := if h : (S n).Nonempty then ((S n).max' h : ℤ) else -1

theorem two_dvd_rad {k : ℕ} (hk : k ≠ 0) (he : Even k) : 2 ∣ rad k := by
  apply Finset.dvd_prod_of_mem; rw [Nat.mem_primeFactors]
  exact ⟨Nat.prime_two, even_iff_two_dvd.1 he, hk⟩

theorem S_empty {n : ℕ} (ho : Odd (sqf n)) : S n = ∅ := by
  rw [S, Finset.filter_eq_empty_iff]
  intro k hk ⟨h1, h2⟩
  simp only [mem_Ico] at hk
  have hodd : ¬ 2 ∣ sqf n := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 ho
  rcases Nat.even_or_odd k with he | hk'
  · exact hodd ((two_dvd_rad (by omega) he).trans h1)
  · exact hodd ((two_dvd_rad (by omega) hk'.add_one).trans h2)

/-- **Conjecture of A395754.** -/
theorem a_odd {n : ℕ} (ho : Odd (sqf n)) : a n = 0 := by
  rw [a, S_empty ho, card_empty]

/-- **Conjecture of A395721.** -/
theorem b_odd {n : ℕ} (ho : Odd (sqf n)) : b n = -1 := by
  classical
  rw [b, dif_neg]
  rw [S_empty ho]; exact Finset.not_nonempty_empty

end A395754

#print axioms A395754.a_odd
#print axioms A395754.b_odd
