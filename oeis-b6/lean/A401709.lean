import Mathlib

/-!
# OEIS A401709

a(n) = σ(n)/d, where d is the largest divisor of σ(n) relatively prime with n (A. Karttunen, 2026).
The entry notes: "Apparently, A306682(n) | a(n), for all n", where
A306682(n) = gcd(σ(n), pod(n)) and pod(n) is the product of the divisors of n.
Proved here: `oeis_A401709_dvd`.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace A401709

/-- The largest divisor of `σ(n)` coprime with `n` (A401375). -/
def d (n : ℕ) : ℕ := ((σ 1 n).divisors.filter (fun e => Nat.Coprime e n)).sup id

/-- A401709. -/
def a (n : ℕ) : ℕ := σ 1 n / d n

/-- A306682: gcd(σ(n), pod(n)). -/
def A306682 (n : ℕ) : ℕ := Nat.gcd (σ 1 n) (∏ e ∈ n.divisors, e)

lemma sigma_pos (n : ℕ) (hn : 0 < n) : 0 < σ 1 n := by
  rw [sigma_one_apply]
  exact Finset.sum_pos (fun e he => Nat.pos_of_mem_divisors he) ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

/-- **A401709**: `A306682(n) ∣ a(n)` for every `n ≥ 1`. -/
theorem oeis_A401709_dvd (n : ℕ) (hn : 0 < n) : A306682 n ∣ a n := by
  have hs := sigma_pos n hn
  have hne : ((σ 1 n).divisors.filter (fun e => Nat.Coprime e n)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hs.ne', Nat.coprime_one_left n⟩⟩
  obtain ⟨e, he, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  obtain ⟨hed, hec⟩ := Finset.mem_filter.mp he
  have hdd : d n = e := by rw [d, hsup]; rfl
  have heσ : e ∣ σ 1 n := Nat.dvd_of_mem_divisors hed
  -- e is coprime to pod(n), hence to the gcd
  have hPc : Nat.Coprime e (∏ f ∈ n.divisors, f) :=
    Nat.Coprime.prod_right fun f hf => Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hf) hec
  have hgc : Nat.Coprime (A306682 n) e :=
    (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right _ _) hPc).symm
  have hgσ : A306682 n ∣ σ 1 n := Nat.gcd_dvd_left _ _
  have hmul : A306682 n * e ∣ σ 1 n := hgc.mul_dvd_of_dvd_of_dvd hgσ heσ
  rw [a, hdd]
  exact (Nat.dvd_div_iff_mul_dvd heσ).mpr (by rwa [mul_comm] at hmul)

/-- Sanity check against the data: a(6) = 12, A306682(6) = gcd(12, 36) = 12. -/
example : A306682 6 = 12 := by decide

end A401709

#print axioms A401709.oeis_A401709_dvd
