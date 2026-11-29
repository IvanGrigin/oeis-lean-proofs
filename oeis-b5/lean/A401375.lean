import Mathlib

/-!
# OEIS A401375

a(n) = largest divisor of σ(n) coprime with n (A. Karttunen, 2026).
The entry notes: "Also, apparently, a(n) | A244669(n)", where A244669(n) is the
denominator of (product of divisors of n) / σ(n).  Proved here (`oeis_A401375_dvd`).
In fact every divisor of σ(n) coprime with n divides A244669(n) (`dvd_A244669`).
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace A401375

/-- A401375: the largest divisor of `σ(n)` coprime with `n`. -/
def a (n : ℕ) : ℕ := ((σ 1 n).divisors.filter (fun d => Nat.Coprime d n)).sup id

/-- A244669: denominator of (product of divisors of `n`) / `σ(n)`. -/
def A244669 (n : ℕ) : ℕ := ((∏ d ∈ n.divisors, (d : ℚ)) / (σ 1 n : ℚ)).den

lemma sigma_pos (n : ℕ) (hn : 0 < n) : 0 < σ 1 n := by
  rw [sigma_one_apply]
  exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd) ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

/-- Any divisor of `σ(n)` that is coprime with `n` divides A244669(n). -/
theorem dvd_A244669 (n d : ℕ) (hn : 0 < n) (hd : d ∣ σ 1 n) (hc : Nat.Coprime d n) :
    d ∣ A244669 n := by
  set s := σ 1 n with hs
  set P : ℕ := ∏ e ∈ n.divisors, e with hP
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (sigma_pos n hn).ne'
  have hPc : Nat.Coprime d P :=
    Nat.Coprime.prod_right fun e he => Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors he) hc
  set q : ℚ := (P : ℚ) / s with hq
  have hq' : q = (∏ e ∈ n.divisors, (e : ℚ)) / (s : ℚ) := by rw [hq, hP]; push_cast; rfl
  have key : ((P : ℤ) * q.den : ℚ) = (q.num * s : ℚ) := by
    have h := Rat.mul_den_eq_num q
    rw [← h, hq]; field_simp; push_cast; ring
  have keyZ : (P : ℤ) * q.den = q.num * s := by exact_mod_cast key
  have h1 : (d : ℤ) ∣ (P : ℤ) * q.den := by
    rw [keyZ]; exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hd) _
  have hcop : IsCoprime (d : ℤ) (P : ℤ) := Nat.isCoprime_iff_coprime.mpr hPc
  have h2 : (d : ℤ) ∣ (q.den : ℤ) := hcop.dvd_of_dvd_mul_left h1
  unfold A244669
  rw [← hs, ← hq']
  exact Int.natCast_dvd_natCast.mp h2

/-- **A401375**: `a(n) ∣ A244669(n)` for every `n ≥ 1`. -/
theorem oeis_A401375_dvd (n : ℕ) (hn : 0 < n) : a n ∣ A244669 n := by
  have hne : ((σ 1 n).divisors.filter (fun d => Nat.Coprime d n)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (sigma_pos n hn).ne', Nat.coprime_one_left n⟩⟩
  obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [a, hsup]
  obtain ⟨hdd, hdc⟩ := Finset.mem_filter.mp hd
  exact dvd_A244669 n d hn (Nat.dvd_of_mem_divisors hdd) hdc

end A401375

#print axioms A401375.oeis_A401375_dvd
