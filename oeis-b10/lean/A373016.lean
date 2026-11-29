import Mathlib

/-!
# OEIS A373016 (C. H. R. Dequatre, 2024)

a(n) = least positive integer k such that 3n² + 2n + k is a square.
Comment of the entry: "It appears that [the fixed points] are the positive terms of A007654", where
A007654 = numbers k such that the standard deviation of 1, …, k is an integer.
Proved here (`oeis_A373016_fixed`): for k ≥ 1, a(k) = k iff k is in A007654.

Definition of A007654 used: the sample standard deviation of 1, …, k is an integer, i.e. the sample
variance Σ_{i=1..k} (i − (k+1)/2)² / (k − 1) is the square of a natural number; k = 1 is excluded
(the sample standard deviation of a single value is undefined, and 1 is not a term of A007654).
-/

open Finset

namespace A373016

lemma exists_sq (n : ℕ) : ∃ k, 0 < k ∧ IsSquare (3 * n ^ 2 + 2 * n + k) := by
  have hlt : 3 * n ^ 2 + 2 * n < (3 * n ^ 2 + 2 * n + 1) * (3 * n ^ 2 + 2 * n + 1) := by nlinarith
  refine ⟨(3 * n ^ 2 + 2 * n + 1) * (3 * n ^ 2 + 2 * n + 1) - (3 * n ^ 2 + 2 * n),
    Nat.sub_pos_of_lt hlt, 3 * n ^ 2 + 2 * n + 1, ?_⟩
  exact Nat.add_sub_cancel' hlt.le

open Classical in
/-- A373016. -/
noncomputable def a (n : ℕ) : ℕ := Nat.find (exists_sq n)

/-- Sample variance of 1, …, k. -/
noncomputable def var (k : ℕ) : ℚ :=
  (∑ i ∈ Icc 1 k, ((i : ℚ) - ((k : ℚ) + 1) / 2) ^ 2) / ((k : ℚ) - 1)

/-- A007654 membership: the sample standard deviation of 1, …, k is an integer (k ≠ 1). -/
def isA007654 (k : ℕ) : Prop := k ≠ 1 ∧ ∃ m : ℕ, var k = (m : ℚ) ^ 2

lemma sum_sq (k : ℕ) (x : ℚ) :
    ∑ i ∈ Icc 1 k, ((i : ℚ) - x) ^ 2 =
      (k : ℚ) * (k + 1) * (2 * k + 1) / 6 - x * k * (k + 1) + k * x ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

lemma var_eq (k : ℕ) (hk : 2 ≤ k) : var k = (k : ℚ) * (k + 1) / 12 := by
  unfold var
  rw [sum_sq]
  have : (k : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  field_simp
  ring

/-- `a(k) = k` iff `3k² + 3k` is a square (for `k ≥ 1`). -/
lemma fixed_iff (k : ℕ) (hk : 1 ≤ k) : a k = k ↔ IsSquare (3 * k ^ 2 + 3 * k) := by
  classical
  constructor
  · intro h
    have := Nat.find_spec (exists_sq k)
    rw [show Nat.find (exists_sq k) = a k from rfl, h] at this
    convert this.2 using 1; ring
  · rintro ⟨y, hy⟩
    unfold a
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega, ⟨y, by rw [← hy]; ring⟩⟩, ?_⟩
    rintro j hj ⟨hj0, ⟨z, hz⟩⟩
    -- (y-1)² ≤ 3k² + 2k < 3k² + 2k + j < y²
    have hy1 : 1 ≤ y := by nlinarith
    have h2y : k + 1 ≤ 2 * y := by nlinarith
    have hlow : (y - 1) * (y - 1) < z * z := by
      have : (y - 1) * (y - 1) + 2 * y = y * y + 1 := by
        rcases y with _ | y
        · omega
        · simp only [Nat.add_sub_cancel]; ring
      nlinarith
    have hup : z * z < y * y := by nlinarith
    have h1 : y - 1 < z := by nlinarith [Nat.mul_self_lt_mul_self_iff.mp hlow]
    have h2 : z < y := Nat.mul_self_lt_mul_self_iff.mp hup
    omega

/-- `3k² + 3k` is a square iff `k(k+1)/12` is the square of a natural number. -/
lemma sq_iff (k : ℕ) : IsSquare (3 * k ^ 2 + 3 * k) ↔ ∃ m : ℕ, (k : ℚ) * (k + 1) / 12 = (m : ℚ) ^ 2 := by
  constructor
  · rintro ⟨y, hy⟩
    have h3 : 3 ∣ y := by
      have : 3 ∣ y * y := ⟨k ^ 2 + k, by rw [← hy]; ring⟩
      exact (Nat.Prime.dvd_mul Nat.prime_three).mp this |>.elim id id
    obtain ⟨z, rfl⟩ := h3
    have hz : k * (k + 1) = 3 * (z * z) := by nlinarith
    have h2 : 2 ∣ z := by
      have hev : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
      rw [hz] at hev
      have : 2 ∣ z * z := by
        rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hev with h | h
        · omega
        · exact h
      exact (Nat.Prime.dvd_mul Nat.prime_two).mp this |>.elim id id
    obtain ⟨w, rfl⟩ := h2
    refine ⟨w, ?_⟩
    have : (k : ℚ) * (k + 1) = 12 * (w : ℚ) ^ 2 := by exact_mod_cast (by nlinarith : k * (k + 1) = 12 * w ^ 2)
    rw [this]; ring
  · rintro ⟨m, hm⟩
    have h : (k : ℚ) * (k + 1) = 12 * (m : ℚ) ^ 2 := by linear_combination 12 * hm
    have h' : k * (k + 1) = 12 * m ^ 2 := by exact_mod_cast h
    exact ⟨6 * m, by nlinarith⟩

/-- **A373016**: for `k ≥ 1`, `a(k) = k` iff `k` is a term of A007654. -/
theorem oeis_A373016_fixed (k : ℕ) (hk : 1 ≤ k) : a k = k ↔ isA007654 k := by
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · constructor
    · intro h
      exfalso
      obtain ⟨r, hr⟩ := (fixed_iff 1 le_rfl).mp h
      have : r ≤ 3 := by nlinarith
      interval_cases r <;> omega
    · intro h; exact absurd rfl h.1
  · rw [fixed_iff k hk, sq_iff, isA007654, var_eq k hk2]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

end A373016

#print axioms A373016.oeis_A373016_fixed
