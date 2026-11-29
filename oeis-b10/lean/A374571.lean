import Mathlib

/-!
# OEIS A374571 (P. D. Hanna, 2024)

Expansion of the g.f. A(x) satisfying A(x) = A(x²) − x·A(x²)², a(0) = 1.
Conjecture of the entry, proved here (`oeis_A374571_parity`): for n > 0, a(n) is odd iff n is a
Fibbinary number (A003714: the binary expansion of n has no two adjacent 1's).

Definition: by the coefficient recursion given in the entry (S. Manyama):
a(0) = 1, a(2n) = a(n), a(2n+1) = −Σ_{k=0..n} a(k)·a(n−k).  `gf_eq` checks that its g.f.
satisfies the defining functional equation A(x) = A(x²) − x·A(x²)².
-/

open Finset PowerSeries

namespace A374571

/-- A374571 via the coefficient recursion of the entry. -/
def a : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    if (n + 1) % 2 = 0 then a ((n + 1) / 2)
    else -(∑ k : Fin (n / 2 + 1), a k.val * a (n / 2 - k.val))
decreasing_by
  all_goals omega

lemma a_zero : a 0 = 1 := by rw [a]

lemma a_even (m : ℕ) (hm : 0 < m) : a (2 * m) = a m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, a, if_pos (by omega),
    show (2 * n + 1 + 1) / 2 = n + 1 by omega]

lemma a_odd (m : ℕ) : a (2 * m + 1) = -(∑ k ∈ range (m + 1), a k * a (m - k)) := by
  rw [show 2 * m + 1 = (2 * m) + 1 by ring, a, if_neg (by omega),
    show 2 * m / 2 = m by omega]
  congr 1
  exact (Finset.sum_range (fun k => a k * a (m - k))).symm

/-! ### The functional equation -/

/-- The g.f. of `a` satisfies `A(x) = A(x²) − x·A(x²)²`. -/
theorem gf_eq :
    PowerSeries.mk a = expand 2 (by norm_num) (PowerSeries.mk a) -
      X * (expand 2 (by norm_num) (PowerSeries.mk a)) ^ 2 := by
  ext n
  rw [map_sub, sq, ← map_mul]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [coeff_mk, coeff_expand, if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by norm_num)]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [show 2 * m = (2 * m - 1) + 1 by omega, coeff_succ_X_mul, coeff_expand, if_neg (by omega),
        sub_zero, show 2 * m - 1 + 1 = 2 * m by omega, coeff_mk, a_even m hm]
  · rw [coeff_mk, coeff_expand, if_neg (by omega), coeff_succ_X_mul, coeff_expand,
      if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by norm_num), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, a_odd]
    simp

/-! ### Parity -/

/-- The symmetric convolution is congruent mod 2 to its middle term. -/
lemma conv_mod_two (f : ℕ → ℤ) (m : ℕ) :
    ((∑ k ∈ range (m + 1), f k * f (m - k) : ℤ) : ZMod 2) =
      if m % 2 = 0 then ((f (m / 2) : ℤ) : ZMod 2) else 0 := by
  push_cast
  -- pair k with m - k
  have hsym : ∑ k ∈ range (m + 1), ((f k : ZMod 2) * (f (m - k) : ZMod 2)) =
      ∑ k ∈ (range (m + 1)).filter (fun k => 2 * k = m), ((f k : ZMod 2) * (f (m - k) : ZMod 2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (range (m + 1)) (fun k => 2 * k = m)]
    rw [add_eq_left]
    -- the off-diagonal terms cancel in pairs
    refine Finset.sum_involution (fun k _ => m - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
      rw [show m - (m - k) = k by omega, mul_comm, ← two_mul]
      exact mul_eq_zero_of_left (by decide) _
    · intro k hk _ h
      have hk' := (mem_filter.mp hk).2
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
      exact hk' (by omega)
    · intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
      have hk' := (mem_filter.mp hk).2
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
    · intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
      omega
  rw [hsym]
  split_ifs with h
  · have : (range (m + 1)).filter (fun k => 2 * k = m) = {m / 2} := by
      ext k; simp only [mem_filter, mem_range, mem_singleton]; omega
    rw [this, sum_singleton, show m - m / 2 = m / 2 by omega]
    have hz : ∀ z : ZMod 2, z * z = z := by decide
    exact hz _
  · have : (range (m + 1)).filter (fun k => 2 * k = m) = ∅ := by
      ext k; simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]; omega
    rw [this, sum_empty]

/-- A003714: no two adjacent 1's in the binary expansion. -/
def fibb (n : ℕ) : Prop := List.IsChain (fun x y => ¬ (x = 1 ∧ y = 1)) (Nat.digits 2 n)

lemma fibb_double (m : ℕ) (hm : 0 < m) : fibb (2 * m) ↔ fibb m := by
  unfold fibb
  rw [Nat.digits_def' (by norm_num) (by omega), show 2 * m % 2 = 0 by omega,
    show 2 * m / 2 = m by omega, List.isChain_cons]
  simp

lemma fibb_odd (m : ℕ) : fibb (2 * m + 1) ↔ (m % 2 = 0 ∧ fibb m) := by
  unfold fibb
  rw [Nat.digits_def' (by norm_num) (by omega), show (2 * m + 1) % 2 = 1 by omega,
    show (2 * m + 1) / 2 = m by omega, List.isChain_cons]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hd := Nat.digits_def' (b := 2) (by norm_num) hm
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [hd] at h1
      have := h1 (m % 2) (by simp)
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨fun y hy => ?_, h2⟩
      rw [hd] at hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      omega

/-- Parity of `a`, for all `n` (including `n = 0`). -/
lemma parity_all (n : ℕ) : (a n % 2 = 1 ∨ a n % 2 = -1) ↔ fibb n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hodd : ∀ z : ℤ, (z % 2 = 1 ∨ z % 2 = -1) ↔ ((z : ZMod 2) = 1) := by
    intro z
    rw [ZMod.intCast_eq_one_iff_odd, Int.odd_iff]
    omega
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [a_zero, fibb]
    · rw [a_even m hm, fibb_double m hm]; exact ih m (by omega)
  · rw [hodd, a_odd, Int.cast_neg, conv_mod_two, fibb_odd]
    split_ifs with h
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
      have hneg : ∀ z : ZMod 2, -z = z := by decide
      rw [show 2 * j / 2 = j by omega, hneg]
      have := (hodd (a j)).symm.trans (ih j (by omega))
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [a_zero, fibb]
      · rw [fibb_double j hj]; simp only [true_and, Nat.mul_mod_right]; exact this
    · simp [h]

/-- **A374571**: for `n > 0`, `a(n)` is odd iff `n` is a Fibbinary number (A003714). -/
theorem oeis_A374571_parity (n : ℕ) (hn : 0 < n) : Odd (a n) ↔ fibb n := by
  rw [← parity_all n, Int.odd_iff]; omega

end A374571

#print axioms A374571.oeis_A374571_parity
#print axioms A374571.gf_eq
