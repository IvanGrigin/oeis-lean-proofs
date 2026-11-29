import Mathlib

/-!
# OEIS A394431

`a(n)` = the smallest base `b`, `1 < b < n`, for which the sum of the digits of `n` in base `b`
is the largest; `a(1) = a(2) = 1`.  Conjecture (Sean A. Irvine): `a(n) = ceiling((n+1)/2)` for
`n > 8`.

Proof: for `n/2 < b < n` the digits are `(1, n-b)`, so the sum is `n - b + 1`, largest at
`b₀ = ⌊n/2⌋ + 1` with value `⌈n/2⌉`.  For `2 ≤ b ≤ n/2` write `n = q b + r`; then
`s_b(n) = r + s_b(q) ≤ r + q`, and `2(q + r) < n` for `b ≥ 4`, or `b = 3, n ≥ 9`; for `b = 2`,
`s_2(q) ≤ q - 1` since `q ≥ 2`.
-/

open Finset

namespace A394431

/-- Sum of the digits of `n` in base `b`. -/
def ds (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- The entry. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : n ≤ 2 then 1 else
    ((Ioo 1 n).filter (fun b => ds b n = (Ioo 1 n).sup (ds · n))).min'
      (by
        obtain ⟨b, hb, hbm⟩ := exists_mem_eq_sup (Ioo 1 n) ⟨2, by simp; omega⟩ (ds · n)
        exact ⟨b, mem_filter.2 ⟨hb, hbm.symm⟩⟩)

theorem ds_step {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) : ds b n = n % b + ds b (n / b) := by
  rw [ds, Nat.digits_def' (by omega) hn, List.sum_cons]; rfl

theorem ds_le (b n : ℕ) : ds b n ≤ n := Nat.digit_sum_le b n

theorem ds_two {q : ℕ} (hq : 2 ≤ q) : ds 2 q + 1 ≤ q := by
  rw [ds_step le_rfl (by omega)]
  have := ds_le 2 (q / 2)
  omega

theorem ds_big {b n : ℕ} (h1 : n < 2 * b) (h2 : b < n) : ds b n = n - b + 1 := by
  rw [ds_step (by omega) (by omega)]
  have hq : n / b = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hr : n % b = n - b := by
    have := Nat.div_add_mod n b; rw [hq] at this; omega
  have h1 : ds b 1 = 1 := by rw [ds, Nat.digits_of_lt b 1 one_ne_zero (by omega)]; simp
  rw [hq, hr, h1]

theorem ds_small {b n : ℕ} (hn : 8 < n) (h1 : 2 ≤ b) (h2 : 2 * b ≤ n) : ds b n + n / 2 < n := by
  rw [ds_step h1 (by omega)]
  set q := n / b with hq
  set r := n % b with hr
  have hn' : b * q + r = n := Nat.div_add_mod n b
  have hrb : r < b := Nat.mod_lt n (by omega)
  have hq2 : 2 ≤ q := by rw [hq, Nat.le_div_iff_mul_le (by omega)]; omega
  have hdq := ds_le b q
  rcases (show b = 2 ∨ b = 3 ∨ 4 ≤ b by omega) with rfl | rfl | hb4
  · have := ds_two hq2; omega
  · have hq3 : 3 ≤ q := by rw [hq, Nat.le_div_iff_mul_le (by omega)]; omega
    omega
  · have : 2 * (q + r) < n := by nlinarith
    omega

/-- **Conjecture of A394431.** -/
theorem a_eq (n : ℕ) (hn : 8 < n) : a n = (n + 2) / 2 := by
  have hb0 : n / 2 + 1 ∈ Ioo 1 n := by simp; omega
  have hmax : ∀ b ∈ Ioo 1 n, b ≠ n / 2 + 1 → ds b n < ds (n / 2 + 1) n := by
    intro b hb hne
    simp only [mem_Ioo] at hb
    rw [ds_big (b := n / 2 + 1) (by omega) (by omega)]
    rcases Nat.lt_or_ge (2 * b) (n + 1) with h | h
    · have := ds_small hn (by omega) (show 2 * b ≤ n by omega); omega
    · rw [ds_big (by omega) (by omega)]; omega
  have hsup : (Ioo 1 n).sup (ds · n) = ds (n / 2 + 1) n := by
    apply le_antisymm
    · apply Finset.sup_le
      intro b hb
      by_cases h : b = n / 2 + 1
      · rw [h]
      · exact (hmax b hb h).le
    · exact le_sup (f := (ds · n)) hb0
  have hfil : (Ioo 1 n).filter (fun b => ds b n = (Ioo 1 n).sup (ds · n)) = {n / 2 + 1} := by
    ext b
    simp only [mem_filter, mem_singleton, hsup]
    constructor
    · rintro ⟨hb, he⟩
      by_contra hne; have := hmax b hb hne; omega
    · rintro rfl; exact ⟨hb0, rfl⟩
  rw [a, dif_neg (by omega)]
  simp only [hfil, min'_singleton]
  omega


end A394431

#print axioms A394431.a_eq
