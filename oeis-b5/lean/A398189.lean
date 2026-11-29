import Mathlib

/-!
# OEIS A398189 (Luschny's conjecture on the 2-adic valuation of A398187)

A398187: T(n, k) = Σ_{j=0..n-k} ((n-k)! / j!) · n^j, 0 ≤ k ≤ n.
A398189(n, k) = v₂(T(n, k)).

Conjecture (P. Luschny, 2026), proved here:
* n even:                      v₂ T(n,k) = v₂((n-k)!)           (`even_case`)
* n odd, k = 0:                v₂ T(n,0) = 1                    (`odd_zero`)
* n odd, k odd:                v₂ T(n,k) = 0                    (`odd_odd`)
* n odd, k even, k ≢ 14 (16):  v₂ T(n,k) = v₂(k+2)              (`odd_even`)
Here v₂ is `multiplicity 2` (ℕ-valued; T(n,k) ≥ 1).
-/

open Finset Nat

namespace A398189

/-- A398187, the OEIS definition. -/
def T (n k : ℕ) : ℕ := ∑ j ∈ range (n - k + 1), (n - k)! / j ! * n ^ j

/-- The defining sum, written with descending factorials. -/
lemma sum_desc (n m : ℕ) : ∑ j ∈ range (m + 1), m ! / j ! * n ^ j =
    ∑ i ∈ range (m + 1), m.descFactorial i * n ^ (m - i) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.descFactorial_eq_div hi', show m + 1 - 1 - i = m - i by omega]

lemma T_pos (n k : ℕ) : 0 < T n k :=
  Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp [Nat.factorial_pos]⟩

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### The case `n` even -/

lemma term_dvd (n m j : ℕ) (hn : Even n) (hn0 : n ≠ 0) (hj : 1 ≤ j) (hjm : j ≤ m) :
    2 ^ (multiplicity 2 m ! + 1) ∣ m ! / j ! * n ^ j := by
  set q := m ! / j ! with hq
  have hqj : q * j ! = m ! := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hjm)
  have hq0 : q ≠ 0 := by
    intro h; rw [h, zero_mul] at hqj; exact (Nat.factorial_ne_zero m) hqj.symm
  have hmul : multiplicity 2 m ! = multiplicity 2 q + multiplicity 2 j ! := by
    rw [← hqj, Nat.multiplicity_mul hq0 (Nat.factorial_ne_zero j)]
  have hlt : multiplicity 2 j ! < j := multiplicity_factorial_lt_of_ne_zero 2 (by omega)
  have hn1 : 1 ≤ multiplicity 2 n := by
    rw [← pow_dvd_iff_le_multiplicity (by norm_num) hn0, pow_one]
    exact even_iff_two_dvd.mp hn
  rw [pow_dvd_iff_le_multiplicity (by norm_num) (mul_ne_zero hq0 (pow_ne_zero _ hn0)),
    Nat.multiplicity_mul hq0 (pow_ne_zero _ hn0), Nat.multiplicity_pow]
  nlinarith

/-- **n even**: `v₂ T(n,k) = v₂((n-k)!)`. -/
theorem even_case (n k : ℕ) (hn : Even n) :
    multiplicity 2 (T n k) = multiplicity 2 (n - k)! := by
  set m := n - k with hm
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp [T, hm]
  set v := multiplicity 2 m !
  have hT : T n k = (∑ j ∈ range m, m ! / (j + 1)! * n ^ (j + 1)) + m ! := by
    unfold T; rw [← hm, Finset.sum_range_succ']; simp
  have hR : 2 ^ (v + 1) ∣ ∑ j ∈ range m, m ! / (j + 1)! * n ^ (j + 1) :=
    Finset.dvd_sum fun j hj =>
      term_dvd n m (j + 1) hn hnpos.ne' (by omega) (by simpa using hj)
  have hv : 2 ^ v ∣ m ! := pow_multiplicity_dvd 2 m !
  have hnv : ¬ 2 ^ (v + 1) ∣ m ! := by
    rw [pow_dvd_iff_le_multiplicity (by norm_num) (Nat.factorial_ne_zero m)]; omega
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [hT]; exact dvd_add (dvd_trans (pow_dvd_pow 2 (by omega)) hR) hv
  · rw [hT]; exact fun h => hnv ((Nat.dvd_add_right hR).mp h)

/-! ### Truncation -/

lemma split_sum (n M K b : ℕ) :
    ∑ i ∈ range (K + b), M.descFactorial i * n ^ (M - i) =
      ∑ i ∈ range K, M.descFactorial i * n ^ (M - i) +
        ∑ x ∈ range b, M.descFactorial (K + x) * n ^ (M - (K + x)) :=
  Finset.sum_range_add _ K b

lemma tail_dvd (n M K b : ℕ) :
    K ! ∣ ∑ x ∈ range b, M.descFactorial (K + x) * n ^ (M - (K + x)) :=
  Finset.dvd_sum fun x _ => dvd_mul_of_dvd_left
    ((Nat.factorial_dvd_factorial (by omega)).trans (Nat.factorial_dvd_descFactorial M (K + x))) _

/-! ### The case `n` odd, `k` odd -/

/-- **n odd, k odd**: `T(n,k)` is odd. -/
theorem odd_odd (n k : ℕ) (hk : k ≤ n) (hn : Odd n) (hko : Odd k) :
    multiplicity 2 (T n k) = 0 := by
  apply multiplicity_eq_zero_of_not_dvd
  set m := n - k with hm
  have hme : Even m := by
    rcases hn with ⟨a, ha⟩; rcases hko with ⟨c, hc⟩; exact ⟨a - c, by omega⟩
  unfold T; rw [← hm, sum_desc]
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0]; simp
  obtain ⟨b, hb⟩ : ∃ b, m + 1 = 2 + b := ⟨m - 1, by omega⟩
  rw [hb, split_sum]
  intro h2
  have ht := tail_dvd n m 2 b
  rw [show (2 : ℕ)! = 2 by rfl] at ht
  have hh := (Nat.dvd_add_left ht).mp h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.descFactorial_zero,
    Nat.descFactorial_one, zero_add, one_mul, Nat.sub_zero] at hh
  have hodd : Odd (n ^ m) := hn.pow
  have heven : Even (m * n ^ (m - 1)) := hme.mul_right _
  have := (Nat.dvd_add_right (even_iff_two_dvd.mp heven)).mp (by simpa [add_comm] using hh)
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)

/-! ### The case `n` odd, `k` even: reduction modulo 16 -/

/-- `2^j ∣ x` read off in `ZMod 16` (for `j ≤ 4`). -/
lemma dvd_iff_zmod (x j : ℕ) (hj : j ≤ 4) :
    2 ^ j ∣ x ↔ (x : ZMod 16) * 2 ^ (4 - j) = 0 := by
  have h16 : 2 ^ j * 2 ^ (4 - j) = 16 := by
    rw [← pow_add, Nat.add_sub_cancel' hj]; norm_num
  have : (x : ZMod 16) * 2 ^ (4 - j) = ((x * 2 ^ (4 - j) : ℕ) : ZMod 16) := by push_cast; rfl
  rw [this, ZMod.natCast_eq_zero_iff, ← h16, Nat.mul_dvd_mul_iff_right (by positivity)]

/-- The polynomial governing `T` modulo 16 when `n - k = b + 5`. -/
def Q (n b : ℕ) : ℕ :=
  n ^ 5 + (b + 5) * n ^ 4 + (b + 5) * (b + 4) * n ^ 3 + (b + 5) * (b + 4) * (b + 3) * n ^ 2 +
    (b + 5) * (b + 4) * (b + 3) * (b + 2) * n + (b + 5) * (b + 4) * (b + 3) * (b + 2) * (b + 1)

def Qz (c d : ZMod 16) : ZMod 16 :=
  c ^ 5 + (d + 5) * c ^ 4 + (d + 5) * (d + 4) * c ^ 3 + (d + 5) * (d + 4) * (d + 3) * c ^ 2 +
    (d + 5) * (d + 4) * (d + 3) * (d + 2) * c + (d + 5) * (d + 4) * (d + 3) * (d + 2) * (d + 1)

lemma Q_cast (n b : ℕ) : (Q n b : ZMod 16) = Qz n b := by
  unfold Q Qz; push_cast; ring

lemma resid5 : ∀ c d : ZMod 16, c.val % 2 = 1 → d.val % 2 = 0 → ∀ j : Fin 3,
    ((c - d - 3) * 2 ^ (3 - j.val) = 0 ∧ (c - d - 3) * 2 ^ (2 - j.val) ≠ 0) →
    (Qz c d * 2 ^ (3 - j.val) = 0 ∧ Qz c d * 2 ^ (2 - j.val) ≠ 0) := by
  decide

lemma resid3 : ∀ c : ZMod 16, c.val % 2 = 1 → ∀ j : Fin 3,
    ((c - 1) * 2 ^ (3 - j.val) = 0 ∧ (c - 1) * 2 ^ (2 - j.val) ≠ 0) →
    ((c ^ 3 + 3 * c ^ 2 + 6 * c + 6) * 2 ^ (3 - j.val) = 0 ∧
      (c ^ 3 + 3 * c ^ 2 + 6 * c + 6) * 2 ^ (2 - j.val) ≠ 0) := by
  decide

/-- `T = n^b · Q + 720 R` when `n - k = b + 5`. -/
lemma T_five (n b : ℕ) : ∃ R, ∑ i ∈ range (b + 5 + 1), (b + 5).descFactorial i * n ^ (b + 5 - i) =
    n ^ b * Q n b + 720 * R := by
  rw [show b + 5 + 1 = 6 + b by ring, split_sum]
  obtain ⟨R, hR⟩ := tail_dvd n (b + 5) 6 b
  refine ⟨R, ?_⟩
  rw [hR, show (6 : ℕ)! = 720 by rfl]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Q]
  have e0 : b + 5 - 0 = b + 5 := rfl
  have e1 : b + 5 - 1 = b + 4 := rfl
  have e2 : b + 5 - 2 = b + 3 := rfl
  have e3 : b + 5 - 3 = b + 2 := rfl
  have e4 : b + 5 - 4 = b + 1 := rfl
  have e5 : b + 5 - 5 = b := by omega
  rw [e0, e1, e2, e3, e4, e5]
  ring

/-- The valuation of `T` from its residue: if `2^w ∣ x`, `¬ 2^(w+1) ∣ x` then `v₂ x = w`. -/
lemma mult_of (x w : ℕ) (h1 : 2 ^ w ∣ x) (h2 : ¬ 2 ^ (w + 1) ∣ x) : multiplicity 2 x = w :=
  multiplicity_eq_of_dvd_of_not_dvd h1 h2

/-- **n odd, k even, k ≢ 14 (mod 16)**: `v₂ T(n,k) = v₂(k+2)`. -/
theorem odd_even (n k : ℕ) (hk : k ≤ n) (hn : Odd n) (hke : Even k) (h14 : k % 16 ≠ 14) :
    multiplicity 2 (T n k) = multiplicity 2 (k + 2) := by
  set m := n - k with hm
  have hmo : Odd m := by
    rcases hn with ⟨a, ha⟩; rcases hke with ⟨c, hc⟩; exact ⟨a - c, by omega⟩
  set w := multiplicity 2 (k + 2) with hwdef
  have hk2 : k + 2 ≠ 0 := by omega
  have hw1 : 1 ≤ w := by
    rw [hwdef, ← pow_dvd_iff_le_multiplicity (by norm_num) hk2, pow_one]
    rcases hke with ⟨c, hc⟩; exact ⟨c + 1, by omega⟩
  have hw3 : w ≤ 3 := by
    by_contra h
    have : 2 ^ 4 ∣ k + 2 := (pow_dvd_iff_le_multiplicity (by norm_num) hk2).mpr (by omega)
    omega
  have hA : 2 ^ w ∣ k + 2 := pow_multiplicity_dvd 2 (k + 2)
  have hB : ¬ 2 ^ (w + 1) ∣ k + 2 := by
    rw [pow_dvd_iff_le_multiplicity (by norm_num) hk2]; omega
  rw [dvd_iff_zmod _ _ (by omega)] at hA
  rw [dvd_iff_zmod _ _ (by omega)] at hB
  have hc : ((n : ZMod 16)).val % 2 = 1 := by
    rw [ZMod.val_natCast]; rcases hn with ⟨a, ha⟩; omega
  set j : Fin 3 := ⟨w - 1, by omega⟩ with hj
  have ej1 : 3 - j.val = 4 - w := by simp [hj]; omega
  have ej2 : 2 - j.val = 4 - (w + 1) := by simp [hj]; omega
  have hTdef : T n k = ∑ i ∈ range (m + 1), m.descFactorial i * n ^ (m - i) := by
    unfold T; rw [← hm, sum_desc]
  apply mult_of
  · -- small cases and the general case
    rcases (show m = 1 ∨ m = 3 ∨ 5 ≤ m by rcases hmo with ⟨t, ht⟩; omega) with h1 | h3 | h5
    · have : T n k = k + 2 := by
        rw [hTdef, h1]; simp [Finset.sum_range_succ]; omega
      rw [this]; exact (dvd_iff_zmod _ _ (by omega)).mpr hA
    · have hT3 : T n k = n ^ 3 + 3 * n ^ 2 + 6 * n + 6 := by
        rw [hTdef, h3]; simp [Finset.sum_range_succ, Nat.descFactorial_succ]
      have hk2c : ((k + 2 : ℕ) : ZMod 16) = (n : ZMod 16) - 1 := by
        have : k + 2 + 1 = n := by omega
        rw [eq_sub_iff_add_eq, ← this]; push_cast; ring
      rw [hk2c] at hA hB
      have := resid3 (n : ZMod 16) hc j ⟨by rwa [ej1], by rwa [ej2]⟩
      rw [ej1] at this
      have hcast : ((n ^ 3 + 3 * n ^ 2 + 6 * n + 6 : ℕ) : ZMod 16) =
          (n : ZMod 16) ^ 3 + 3 * (n : ZMod 16) ^ 2 + 6 * (n : ZMod 16) + 6 := by push_cast; ring
      rw [hT3, dvd_iff_zmod _ _ (by omega), hcast]
      exact this.1
    · obtain ⟨b, hb⟩ : ∃ b, m = b + 5 := ⟨m - 5, by omega⟩
      have hbe : ((b : ZMod 16)).val % 2 = 0 := by
        rw [ZMod.val_natCast]; rcases hmo with ⟨t, ht⟩; omega
      obtain ⟨R, hR⟩ := T_five n b
      have hTR : T n k = n ^ b * Q n b + 720 * R := by rw [hTdef, hb, hR]
      have hk2c : ((k + 2 : ℕ) : ZMod 16) = (n : ZMod 16) - b - 3 := by
        have : k + 2 + b + 3 = n := by omega
        rw [sub_sub, eq_sub_iff_add_eq, ← this]; push_cast; ring
      rw [hk2c] at hA hB
      have := resid5 (n : ZMod 16) b hc hbe j ⟨by rwa [ej1], by rwa [ej2]⟩
      rw [ej1, ← Q_cast] at this
      have hQ : 2 ^ w ∣ Q n b := (dvd_iff_zmod _ _ (by omega)).mpr this.1
      rw [hTR]
      exact dvd_add (dvd_mul_of_dvd_right hQ _)
        (dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 2 (show w ≤ 4 by omega)) (show 2 ^ 4 ∣ 720 by norm_num)) _)
  · rcases (show m = 1 ∨ m = 3 ∨ 5 ≤ m by rcases hmo with ⟨t, ht⟩; omega) with h1 | h3 | h5
    · have : T n k = k + 2 := by
        rw [hTdef, h1]; simp [Finset.sum_range_succ]; omega
      rw [this]; exact fun h => hB ((dvd_iff_zmod _ _ (by omega)).mp h)
    · have hT3 : T n k = n ^ 3 + 3 * n ^ 2 + 6 * n + 6 := by
        rw [hTdef, h3]; simp [Finset.sum_range_succ, Nat.descFactorial_succ]
      have hk2c : ((k + 2 : ℕ) : ZMod 16) = (n : ZMod 16) - 1 := by
        have : k + 2 + 1 = n := by omega
        rw [eq_sub_iff_add_eq, ← this]; push_cast; ring
      rw [hk2c] at hA hB
      have := resid3 (n : ZMod 16) hc j ⟨by rwa [ej1], by rwa [ej2]⟩
      rw [ej2] at this
      have hcast : ((n ^ 3 + 3 * n ^ 2 + 6 * n + 6 : ℕ) : ZMod 16) =
          (n : ZMod 16) ^ 3 + 3 * (n : ZMod 16) ^ 2 + 6 * (n : ZMod 16) + 6 := by push_cast; ring
      rw [hT3, dvd_iff_zmod _ _ (by omega), hcast]
      exact this.2
    · obtain ⟨b, hb⟩ : ∃ b, m = b + 5 := ⟨m - 5, by omega⟩
      have hbe : ((b : ZMod 16)).val % 2 = 0 := by
        rw [ZMod.val_natCast]; rcases hmo with ⟨t, ht⟩; omega
      obtain ⟨R, hR⟩ := T_five n b
      have hTR : T n k = n ^ b * Q n b + 720 * R := by rw [hTdef, hb, hR]
      have hk2c : ((k + 2 : ℕ) : ZMod 16) = (n : ZMod 16) - b - 3 := by
        have : k + 2 + b + 3 = n := by omega
        rw [sub_sub, eq_sub_iff_add_eq, ← this]; push_cast; ring
      rw [hk2c] at hA hB
      have := resid5 (n : ZMod 16) b hc hbe j ⟨by rwa [ej1], by rwa [ej2]⟩
      rw [ej2, ← Q_cast] at this
      have hQ : ¬ 2 ^ (w + 1) ∣ Q n b := fun h => this.2 ((dvd_iff_zmod _ _ (by omega)).mp h)
      rw [hTR]
      intro h
      have h720 : 2 ^ (w + 1) ∣ 720 * R :=
        dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 2 (show w + 1 ≤ 4 by omega)) (show 2 ^ 4 ∣ 720 by norm_num)) _
      have h1 := (Nat.dvd_add_left h720).mp h
      have hcop : Nat.Coprime (2 ^ (w + 1)) (n ^ b) :=
        Nat.Coprime.pow _ _ (Nat.coprime_two_left.mpr hn)
      exact hQ (hcop.dvd_of_dvd_mul_left h1)

/-- **n odd, k = 0**: `v₂ T(n,0) = 1` (the case proved by Amdeberhan–Callan–Moll). -/
theorem odd_zero (n : ℕ) (hn : Odd n) : multiplicity 2 (T n 0) = 1 := by
  rw [odd_even n 0 (Nat.zero_le _) hn (by decide) (by norm_num)]
  exact Nat.multiplicity_self (by norm_num)

/-- **Luschny's conjecture (A398189)**, all four stated cases. -/
theorem oeis_A398189 (n k : ℕ) (hk : k ≤ n) :
    (Even n → multiplicity 2 (T n k) = multiplicity 2 (n - k)!) ∧
    (Odd n → k = 0 → multiplicity 2 (T n k) = 1) ∧
    (Odd n → Odd k → multiplicity 2 (T n k) = 0) ∧
    (Odd n → Even k → k % 16 ≠ 14 → multiplicity 2 (T n k) = multiplicity 2 (k + 2)) :=
  ⟨even_case n k, fun hn h0 => h0 ▸ odd_zero n hn, odd_odd n k hk,
    odd_even n k hk⟩

/-- Sanity check against the data of A398187 (row 4: 824, 142, 26, 5, 1). -/
example : (T 4 0, T 4 1, T 4 2, T 4 3, T 4 4) = (824, 142, 26, 5, 1) := by decide

end A398189

#print axioms A398189.oeis_A398189
