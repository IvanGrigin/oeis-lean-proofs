import Mathlib

/-!
# OEIS A399232

a(n) = Σ_{k=1..4n+2} (k^(4n+1) mod (2n+1)).

Comments of the entry (R. Ferreira, 2026), proved here:
* `oeis_A399232_rad`: (2n+1)² − a(n) > 0 and rad(2n+1) = (2n+1)² / ((2n+1)² − a(n));
* `oeis_A399232_sqf`: a(n) = (2n+1)·(2n) iff 2n+1 is squarefree.
Key identity `a_eq`: a(n) = m·(m − m / rad m) with m = 2n+1.
-/

open Finset

namespace A399232

/-- The OEIS definition. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Icc 1 (4 * n + 2), k ^ (4 * n + 1) % (2 * n + 1)

/-- rad (A007947): the product of the distinct primes dividing `m`. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

lemma rad_dvd (m : ℕ) : rad m ∣ m := Nat.prod_primeFactors_dvd m

lemma rad_pos (m : ℕ) : 0 < rad m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- For `e ≥ m ≥ 1`: `m ∣ r^e ↔ rad m ∣ r`. -/
lemma dvd_pow_iff (m r e : ℕ) (hm : 1 ≤ m) (he : m ≤ e) :
    m ∣ r ^ e ↔ rad m ∣ r := by
  have he0 : e ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [zero_pow he0]
  constructor
  · intro h
    rw [rad, Nat.prod_primeFactors_dvd_iff hr.ne']
    have := Nat.primeFactors_mono h (pow_ne_zero _ hr.ne')
    rwa [Nat.primeFactors_pow _ he0] at this
  · intro h
    refine dvd_trans ?_ (pow_dvd_pow_of_dvd h e)
    have hrad0 : rad m ≠ 0 := (rad_pos m).ne'
    rw [← Nat.factorization_le_iff_dvd (by omega) (pow_ne_zero _ hrad0)]
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ m.primeFactors
    · have hpd : p ∣ rad m := Finset.dvd_prod_of_mem _ hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have h1 : 1 ≤ (rad m).factorization p :=
        (hpp.dvd_iff_one_le_factorization hrad0).mp hpd
      have h2 := Nat.factorization_lt p (show m ≠ 0 by omega)
      calc m.factorization p ≤ e := by omega
        _ = e * 1 := (mul_one e).symm
        _ ≤ e * (rad m).factorization p := Nat.mul_le_mul_left e h1
    · have h0 : m.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        simp only [Nat.mem_primeFactors, not_and, not_not] at hp
        by_cases hpp : p.Prime
        · by_cases hpm : p ∣ m
          · exact absurd (hp hpp hpm) (by omega)
          · exact Or.inr (Or.inl hpm)
        · exact Or.inl hpp
      rw [h0]; exact Nat.zero_le _

section
variable (m e : ℕ)

/-- `f r = r^e mod m`. -/
def f (r : ℕ) : ℕ := r ^ e % m

/-- Pairing: for odd `e`, `f r + f ((m - r) % m)` is `0` or `m`. -/
lemma pair (hm : 1 ≤ m) (he : Odd e) (r : ℕ) (hr : r < m) :
    f m e r + f m e ((m - r) % m) = if f m e r = 0 then 0 else m := by
  have hm0 : 0 < m := hm
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have he0 : e ≠ 0 := by rcases he with ⟨k, rfl⟩; omega
    simp [f, zero_pow he0, Nat.mod_self]
  have hmr : (m - r) % m = m - r := Nat.mod_eq_of_lt (by omega)
  rw [hmr]
  have hdvd : m ∣ (m - r) ^ e + r ^ e := by
    have h1 := Odd.nat_add_dvd_pow_add_pow (m - r) r he
    have h2 : m - r + r = m := Nat.sub_add_cancel hr.le
    rw [h2] at h1
    exact h1
  have hA : (m - r) ^ e % m < m := Nat.mod_lt _ hm0
  have hB : r ^ e % m < m := Nat.mod_lt _ hm0
  have hsum : ((m - r) ^ e % m + r ^ e % m) % m = 0 := by
    rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hdvd
  unfold f
  split_ifs with h0
  · rw [h0] at hsum ⊢
    rw [add_zero, Nat.mod_mod] at hsum
    omega
  · have hpos : 0 < r ^ e % m := Nat.pos_of_ne_zero h0
    have : ((m - r) ^ e % m + r ^ e % m) = m := by
      have hlt : (m - r) ^ e % m + r ^ e % m < 2 * m := by omega
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum
      have : q = 1 := by
        rcases q with _ | _ | q
        · omega
        · rfl
        · nlinarith
      subst this; omega
    omega
end

/-- Shifting an `Icc 1 N` sum to a `range` sum. -/
lemma sum_Icc_one (h : ℕ → ℕ) (N : ℕ) :
    (∑ k ∈ Icc 1 N, h k) + h 0 = ∑ k ∈ range (N + 1), h k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ← ih]
    ring

/-- The sum over two periods. -/
lemma a_two_periods (n : ℕ) :
    a n = 2 * ∑ r ∈ range (2 * n + 1), f (2 * n + 1) (4 * n + 1) r := by
  set m := 2 * n + 1 with hm
  set e := 4 * n + 1 with he
  have hm0 : 0 < m := by omega
  have he0 : e ≠ 0 := by omega
  set g : ℕ → ℕ := fun k => f m e (k % m) with hg
  have hterm : ∀ k, k ^ e % m = g k := fun k => by simp [hg, f, Nat.pow_mod]
  have hg0 : g 0 = 0 := by simp [hg, f, zero_pow he0]
  have hgm : g (2 * m) = 0 := by simp [hg, f, Nat.mul_mod_left, zero_pow he0]
  have h1 : a n = ∑ k ∈ Icc 1 (2 * m), g k := by
    unfold a
    rw [show 4 * n + 2 = 2 * m by omega]
    exact Finset.sum_congr rfl fun k _ => hterm k
  have h2 : ∑ k ∈ Icc 1 (2 * m), g k = ∑ k ∈ range (2 * m), g k := by
    have := sum_Icc_one g (2 * m)
    rw [Finset.sum_range_succ, hg0, hgm] at this
    omega
  have h3 : ∑ k ∈ range (2 * m), g k = 2 * ∑ r ∈ range m, f m e r := by
    rw [two_mul, Finset.sum_range_add, two_mul]
    congr 1
    · exact Finset.sum_congr rfl fun r hr => by
        simp [hg, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    · exact Finset.sum_congr rfl fun r hr => by
        simp [hg, Nat.add_mod_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
  rw [h1, h2, h3]

/-- The pairing argument summed up. -/
lemma two_sum (m e : ℕ) (hm : 1 ≤ m) (he : Odd e) :
    2 * ∑ r ∈ range m, f m e r = m * #{r ∈ range m | f m e r ≠ 0} := by
  have hsym : ∑ r ∈ range m, f m e ((m - r) % m) = ∑ r ∈ range m, f m e r := by
    refine Finset.sum_nbij' (fun r => (m - r) % m) (fun r => (m - r) % m) ?_ ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · simp
      · rw [Nat.mod_eq_of_lt (show m - r < m by omega),
          show m - (m - r) = r by omega, Nat.mod_eq_of_lt hr']
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · simp
      · rw [Nat.mod_eq_of_lt (show m - r < m by omega),
          show m - (m - r) = r by omega, Nat.mod_eq_of_lt hr']
    · intro r _; rfl
  calc 2 * ∑ r ∈ range m, f m e r
      = ∑ r ∈ range m, (f m e r + f m e ((m - r) % m)) := by
        rw [Finset.sum_add_distrib, hsym]; ring
    _ = ∑ r ∈ range m, (if f m e r ≠ 0 then m else 0) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [pair m e hm he r (Finset.mem_range.mp hr)]
        by_cases h : f m e r = 0 <;> simp [h]
    _ = m * #{r ∈ range m | f m e r ≠ 0} := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Multiples of `d ∣ m` in `[0, m)`. -/
lemma card_multiples (m d : ℕ) (hm : 1 ≤ m) (hd : d ∣ m) :
    #{r ∈ range m | d ∣ r} = m / d := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div m d]
  refine Finset.card_nbij' (fun r => if r = 0 then m else r)
    (fun x => if x = m then 0 else x) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hr
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq]
    split_ifs with h0
    · exact ⟨⟨by omega, le_rfl⟩, hd⟩
    · exact ⟨⟨by omega, by omega⟩, hr.2⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    split_ifs with h0
    · exact ⟨by omega, dvd_zero d⟩
    · exact ⟨by omega, hx.2⟩
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hr
    by_cases h0 : r = 0
    · simp [h0]
    · simp [h0, show r ≠ m by omega]
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hx
    by_cases h0 : x = m
    · simp [h0]
    · simp [h0, show x ≠ 0 by omega]

/-- Key identity: `a n = m * (m - m / rad m)` with `m = 2n+1`. -/
theorem a_eq (n : ℕ) :
    a n = (2 * n + 1) * ((2 * n + 1) - (2 * n + 1) / rad (2 * n + 1)) := by
  set m := 2 * n + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have he : Odd (4 * n + 1) := ⟨2 * n, by ring⟩
  rw [a_two_periods, two_sum m _ hm1 he]
  congr 1
  have hzero : #{r ∈ range m | f m (4 * n + 1) r = 0} = m / rad m := by
    rw [← card_multiples m (rad m) hm1 (rad_dvd m)]
    congr 1
    refine Finset.filter_congr fun r _ => ?_
    rw [f, ← Nat.dvd_iff_mod_eq_zero]
    exact dvd_pow_iff m r _ hm1 (by omega)
  have htot := Finset.card_filter_add_card_filter_not (s := range m)
    (fun r => f m (4 * n + 1) r = 0)
  rw [hzero, Finset.card_range] at htot
  have hne : #{r ∈ range m | f m (4 * n + 1) r ≠ 0} =
      #{r ∈ range m | ¬ f m (4 * n + 1) r = 0} := rfl
  rw [hne]
  omega

lemma div_rad_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ m / rad m := by
  have hpos := rad_pos m
  have hle : rad m ≤ m := Nat.le_of_dvd (by omega) (rad_dvd m)
  exact (Nat.one_le_div_iff hpos).mpr hle

/-- The first comment of A399232: `(2n+1)^2 - a(n) > 0` and
`rad(2n+1) = (2n+1)^2 / ((2n+1)^2 - a(n))`. -/
theorem oeis_A399232_rad (n : ℕ) :
    a n < (2 * n + 1) ^ 2 ∧
      rad (2 * n + 1) = (2 * n + 1) ^ 2 / ((2 * n + 1) ^ 2 - a n) := by
  set m := 2 * n + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hq := div_rad_pos m hm1
  have hqle : m / rad m ≤ m := Nat.div_le_self _ _
  have hdiff : m ^ 2 - a n = m * (m / rad m) := by
    rw [a_eq, ← hm, sq, ← Nat.mul_sub, Nat.sub_sub_self hqle]
  have hlt : a n < m ^ 2 := by
    have : 0 < m * (m / rad m) := Nat.mul_pos (by omega) (by omega)
    rw [← hdiff] at this; omega
  refine ⟨hlt, ?_⟩
  rw [hdiff, sq, Nat.mul_div_mul_left _ _ (by omega : 0 < m)]
  exact (Nat.div_div_self (rad_dvd m) (by omega)).symm

/-- The second comment of A399232 (first half): `a(n) = m(m-1)` iff `m = 2n+1` is squarefree. -/
theorem oeis_A399232_sqf (n : ℕ) :
    a n = (2 * n + 1) * (2 * n) ↔ Squarefree (2 * n + 1) := by
  set m := 2 * n + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hq := div_rad_pos m hm1
  have hqle : m / rad m ≤ m := Nat.div_le_self _ _
  rw [a_eq, ← hm]
  constructor
  · intro h
    have h1 : m - m / rad m = 2 * n := Nat.eq_of_mul_eq_mul_left (by omega) h
    have h2 : m / rad m = 1 := by omega
    have h3 : rad m = m := by
      have := Nat.mul_div_cancel' (rad_dvd m)
      rw [h2, mul_one] at this; exact this
    rw [← h3]; exact Nat.squarefree_prod_primeFactors m
  · intro h
    have h3 : rad m = m := Nat.prod_primeFactors_of_squarefree h
    rw [h3, Nat.div_self (by omega)]
    congr 1

/-- Sanity check against the data (offset 1): 6, 20, 42, 54. -/
example : (a 1, a 2, a 3, a 4) = (6, 20, 42, 54) := by decide

end A399232

#print axioms A399232.oeis_A399232_rad
#print axioms A399232.oeis_A399232_sqf
