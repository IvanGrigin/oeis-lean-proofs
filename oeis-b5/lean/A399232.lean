import Mathlib

/-!
# OEIS A399232

a(n) = Σ_{k=1..4n+2} (k^(4n+1) mod (2n+1)).

Comments of the entry (R. Ferreira, 2026), proved here:
* `oeis_A399232_rad`: (2n+1)² − a(n) > 0 and rad(2n+1) = (2n+1)² / ((2n+1)² − a(n));
* `oeis_A399232_sqf`: a(n) = (2n+1)·(2n) iff 2n+1 is squarefree;
* `oeis_A399232_pronic`: if 2n+1 is not squarefree, a(n) is not of the form x(x−1)
  (via the Pell equation X² − r(r−1)Y² = 1 and Mathlib `Pell`).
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

/-! Pell part for A399232 (iii). -/

namespace A399232P

open Pell

variable (r : ℕ)

/-- `D = r(r-1)`, `t = 2r - 1`. -/
abbrev D : ℤ := (r : ℤ) * ((r : ℤ) - 1)
abbrev t : ℤ := 2 * (r : ℤ) - 1

def a₁ : Solution₁ (D r) := Solution₁.mk (t r) 2 (by simp only [D, t]; ring)

lemma a₁_x : (a₁ r).x = t r := Solution₁.x_mk _ _ _
lemma a₁_y : (a₁ r).y = 2 := Solution₁.y_mk _ _ _

lemma a₁_fund (hr : 2 ≤ r) : IsFundamental (a₁ r) := by
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  refine ⟨by rw [a₁_x]; simp only [t]; linarith, by rw [a₁_y]; norm_num, ?_⟩
  intro b hb
  rw [a₁_x]
  have hy := Solution₁.y_ne_zero_of_one_lt_x hb
  have hp := b.prop
  have hy2 : 1 ≤ b.y ^ 2 := by
    have : 0 < b.y ^ 2 := by positivity
    omega
  rcases (show b.y ^ 2 = 1 ∨ 4 ≤ b.y ^ 2 by
      rcases le_or_gt 2 |b.y| with h | h
      · right; nlinarith [abs_nonneg b.y, sq_abs b.y]
      · left
        have h1 : |b.y| = 1 := by
          have : 0 < |b.y| := abs_pos.mpr hy
          omega
        nlinarith [sq_abs b.y]) with h1 | h4
  · exfalso
    have hx2 : b.x ^ 2 = (r : ℤ) ^ 2 - r + 1 := by simp only [D] at hp; nlinarith
    have hx0 : 0 < b.x := by linarith
    have l1 : (r : ℤ) - 1 < b.x := by nlinarith
    have l2 : b.x < (r : ℤ) := by nlinarith
    omega
  · simp only [D] at hp
    have hx0 : 0 < b.x := by linarith
    have hD : (0 : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 1) := by nlinarith
    have hm := mul_le_mul_of_nonneg_left h4 hD
    have ht : (t r) ^ 2 ≤ b.x ^ 2 := by simp only [t]; nlinarith
    have ht0 : 0 ≤ t r := by simp only [t]; linarith
    nlinarith [sq_nonneg (b.x - t r), sq_nonneg (b.x + t r)]

/-- `X k`, `Y k`: the coordinates of `a₁^k`. -/
def X (k : ℕ) : ℤ := ((a₁ r) ^ k).x
def Y (k : ℕ) : ℤ := ((a₁ r) ^ k).y

lemma X_zero : X r 0 = 1 := by simp [X]
lemma Y_zero : Y r 0 = 0 := by simp [Y]

lemma X_succ (k : ℕ) : X r (k + 1) = t r * X r k + 2 * D r * Y r k := by
  simp only [X, Y, pow_succ, Solution₁.x_mul, a₁_x, a₁_y]; ring
lemma Y_succ (k : ℕ) : Y r (k + 1) = t r * Y r k + 2 * X r k := by
  simp only [X, Y, pow_succ, Solution₁.y_mul, a₁_x, a₁_y]; ring

lemma Y_one : Y r 1 = 2 := by rw [Y_succ, X_zero, Y_zero]; ring

lemma Y_two_step (k : ℕ) : Y r (k + 2) = 2 * t r * Y r (k + 1) - Y r k := by
  have hp := ((a₁ r) ^ k).prop
  have h1 := Y_succ r (k + 1)
  have h2 := X_succ r k
  have h3 := Y_succ r k
  rw [h1, h2, h3]
  simp only [D, t]; ring

lemma X_pos (hr : 1 ≤ r) (k : ℕ) : 0 < X r k := by
  have h1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
  exact Solution₁.x_pow_pos (by rw [a₁_x]; simp only [t]; linarith) k

lemma Y_nonneg (hr : 1 ≤ r) (k : ℕ) : 0 ≤ Y r k := by
  induction k with
  | zero => simp [Y_zero]
  | succ k ih =>
    rw [Y_succ]
    have := X_pos r hr k
    have h1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
    have ht : 0 ≤ t r := by simp only [t]; linarith
    nlinarith

lemma Y_gt (hr : 2 ≤ r) (k : ℕ) (hk : 2 ≤ k) : 2 * (k : ℤ) < Y r k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases (show k = 1 ∨ 2 ≤ k by omega) with h | h
    · subst h
      rw [Y_succ, Y_one, show X r 1 = t r by rw [X_succ, X_zero, Y_zero]; ring]
      have h1 : (2 : ℤ) ≤ r := by exact_mod_cast hr
      simp only [t]; push_cast; nlinarith
    · have ih' := ih h
      rw [Y_succ]
      have hx := X_pos r (by omega) k
      have hy := Y_nonneg r (by omega) k
      have h1 : (2 : ℤ) ≤ r := by exact_mod_cast hr
      have ht : 1 ≤ t r := by simp only [t]; linarith
      push_cast; nlinarith

/-- `Y k ≡ 2k (mod 4)` and `X k` odd, for odd `r`. -/
lemma Y_mod4 (hr : Odd r) (k : ℕ) : (4 : ℤ) ∣ Y r k - 2 * k ∧ (2 : ℤ) ∣ X r k - 1 := by
  obtain ⟨c, hc⟩ := hr
  induction k with
  | zero => simp [Y_zero, X_zero]
  | succ k ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ih
    refine ⟨⟨t r * u + 2 * k * c + v, ?_⟩, ⟨t r * v + 2 * c + D r * Y r k, ?_⟩⟩
    · rw [Y_succ]; simp only [t] at *; push_cast; rw [hc] at *; push_cast at *
      linear_combination (4 * (c : ℤ) + 1) * hu + 2 * hv
    · rw [X_succ]; simp only [t, D] at *; rw [hc] at *; push_cast at *
      linear_combination (2 * (2 * (c : ℤ) + 1) - 1) * hv

/-- For `p ∣ r`: `Y k ≡ -2k(-1)^k` and `X k ≡ (-1)^k (mod p)`. -/
lemma Y_modp (p : ℤ) (hp : p ∣ (r : ℤ)) (k : ℕ) :
    p ∣ Y r k + 2 * k * (-1) ^ k ∧ p ∣ X r k - (-1) ^ k := by
  obtain ⟨w, hw⟩ := hp
  induction k with
  | zero => simp [Y_zero, X_zero]
  | succ k ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ih
    refine ⟨⟨t r * u + 2 * v - 2 * k * 2 * w * (-1) ^ k - 2 * 2 * w * (-1) ^ k + 2 * 2 * w * (-1) ^ k, ?_⟩,
      ⟨t r * v + 2 * w * (-1) ^ k + 2 * w * ((r : ℤ) - 1) * Y r k, ?_⟩⟩
    · rw [Y_succ]; simp only [t]; push_cast
      linear_combination (2 * (r : ℤ) - 1) * hu + 2 * hv - 2 * (k : ℤ) * (-1) ^ k * 2 * hw
    · rw [X_succ]; simp only [t, D]
      linear_combination (2 * (r : ℤ) - 1) * hv + 2 * (-1) ^ k * hw + 2 * ((r : ℤ) - 1) * Y r k * hw

lemma Y_dvd (n j : ℕ) : Y r n ∣ Y r (n * j) := by
  induction j with
  | zero => simp [Y_zero]
  | succ j ih =>
    have : Y r (n * (j + 1)) = X r (n * j) * Y r n + Y r (n * j) * X r n := by
      simp only [X, Y, mul_add, mul_one, pow_add, Solution₁.y_mul]
    rw [this]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

/-- The key congruence `3 Y_k ≡ 2(-1)^(k+1)(3k - 2r(k³-k)) (mod 8r²)`. -/
lemma Y_cong (k : ℕ) :
    (8 * (r : ℤ) ^ 2) ∣ 3 * Y r k - 2 * (-1) ^ (k + 1) * (3 * k - 2 * r * ((k : ℤ) ^ 3 - k)) := by
  have key : ∀ k : ℕ,
      (8 * (r : ℤ) ^ 2) ∣ 3 * Y r k - 2 * (-1) ^ (k + 1) * (3 * k - 2 * r * ((k : ℤ) ^ 3 - k)) ∧
      (8 * (r : ℤ) ^ 2) ∣ 3 * Y r (k + 1) -
        2 * (-1) ^ (k + 2) * (3 * (k + 1 : ℕ) - 2 * r * (((k + 1 : ℕ) : ℤ) ^ 3 - (k + 1 : ℕ))) := by
    intro k
    induction k with
    | zero => refine ⟨⟨0, by simp [Y_zero]⟩, ⟨0, by rw [Y_one]; norm_num⟩⟩
    | succ k ih =>
      obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ := ih
      refine ⟨⟨c2, by push_cast at h2 ⊢; linear_combination h2⟩,
        ⟨2 * t r * c2 - c1 - 2 * (-1) ^ k * (((k : ℤ) + 1) ^ 3 - ((k : ℤ) + 1)), ?_⟩⟩
      rw [Y_two_step]
      push_cast at h1 h2 ⊢
      simp only [t]
      linear_combination 2 * (2 * (r : ℤ) - 1) * h2 - h1
  exact (key k).1

/-- The core: `x(x-1) = r(r-1)s²` has no solution with `s > 1` odd whose primes divide the odd `r`. -/
theorem no_sol (r s x : ℕ) (hr : 2 ≤ r) (hro : Odd r) (hs : 2 ≤ s) (hso : Odd s)
    (hpr : ∀ q : ℕ, q.Prime → q ∣ s → q ∣ r) (h : x * (x - 1) = r * (r - 1) * s ^ 2) : False := by
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp at h; rcases h with h | h | h <;> omega
    · exact hx
  have hZ0 : (x : ℤ) * ((x : ℤ) - 1) = (r : ℤ) * ((r : ℤ) - 1) * (s : ℤ) ^ 2 := by
    have := congrArg (fun z : ℕ => (z : ℤ)) h
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hx1, Nat.cast_sub (show 1 ≤ r by omega),
      Nat.cast_one] at this
    exact this
  have hZ : (2 * (x : ℤ) - 1) ^ 2 - D r * (2 * (s : ℤ)) ^ 2 = 1 := by
    simp only [D]; linear_combination 4 * hZ0
  set b : Solution₁ (D r) := Solution₁.mk _ _ hZ with hb
  obtain ⟨k, hk⟩ := (a₁_fund r hr).eq_pow_of_nonneg (a := b)
    (by rw [hb, Solution₁.x_mk]; have : (1 : ℤ) ≤ x := by exact_mod_cast hx1
        linarith)
    (by rw [hb, Solution₁.y_mk]; positivity)
  have hYk : Y r k = 2 * (s : ℤ) := by
    rw [Y, ← hk, hb, Solution₁.y_mk]
  -- k is odd and ≥ 3
  obtain ⟨e, he⟩ := hso
  have hk2 : k % 2 = 1 := by
    obtain ⟨u, hu⟩ := (Y_mod4 r hro k).1
    rw [hYk] at hu; omega
  have hk1 : k ≠ 1 := by
    intro h1; rw [h1, Y_one] at hYk; omega
  set p := k.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hk1
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hp2 : p ≠ 2 := by
    intro h2; rw [h2] at hpk; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  -- Y p = 2U divides Y k = 2s
  have hYdvd : Y r p ∣ Y r k := by
    have := Y_dvd r p (k / p); rwa [Nat.mul_div_cancel' hpk] at this
  obtain ⟨w4, hw4⟩ := (Y_mod4 r hro p).1
  set U : ℤ := Y r p / 2 with hUdef
  have hYU : Y r p = 2 * U := by rw [hUdef]; omega
  have hUs : U ∣ (s : ℤ) := by
    rw [hYU, hYk] at hYdvd; exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hYdvd
  have hUgt : (p : ℤ) < U := by
    have := Y_gt r hr p (by omega); rw [hYU] at this; linarith
  -- every prime factor of U is p
  have hroot : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ U → q = p := by
    intro q hq hqU
    have hqs : q ∣ s := Int.natCast_dvd_natCast.mp (hqU.trans hUs)
    have hqr := hpr q hq hqs
    have hmod := (Y_modp r q (Int.natCast_dvd_natCast.mpr hqr) p).1
    rw [hpodd.neg_one_pow, hYU] at hmod
    have h2p : (q : ℤ) ∣ 2 * (p : ℤ) := by
      have : (q : ℤ) ∣ 2 * U := dvd_mul_of_dvd_right hqU 2
      have := dvd_sub this hmod
      have e2 : 2 * U - (2 * U + 2 * (p : ℤ) * -1) = 2 * (p : ℤ) := by ring
      rwa [e2] at this
    have h2p' : q ∣ 2 * p := by exact_mod_cast h2p
    rcases (Nat.Prime.dvd_mul hq).mp h2p' with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
      subst this
      obtain ⟨c, hc⟩ := hro; omega
    · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp h
  -- U as a natural number
  obtain ⟨N, hN⟩ : ∃ N : ℕ, U = N := ⟨U.toNat, by omega⟩
  rw [hN] at hroot hUgt hUs hYU
  have hN1 : N ≠ 1 := by intro h1; rw [h1] at hUgt; push_cast at hUgt; omega
  obtain ⟨q0, hq0, hq0N⟩ := Nat.exists_prime_and_dvd hN1
  have hpN : p ∣ N := by
    have := hroot q0 hq0 (Int.natCast_dvd_natCast.mpr hq0N); rwa [this] at hq0N
  have hpr' : p ∣ r := hpr p hp (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr hpN).trans hUs))
  rcases (show p = 3 ∨ 5 ≤ p by
      rcases (show p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h
      · exact Or.inl h
      · exfalso; rw [h] at hpodd; exact absurd hpodd (by decide)
      · exact Or.inr h) with h3 | h5
  · -- p = 3: U = (4r-3)(4r-1)
    have hY2 : Y r 2 = 4 * t r := by rw [Y_two_step r 0, Y_one, Y_zero]; ring
    have hY3 : Y r 3 = 8 * (t r) ^ 2 - 2 := by rw [Y_two_step r 1, hY2, Y_one]; ring
    rw [h3] at hYU
    have hNval : (N : ℤ) = (4 * (r : ℤ) - 3) * (4 * (r : ℤ) - 1) := by
      simp only [t] at hY3; rw [hY3] at hYU; linarith
    have hdiv : ((4 * r - 1 : ℕ) : ℤ) ∣ (N : ℤ) := by
      rw [hNval]; push_cast [show 1 ≤ 4 * r by omega]; exact dvd_mul_left _ _
    have hdivN : (4 * r - 1) ∣ N := Int.natCast_dvd_natCast.mp hdiv
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show 4 * r - 1 ≠ 1 by omega)
    have hq3 := hroot q hq (Int.natCast_dvd_natCast.mpr (hqd.trans hdivN))
    rw [hq3, h3] at hqd
    rw [h3] at hpr'
    omega
  · -- p ≥ 5: N ≡ p (mod p²) and N > p, N a power of p
    obtain ⟨w0, hw0⟩ := hpr'
    have hcong := Y_cong r p
    rw [show p + 1 = (p + 1) by rfl, (Odd.add_one hpodd).neg_one_pow, hYU] at hcong
    have hp2dvd : ((p : ℤ) ^ 2) ∣ 6 * (N : ℤ) - 6 * p := by
      obtain ⟨c, hc⟩ := hcong
      refine ⟨8 * (w0 : ℤ) ^ 2 * c - 4 * w0 * ((p : ℤ) ^ 2 - 1), ?_⟩
      have hw : (r : ℤ) = p * w0 := by exact_mod_cast hw0
      rw [hw] at hc
      linear_combination hc
    by_cases hsq : p ^ 2 ∣ N
    · have h6 : ((p : ℤ) ^ 2) ∣ 6 * (p : ℤ) := by
        have : ((p : ℤ) ^ 2) ∣ 6 * (N : ℤ) := dvd_mul_of_dvd_right (by exact_mod_cast hsq) 6
        have := dvd_sub this hp2dvd
        rwa [show 6 * (N : ℤ) - (6 * (N : ℤ) - 6 * p) = 6 * p by ring] at this
      have h6' : p ^ 2 ∣ 6 * p := by exact_mod_cast h6
      have : p ∣ 6 := by
        rw [pow_two, mul_comm 6 p] at h6'
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos h6'
      have := Nat.le_of_dvd (by norm_num) this
      interval_cases p <;> simp_all (config := { decide := true })
    · obtain ⟨w, hw⟩ := hpN
      have hw1 : w ≠ 1 := by
        intro h1; rw [h1, mul_one] at hw; rw [hw] at hUgt; omega
      obtain ⟨q, hq, hqw⟩ := Nat.exists_prime_and_dvd hw1
      have hqp := hroot q hq (Int.natCast_dvd_natCast.mpr (hqw.trans ⟨p, by rw [hw]; ring⟩))
      rw [hqp] at hqw
      exact hsq (by rw [hw, pow_two]; exact Nat.mul_dvd_mul_left p hqw)

end A399232P

open A399232 in
/-- **A399232, comment (iii)**: if `2n+1` is not squarefree then `a(n)` is not of the form `x(x-1)`. -/
theorem A399232.oeis_A399232_pronic (n x : ℕ) (hns : ¬ Squarefree (2 * n + 1)) :
    a n ≠ x * (x - 1) := by
  intro hx
  set m := 2 * n + 1 with hm
  set r := rad m with hrdef
  set s := m / r with hsdef
  have hm1 : 1 ≤ m := by omega
  have hrs : m = r * s := (Nat.mul_div_cancel' (rad_dvd m)).symm
  have hs1 : 1 ≤ s := div_rad_pos m hm1
  have hsne : s ≠ 1 := by
    intro h1
    apply hns
    have : r = m := by rw [hrs, h1, mul_one]
    rw [← this]; exact Nat.squarefree_prod_primeFactors m
  have hmodd : Odd m := ⟨n, by omega⟩
  have hso : Odd s := Odd.of_dvd_nat hmodd ⟨r, by rw [hrs]; ring⟩
  have hro : Odd r := Odd.of_dvd_nat hmodd (rad_dvd m)
  have hprm : ∀ q : ℕ, q.Prime → q ∣ m → q ∣ r := fun q hq hqm =>
    Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)
  have hr2 : 2 ≤ r := by
    have hm2 : m ≠ 1 := by
      intro h1; apply hns; rw [h1]; exact squarefree_one
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm2
    exact le_trans hq.two_le (Nat.le_of_dvd (rad_pos m) (hprm q hq hqm))
  have ha : a n = r * (r - 1) * s ^ 2 := by
    rw [a_eq, ← hm, ← hrdef, ← hsdef, hrs]
    have : r * s - s = (r - 1) * s := by rw [Nat.sub_mul, one_mul]
    rw [this]; ring
  exact A399232P.no_sol r s x hr2 hro (by omega) hso
    (fun q hq hqs => hprm q hq (hqs.trans ⟨r, by rw [hrs]; ring⟩)) (by rw [← ha, hx])

#print axioms A399232.oeis_A399232_rad
#print axioms A399232.oeis_A399232_sqf
#print axioms A399232.oeis_A399232_pronic
