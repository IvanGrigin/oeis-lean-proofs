import Mathlib

/-!
# OEIS A385302: lcm{n^n − 1, …, n − 1} = ∏_{k=1..n} Φ_k(n)

A385302(n) = LCM{n^n-1, n^(n-1)-1, ..., n-1}.  Conjecture of the entry:
`a(n) = Product_{k=1..n} Cyclotomic[k, n]`.

Proof: for a fixed prime `p` put `g(d) = v_p(Φ_d(a))` and `f(k) = v_p(a^k - 1) = Σ_{d ∣ k} g(d)`
(since `a^k - 1 = ∏_{d ∣ k} Φ_d(a)`).  Because `gcd(a^m - 1, a^n - 1) = a^gcd(m,n) - 1`,
`f(gcd(m, n)) = min(f m, f n)`.  The abstract lemma `sum_eq_sup` below shows that then
`Σ_{k ≤ N} g(k) = max_{k ≤ N} f(k)`, i.e. `v_p(∏ Φ_k(a)) = v_p(lcm (a^k - 1))`.
-/

open Finset

namespace A385302

/-! ## The abstract lemma -/

section Abstract
variable (g : ℕ → ℕ)

/-- `F k = Σ_{d ∣ k} g d`. -/
def F (k : ℕ) : ℕ := ∑ d ∈ k.divisors, g d

variable {g}
variable (hgcd : ∀ m n, 0 < m → 0 < n → F g (Nat.gcd m n) = min (F g m) (F g n))
include hgcd

theorem mono {m n : ℕ} (hmn : m ∣ n) (hn : 0 < n) : F g m ≤ F g n := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmn hn
  have := hgcd m n hm hn
  rw [Nat.gcd_eq_left hmn] at this
  omega

open Classical in
/-- The least `d ≥ 1` with `j ≤ F d` (the minimum of the `j`-th level set). -/
noncomputable def minOf (g : ℕ → ℕ) (j : ℕ) : ℕ :=
  if h : ∃ d, 1 ≤ d ∧ j ≤ F g d then Nat.find h else 0

theorem minOf_spec {j k : ℕ} (hk : 1 ≤ k) (hj : j ≤ F g k) :
    1 ≤ minOf g j ∧ j ≤ F g (minOf g j) ∧ minOf g j ≤ k ∧
      ∀ e, 1 ≤ e → e < minOf g j → F g e < j := by
  classical
  have h : ∃ d, 1 ≤ d ∧ j ≤ F g d := ⟨k, hk, hj⟩
  have hm : minOf g j = Nat.find h := by simp only [minOf, dif_pos h]
  rw [hm]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, Nat.find_min' h ⟨hk, hj⟩, fun e he1 he2 => ?_⟩
  have := Nat.find_min h he2
  push_neg at this
  exact this he1

/-- The minimum of a level set divides every element of it. -/
theorem minOf_dvd {j k : ℕ} (hk : 1 ≤ k) (hj : j ≤ F g k) : minOf g j ∣ k := by
  obtain ⟨h1, h2, h3, h4⟩ := minOf_spec hgcd hk hj
  have hg := hgcd (minOf g j) k (by omega) (by omega)
  set e := Nat.gcd (minOf g j) k
  have he : 1 ≤ e := Nat.pos_of_ne_zero (by simp [e]; omega)
  have hle : e ≤ minOf g j := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  rcases hle.lt_or_eq with hlt | heq
  · have := h4 e he hlt; omega
  · rw [← heq]; exact Nat.gcd_dvd_right _ _

open Classical in
/-- `h d` = number of levels `j` whose minimum is `d`. -/
noncomputable def H (g : ℕ → ℕ) (d : ℕ) : ℕ :=
  ((Icc 1 (F g d)).filter (fun j => ∀ e, 1 ≤ e → e < d → F g e < j)).card

theorem minOf_eq_iff {j d : ℕ} (hd : 1 ≤ d) (hj1 : 1 ≤ j) (hj : j ≤ F g d) :
    minOf g j = d ↔ ∀ e, 1 ≤ e → e < d → F g e < j := by
  obtain ⟨h1, h2, h3, h4⟩ := minOf_spec hgcd hd hj
  constructor
  · rintro rfl; exact h4
  · intro hmin
    rcases h3.lt_or_eq with hlt | heq
    · have := hmin _ h1 hlt; omega
    · exact heq

/-- Fiber counting: the levels `1, …, B` are distributed over their minima. -/
theorem card_levels (B : ℕ) (S : Finset ℕ) (hS : ∀ d ∈ S, 1 ≤ d)
    (hcover : ∀ j, 1 ≤ j → j ≤ B → minOf g j ∈ S)
    (hfib : ∀ d ∈ S, ∀ j, (1 ≤ j ∧ j ≤ B ∧ minOf g j = d) ↔ (1 ≤ j ∧ j ≤ F g d ∧
      ∀ e, 1 ≤ e → e < d → F g e < j)) :
    B = ∑ d ∈ S, H g d := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Icc 1 B) (t := S) (f := minOf g)
    (fun j hj => by simp at hj; exact hcover j hj.1 hj.2)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro d hd
  unfold H
  apply congrArg Finset.card
  ext j
  simp only [mem_filter, mem_Icc]
  have := hfib d hd j
  tauto

theorem divsum_H {k : ℕ} (hk : 0 < k) : ∑ d ∈ k.divisors, H g d = F g k := by
  symm
  apply card_levels hgcd (F g k) k.divisors (fun d hd => Nat.pos_of_mem_divisors hd)
  · intro j hj1 hj2
    rw [Nat.mem_divisors]
    exact ⟨minOf_dvd hgcd hk hj2, by omega⟩
  · intro d hd j
    have hdk := Nat.dvd_of_mem_divisors hd
    have hd1 := Nat.pos_of_mem_divisors hd
    constructor
    · rintro ⟨hj1, hj2, rfl⟩
      obtain ⟨_, h2, _, h4⟩ := minOf_spec hgcd hk hj2
      exact ⟨hj1, h2, h4⟩
    · rintro ⟨hj1, hj2, hmin⟩
      exact ⟨hj1, le_trans hj2 (mono hgcd hdk hk), (minOf_eq_iff hgcd hd1 hj1 hj2).2 hmin⟩

theorem g_eq_H : ∀ d, 0 < d → g d = H g d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have h1 := divsum_H hgcd hd
    have h2 : ∑ e ∈ d.divisors, g e = F g d := rfl
    rw [← Nat.insert_self_properDivisors hd.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
      at h1 h2
    have : ∑ e ∈ d.properDivisors, H g e = ∑ e ∈ d.properDivisors, g e := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Nat.mem_properDivisors] at he
      exact (ih e (by omega) (Nat.pos_of_dvd_of_pos he.1 hd)).symm
    omega

theorem exists_of_le_sup {N j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (Icc 1 N).sup (F g)) :
    ∃ k, 1 ≤ k ∧ k ≤ N ∧ j ≤ F g k := by
  obtain ⟨k, hk, hjk⟩ := (Finset.le_sup_iff (show (⊥ : ℕ) < j by rw [Nat.bot_eq_zero]; omega)).1 hj2
  simp only [mem_Icc] at hk
  exact ⟨k, hk.1, hk.2, hjk⟩

/-- **Abstract lemma.** -/
theorem sum_eq_sup (N : ℕ) : ∑ k ∈ Icc 1 N, g k = (Icc 1 N).sup (F g) := by
  rw [Finset.sum_congr rfl (fun k hk => g_eq_H hgcd k (by simp at hk; omega))]
  symm
  apply card_levels hgcd _ (Icc 1 N) (fun d hd => by simp at hd; omega)
  · intro j hj1 hj2
    obtain ⟨k, hk1, hkN, hjk⟩ := exists_of_le_sup hgcd hj1 hj2
    obtain ⟨h1, _, h3, _⟩ := minOf_spec hgcd hk1 hjk
    simp only [mem_Icc]; omega
  · intro d hd j
    simp only [mem_Icc] at hd
    constructor
    · rintro ⟨hj1, hj2, rfl⟩
      obtain ⟨k, hk1, hkN, hjk⟩ := exists_of_le_sup hgcd hj1 hj2
      obtain ⟨_, h2, _, h4⟩ := minOf_spec hgcd hk1 hjk
      exact ⟨hj1, h2, h4⟩
    · rintro ⟨hj1, hj2, hmin⟩
      refine ⟨hj1, le_trans hj2 (Finset.le_sup (f := F g) (by simp; omega)), ?_⟩
      exact (minOf_eq_iff hgcd hd.1 hj1 hj2).2 hmin

end Abstract

/-! ## Specialization -/

open Polynomial

/-- `c a d = Φ_d(a)` as a natural number. -/
noncomputable def c (a d : ℕ) : ℕ := ((cyclotomic d ℤ).eval (a : ℤ)).toNat

theorem c_cast {a : ℕ} (ha : 2 ≤ a) (d : ℕ) : (c a d : ℤ) = (cyclotomic d ℤ).eval (a : ℤ) :=
  Int.toNat_of_nonneg (cyclotomic_pos' d (by exact_mod_cast ha)).le

theorem c_pos {a : ℕ} (ha : 2 ≤ a) (d : ℕ) : 0 < c a d := by
  have h := c_cast ha d
  have := cyclotomic_pos' d (R := ℤ) (x := (a : ℤ)) (by exact_mod_cast ha)
  omega

theorem pow_sub_one_eq_prod {a : ℕ} (ha : 2 ≤ a) {k : ℕ} (hk : 0 < k) :
    a ^ k - 1 = ∏ d ∈ k.divisors, c a d := by
  have h1 : 1 ≤ a ^ k := Nat.one_le_pow _ _ (by omega)
  have : ((a ^ k - 1 : ℕ) : ℤ) = ((∏ d ∈ k.divisors, c a d : ℕ) : ℤ) := by
    rw [Nat.cast_sub h1, Nat.cast_prod]
    simp only [c_cast ha]
    rw [← Polynomial.eval_prod, prod_cyclotomic_eq_X_pow_sub_one hk]
    simp
  exact_mod_cast this

theorem lcm_factorization (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ k ∈ s, f k ≠ 0) (p : ℕ) :
    (s.lcm f).factorization p = s.sup (fun k => (f k).factorization p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.lcm_insert, Finset.sup_insert]
    have hb0 : f b ≠ 0 := hf b (by simp)
    have hs0 : s.lcm f ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]; push_neg
      intro k hk; exact hf k (by simp [hk])
    rw [show GCDMonoid.lcm (f b) (s.lcm f) = Nat.lcm (f b) (s.lcm f) from rfl,
      Nat.factorization_lcm hb0 hs0, Finsupp.sup_apply, ih (fun k hk => hf k (by simp [hk]))]

/-- The definition of the entry: `a(n) = lcm{n^k - 1 : 1 ≤ k ≤ n}`. -/
def A (n : ℕ) : ℕ := (Icc 1 n).lcm (fun k => n ^ k - 1)

/-- Sanity values from the entry's data: 1, 0, 3, 104, 5355. -/
example : A 0 = 1 ∧ A 1 = 0 ∧ A 2 = 3 ∧ A 3 = 104 ∧ A 4 = 5355 := by decide

theorem main_nat {a : ℕ} (ha : 2 ≤ a) (N : ℕ) :
    (Icc 1 N).lcm (fun k => a ^ k - 1) = ∏ k ∈ Icc 1 N, c a k := by
  have hne : ∀ k ∈ Icc 1 N, a ^ k - 1 ≠ 0 := by
    intro k hk; simp only [mem_Icc] at hk
    have : a ≤ a ^ k := Nat.le_self_pow (by omega) a
    omega
  apply Nat.eq_of_factorization_eq
  · intro h; rw [Finset.lcm_eq_zero_iff] at h; obtain ⟨k, hk, h0⟩ := h; exact hne k hk h0
  · exact Finset.prod_ne_zero_iff.2 (fun k _ => (c_pos ha k).ne')
  intro p
  set g : ℕ → ℕ := fun d => (c a d).factorization p with hg
  have hF : ∀ k, 0 < k → F g k = (a ^ k - 1).factorization p := by
    intro k hk
    rw [pow_sub_one_eq_prod ha hk, Nat.factorization_prod (fun d _ => (c_pos ha d).ne')]
    simp [F, hg]
  have hgcd : ∀ m n, 0 < m → 0 < n → F g (Nat.gcd m n) = min (F g m) (F g n) := by
    intro m n hm hn
    have hm' : a ^ m - 1 ≠ 0 := by have := Nat.le_self_pow hm.ne' a; omega
    have hn' : a ^ n - 1 ≠ 0 := by have := Nat.le_self_pow hn.ne' a; omega
    rw [hF _ (Nat.gcd_pos_of_pos_left _ hm), hF _ hm, hF _ hn, ← Nat.pow_sub_one_gcd_pow_sub_one,
      Nat.factorization_gcd hm' hn', Finsupp.inf_apply]
  rw [lcm_factorization _ _ hne, Nat.factorization_prod (fun d _ => (c_pos ha d).ne'),
    Finset.sum_apply']
  have := sum_eq_sup hgcd N
  simp only [hg] at this
  rw [this]
  apply Finset.sup_congr rfl
  intro k hk; simp only [mem_Icc] at hk
  exact (hF k (by omega)).symm

/-- **A385302 conjecture**: `a(n) = ∏_{k=1}^n Φ_k(n)` for all `n ≥ 0` (offset 0, `a(0) = 1`). -/
theorem a_eq_prod_cyclotomic (n : ℕ) :
    (A n : ℤ) = ∏ k ∈ Icc 1 n, (cyclotomic k ℤ).eval (n : ℤ) := by
  rcases Nat.lt_or_ge n 2 with hn | hn2
  · interval_cases n <;> simp [A]
  · rw [A, main_nat hn2, Nat.cast_prod]
    exact Finset.prod_congr rfl (fun k _ => c_cast hn2 k)

end A385302

#print axioms A385302.a_eq_prod_cyclotomic
