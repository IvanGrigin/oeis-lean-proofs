import Mathlib

/-!
# OEIS A386642 (dice)

Roll `n` fair, distinguishable, `n`-sided dice and sort them in increasing order.  Let `m` be the
maximum value rolled and select the `m`-th die from the right.  `a(n)` is the number of the `n^n`
rolls in which the selected die shows 1.

Conjecture of the entry:
`a(n) = Σ_{k=1..n} ((n-k+1)^n - Σ_{j=0..k-1} C(n,j)(n-k)^(n-j) - (n-k)^n
          + Σ_{j=0..k-1} C(n,j)(n-k-1)^(n-j)) + 1` (in `ℤ`; for `k = n` the base `n-k-1` is `-1`).

Formalization: a roll is `r : Fin n → ℕ` with values in `[1, n]`; the sorted values are
`Multiset.sort` of the values; the `m`-th die from the right is index `n - m` from the left.
-/

open Finset

namespace A386642

/-- All rolls of `n` distinguishable `n`-sided dice. -/
def rolls (n : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ => Icc 1 n)

/-- The values sorted in increasing order. -/
def sorted {n : ℕ} (r : Fin n → ℕ) : List ℕ := (univ.val.map r).sort (· ≤ ·)

/-- The maximum value rolled. -/
def mx {n : ℕ} (r : Fin n → ℕ) : ℕ := univ.sup r

/-- The value of the `m`-th die from the right (`m` = maximum), i.e. index `n - m` from the left. -/
def sel {n : ℕ} (r : Fin n → ℕ) : ℕ := (sorted r).getD (n - mx r) 0

/-- The entry. -/
def a (n : ℕ) : ℕ := ((rolls n).filter (fun r => sel r = 1)).card

/-- Number of dice showing 1. -/
def c1 {n : ℕ} (r : Fin n → ℕ) : ℕ := (univ.filter (fun i => r i = 1)).card

theorem sorted_get_eq_one_iff : ∀ (L : List ℕ), L.Pairwise (· ≤ ·) → (∀ x ∈ L, 1 ≤ x) →
    ∀ i (h : i < L.length), L[i] = 1 ↔ i < L.count 1 := by
  intro L
  induction L with
  | nil => intro _ _ i h; simp at h
  | cons x L ih =>
    intro hs hpos i hi
    rw [List.pairwise_cons] at hs
    have hx := hpos x (by simp)
    by_cases hx1 : x = 1
    · subst hx1
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem_cons_succ, List.count_cons_self]
        rw [ih hs.2 (fun y hy => hpos y (by simp [hy])) i (by simpa using hi)]
        omega
    · have h2 : ∀ y ∈ L, 2 ≤ y := fun y hy => le_trans (by omega) (hs.1 y hy)
      have hc : L.count 1 = 0 := List.count_eq_zero.2 (fun h => by have := h2 1 h; omega)
      rw [List.count_cons, hc]
      simp only [beq_iff_eq, hx1, if_false, add_zero]
      cases i with
      | zero => simp [hx1]
      | succ i =>
        simp only [List.getElem_cons_succ]
        have := h2 _ (List.getElem_mem (by simpa using hi))
        constructor <;> intro h <;> omega

theorem sel_iff {n : ℕ} (hn : 0 < n) {r : Fin n → ℕ} (hr : r ∈ rolls n) :
    sel r = 1 ↔ n - mx r < c1 r := by
  simp only [rolls, Fintype.mem_piFinset, mem_Icc] at hr
  have hlen : (sorted r).length = n := by simp [sorted]
  have hmx : 1 ≤ mx r := le_trans (hr ⟨0, hn⟩).1 (le_sup (f := r) (mem_univ _))
  have hi : n - mx r < (sorted r).length := by rw [hlen]; omega
  have hcount : (sorted r).count 1 = c1 r := by
    rw [← Multiset.coe_count, sorted, Multiset.sort_eq, Multiset.count_map, c1]
    simp [eq_comm, Finset.card, Finset.filter_val]
  have hpos : ∀ x ∈ sorted r, 1 ≤ x := fun x hx => by
    rw [sorted, Multiset.mem_sort, Multiset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx; exact (hr i).1
  rw [sel, List.getD_eq_getElem _ _ hi,
    sorted_get_eq_one_iff (sorted r) (Multiset.pairwise_sort _ _) hpos _ hi, hcount]

/-! ## Counting rolls by the number of 1's -/

/-- Rolls with faces `1..t`. -/
def T (n t : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ => Icc 1 t)

open Polynomial in
theorem gen {n t : ℕ} (ht : 1 ≤ t) :
    ∑ r ∈ T n t, (X : ℤ[X]) ^ c1 r = (X + C ((t : ℤ) - 1)) ^ n := by
  classical
  have h1 : ∀ r : Fin n → ℕ, (X : ℤ[X]) ^ c1 r = ∏ i, (if r i = 1 then X else 1) := by
    intro r
    rw [prod_ite, prod_const, prod_const_one, mul_one, c1]
  simp_rw [h1]
  rw [T, ← prod_univ_sum (t := fun _ => Icc 1 t) (f := fun _ v => if v = 1 then (X : ℤ[X]) else 1)]
  rw [prod_const, card_univ, Fintype.card_fin]
  congr 1
  rw [sum_ite, filter_eq', filter_ne', if_pos (by simp; omega), sum_singleton, sum_const,
    card_erase_of_mem (by simp; omega), Nat.card_Icc, nsmul_eq_mul, mul_one,
    show t + 1 - 1 - 1 = t - 1 by omega]
  simp only [map_sub, map_one, map_natCast, Nat.cast_sub ht, Nat.cast_one]

theorem card_c1_eq {n t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    (((T n t).filter (fun r => c1 r = j)).card : ℤ) = ((t : ℤ) - 1) ^ (n - j) * n.choose j := by
  have h := congrArg (fun p : Polynomial ℤ => p.coeff j) (gen (n := n) ht)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_X_add_C_pow] at h
  rw [← h, Finset.natCast_card_filter]
  apply sum_congr rfl; intro r _
  by_cases hr : c1 r = j
  · simp [hr]
  · simp [hr, Ne.symm hr]

theorem c1_le {n : ℕ} (r : Fin n → ℕ) : c1 r ≤ n := by
  rw [c1]; exact le_trans (card_filter_le _ _) (by simp)

/-- `F t k` = number of rolls with faces `1..t` having at least `k` ones. -/
def F (n t k : ℕ) : ℕ := ((T n t).filter (fun r => k ≤ c1 r)).card

theorem F_eq {n t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    (F n t k : ℤ) = t ^ n - ∑ j ∈ range k, ((t : ℤ) - 1) ^ (n - j) * n.choose j := by
  classical
  have htot : (T n t).card = t ^ n := by simp [T]
  have hsplit := card_filter_add_card_filter_not (s := T n t) (fun r => k ≤ c1 r)
  have hlt : ((T n t).filter (fun r => ¬ k ≤ c1 r)).card =
      ∑ j ∈ range k, ((T n t).filter (fun r => c1 r = j)).card := by
    rw [card_eq_sum_card_fiberwise (f := c1) (t := range k)]
    · apply sum_congr rfl; intro j hj
      congr 1; ext r; simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, rfl⟩; simp at hj; exact ⟨⟨h1, by omega⟩, rfl⟩
    · intro r hr; simp at hr ⊢; omega
  rw [F, show ((t : ℤ)) ^ n = ((t ^ n : ℕ) : ℤ) by push_cast; rfl, ← htot, ← hsplit, hlt]
  push_cast
  rw [sum_congr rfl (fun j _ => card_c1_eq ht j)]
  ring

theorem F_zero {n : ℕ} (hn : 0 < n) (k : ℕ) : F n 0 k = 0 := by
  have : T n 0 = ∅ := by
    rw [T, Fintype.piFinset_eq_empty]; exact ⟨⟨0, hn⟩, by simp⟩
  simp [F, this]

theorem mem_T {n t : ℕ} {r : Fin n → ℕ} : r ∈ T n t ↔ ∀ i, 1 ≤ r i ∧ r i ≤ t := by
  simp [T]

theorem mx_le {n t : ℕ} {r : Fin n → ℕ} : mx r ≤ t ↔ ∀ i, r i ≤ t := by
  simp [mx, Finset.sup_le_iff]

theorem a_eq_F {n : ℕ} (hn : 0 < n) :
    (a n : ℤ) = ∑ k ∈ Icc 1 n, ((F n (n + 1 - k) k : ℤ) - F n (n - k) k) := by
  classical
  have h1 : a n = ((rolls n).filter (fun r => n - mx r < c1 r)).card := by
    rw [a]; congr 1; exact filter_congr (fun r hr => sel_iff hn hr)
  rw [h1, card_eq_sum_card_fiberwise (f := fun r => n + 1 - mx r) (t := Icc 1 n)]
  · push_cast
    apply sum_congr rfl
    intro k hk
    simp only [mem_Icc] at hk
    have hsub : (T n (n - k)).filter (fun r => k ≤ c1 r) ⊆ (T n (n + 1 - k)).filter (fun r => k ≤ c1 r) := by
      intro r hr
      simp only [mem_filter, mem_T] at hr ⊢
      exact ⟨fun i => ⟨(hr.1 i).1, by have := (hr.1 i).2; omega⟩, hr.2⟩
    have hset : ((rolls n).filter (fun r => n - mx r < c1 r)).filter (fun r => n + 1 - mx r = k) =
        (T n (n + 1 - k)).filter (fun r => k ≤ c1 r) \ (T n (n - k)).filter (fun r => k ≤ c1 r) := by
      ext r
      simp only [mem_filter, mem_sdiff, mem_T, rolls, Fintype.mem_piFinset, mem_Icc]
      have e1 := mx_le (r := r) (t := n + 1 - k)
      have e2 := mx_le (r := r) (t := n - k)
      constructor
      · rintro ⟨⟨hr, hlt⟩, hk'⟩
        have hm1 : mx r ≤ n + 1 - k := by omega
        have hm2 : ¬ mx r ≤ n - k := by omega
        refine ⟨⟨fun i => ⟨(hr i).1, e1.1 hm1 i⟩, by omega⟩, fun h => hm2 (e2.2 fun i => (h.1 i).2)⟩
      · rintro ⟨⟨hr, hc⟩, hnot⟩
        have hm1 : mx r ≤ n + 1 - k := e1.2 fun i => (hr i).2
        have hm2 : ¬ mx r ≤ n - k := fun h => hnot ⟨fun i => ⟨(hr i).1, e2.1 h i⟩, hc⟩
        exact ⟨⟨fun i => ⟨(hr i).1, by have := (hr i).2; omega⟩, by omega⟩, by omega⟩
    rw [hset]
    have := card_sdiff_add_card_eq_card hsub
    unfold F; omega
  · intro r hr0
    have hr := Finset.mem_filter.1 (show r ∈ (rolls n).filter (fun r => n - mx r < c1 r) from hr0)
    simp only [rolls, Fintype.mem_piFinset, mem_Icc] at hr
    have hmx1 : 1 ≤ mx r := le_trans (hr.1 ⟨0, hn⟩).1 (le_sup (f := r) (mem_univ _))
    have hmx2 : mx r ≤ n := mx_le.2 fun i => (hr.1 i).2
    simp only [coe_Icc, Set.mem_Icc, mem_Icc]; omega

/-- The entry's conjectured formula (in `ℤ`). -/
def conj (n : ℕ) : ℤ :=
  (∑ k ∈ Icc 1 n, (((n : ℤ) - k + 1) ^ n
      - ∑ j ∈ range k, (n.choose j : ℤ) * ((n : ℤ) - k) ^ (n - j)
      - ((n : ℤ) - k) ^ n
      + ∑ j ∈ range k, (n.choose j : ℤ) * ((n : ℤ) - k - 1) ^ (n - j))) + 1

theorem alt_sum {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ range n, (n.choose j : ℤ) * (-1) ^ (n - j) = -1 := by
  have h := (add_pow (1 : ℤ) (-1) n).symm
  rw [show (1 : ℤ) + -1 = 0 by norm_num, zero_pow hn.ne', sum_range_succ] at h
  simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one] at h
  rw [← sub_eq_zero, sub_neg_eq_add, ← h]
  congr 1
  apply sum_congr rfl; intro j _; ring

/-- **The conjecture of A386642.** -/
theorem a_eq_conj (n : ℕ) (hn : 0 < n) : (a n : ℤ) = conj n := by
  rw [a_eq_F hn, conj]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
  have hlast : ((F (m + 1) (m + 1 + 1 - (m + 1)) (m + 1) : ℤ) - F (m + 1) (m + 1 - (m + 1)) (m + 1)) = 1 := by
    rw [show m + 1 + 1 - (m + 1) = 1 by omega, Nat.sub_self, F_zero hn, F_eq le_rfl]
    simp only [Nat.cast_one, sub_self, one_pow, Nat.cast_zero, sub_zero]
    rw [sum_eq_zero (fun j hj => by
      simp only [mem_range] at hj; rw [zero_pow (by omega), zero_mul])]
    simp
  have hlast' : (((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) + 1) ^ (m + 1)
      - ∑ j ∈ range (m + 1), ((m + 1).choose j : ℤ) * (((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) ^ (m + 1 - j)
      - (((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) ^ (m + 1)
      + ∑ j ∈ range (m + 1), ((m + 1).choose j : ℤ) * (((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) - 1) ^ (m + 1 - j)
      = 0 := by
    simp only [sub_self, zero_add, one_pow, zero_sub]
    rw [alt_sum hn, sum_eq_zero]
    · ring
    · intro j hj; simp only [mem_range] at hj; rw [zero_pow (by omega), mul_zero]
  rw [hlast, hlast', add_zero]
  refine congrArg (· + 1) (sum_congr rfl fun k hk => ?_)
  simp only [mem_Icc] at hk
  rw [F_eq (by omega), F_eq (by omega)]
  rw [show ((m + 1 + 1 - k : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - k + 1 by push_cast [show k ≤ m + 1 + 1 by omega]; omega,
    show ((m + 1 - k : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - k by push_cast [show k ≤ m + 1 by omega]; omega]
  simp only [mul_comm ((_ : ℤ) ^ _) ((Nat.choose _ _ : ℕ) : ℤ)]
  ring_nf

end A386642

#print axioms A386642.a_eq_conj
