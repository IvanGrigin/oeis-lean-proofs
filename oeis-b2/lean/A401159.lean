/-
OEIS A401159: binary n × m matrices with at most two 1's in every row and every column.

  `T_two`        : T(n,2) = (1 + n + C(n,2))^2
  `T_three`      : T(n,3) + n^4 = (1 + n + C(n,2))^3 + C(n,2)
  `T_two_poly`   : 4 T(n,2) = (n^2 + n + 2)^2                      (that is, A086601)
  `T_three_poly` : 8 T(n,3) = n^6 + 3n^5 + n^4 + 13n^3 + 22n^2 + 8n + 8

A matrix is identified with the tuple of its columns, each column being the set of rows
that carry a 1 (`colEquiv`).
-/
import Mathlib

open Finset

namespace A401159

/-! ### Sets of at most two elements -/

theorem card_small (α : Type*) [DecidableEq α] (s : Finset α) :
    #(s.powerset.filter (fun t => #t ≤ 2)) = 1 + #s + (#s).choose 2 := by
  have hmaps : Set.MapsTo (fun t : Finset α => #t)
      ↑(s.powerset.filter (fun t => #t ≤ 2)) ↑(range 3) := by
    intro t ht
    have := (mem_filter.mp (mem_coe.mp ht)).2
    exact mem_coe.mpr (mem_range.mpr (by show #t < 3; omega))
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ k ∈ range 3,
      #((s.powerset.filter (fun t => #t ≤ 2)).filter (fun t => #t = k)) = (#s).choose k := by
    intro k hk
    have hk3 : k < 3 := mem_range.mp hk
    rw [← card_powersetCard, powersetCard_eq_filter]
    congr 1
    ext t
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  rw [sum_congr rfl hfib, sum_range_succ, sum_range_succ, sum_range_one, Nat.choose_zero_right,
    Nat.choose_one_right]

/-- The possible columns: sets of at most two rows. -/
def cols (n : ℕ) : Finset (Finset (Fin n)) := univ.filter (fun t => #t ≤ 2)

theorem card_cols (n : ℕ) : #(cols n) = 1 + n + n.choose 2 := by
  have h := card_small (Fin n) (univ : Finset (Fin n))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  exact h

/-- Exactly `n` columns contain a given row. -/
theorem card_cols_mem (n : ℕ) (i : Fin n) : #((cols n).filter (fun t => i ∈ t)) = n := by
  have hsplit := card_filter_add_card_filter_not (s := cols n) (p := fun t => i ∈ t)
  have hnot : (cols n).filter (fun t => ¬ i ∈ t) =
      ((univ.erase i).powerset).filter (fun t => #t ≤ 2) := by
    ext t
    simp only [cols, mem_filter, mem_univ, true_and, mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun h => h2 (h ▸ hx), mem_univ x⟩, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h => (mem_erase.mp (h1 h)).1 rfl⟩
  rw [hnot, card_small, card_cols, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin] at hsplit
  have hn : 0 < n := i.pos
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hsplit
  have hc : (k + 1).choose 2 = k + k.choose 2 := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
  omega

/-! ### Triples of columns -/

/-- All triples of columns. -/
def P (n : ℕ) : Finset (Fin 3 → Finset (Fin n)) := Fintype.piFinset (fun _ => cols n)

/-- The rows lying in all three columns. -/
def inter3 {n : ℕ} (S : Fin 3 → Finset (Fin n)) : Finset (Fin n) := S 0 ∩ S 1 ∩ S 2

theorem mem_inter3 {n : ℕ} {S : Fin 3 → Finset (Fin n)} {i : Fin n} :
    i ∈ inter3 S ↔ ∀ j, i ∈ S j := by
  constructor
  · intro h j
    simp only [inter3, mem_inter] at h
    fin_cases j
    exacts [h.1.1, h.1.2, h.2]
  · intro h
    simp only [inter3, mem_inter]
    exact ⟨⟨h 0, h 1⟩, h 2⟩

theorem inter3_subset {n : ℕ} (S : Fin 3 → Finset (Fin n)) (j : Fin 3) : inter3 S ⊆ S j :=
  fun _ hi => mem_inter3.mp hi j

theorem card_inter3_le {n : ℕ} {S : Fin 3 → Finset (Fin n)} (hS : S ∈ P n) : #(inter3 S) ≤ 2 := by
  have h0 : S 0 ∈ cols n := Fintype.mem_piFinset.mp hS 0
  exact (card_le_card (inter3_subset S 0)).trans (mem_filter.mp h0).2

theorem card_P (n : ℕ) : #(P n) = (1 + n + n.choose 2) ^ 3 := by
  rw [P, Fintype.card_piFinset]
  simp [card_cols]

theorem card_P_mem (n : ℕ) (i : Fin n) : #((P n).filter (fun S => i ∈ inter3 S)) = n ^ 3 := by
  have h : (P n).filter (fun S => i ∈ inter3 S) =
      Fintype.piFinset (fun _ : Fin 3 => (cols n).filter (fun t => i ∈ t)) := by
    ext S
    simp only [P, mem_filter, Fintype.mem_piFinset, mem_inter3]
    constructor
    · rintro ⟨h1, h2⟩ j
      exact ⟨h1 j, h2 j⟩
    · intro h
      exact ⟨fun j => (h j).1, fun j => (h j).2⟩
  rw [h, Fintype.card_piFinset]
  simp [card_cols_mem]

/-- Double counting of the pairs (triple, common row). -/
theorem sum_inter (n : ℕ) : ∑ S ∈ P n, #(inter3 S) = n ^ 4 := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (S : Fin 3 → Finset (Fin n)) (i : Fin n) => i ∈ inter3 S) (s := P n) (t := univ)
  have hL : ∀ S ∈ P n, #(bipartiteAbove
      (fun (S : Fin 3 → Finset (Fin n)) (i : Fin n) => i ∈ inter3 S) univ S) = #(inter3 S) := by
    intro S _
    congr 1
    ext i
    simp [bipartiteAbove]
  have hR : ∀ i ∈ (univ : Finset (Fin n)), #(bipartiteBelow
      (fun (S : Fin 3 → Finset (Fin n)) (i : Fin n) => i ∈ inter3 S) (P n) i) = n ^ 3 := by
    intro i _
    simpa [bipartiteBelow] using card_P_mem n i
  rw [sum_congr rfl hL, sum_congr rfl hR, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [h]
  ring

/-- Triples whose three columns share two rows: all three columns equal one two-element set. -/
theorem card_two (n : ℕ) : #((P n).filter (fun S => #(inter3 S) = 2)) = n.choose 2 := by
  have hcard : #(powersetCard 2 (univ : Finset (Fin n))) = n.choose 2 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hcard]
  have key : ∀ S ∈ (P n).filter (fun S => #(inter3 S) = 2), ∀ j, S j = inter3 S := by
    intro S hS j
    obtain ⟨hP, h2⟩ := mem_filter.mp hS
    have hj : S j ∈ cols n := Fintype.mem_piFinset.mp hP j
    exact (eq_of_subset_of_card_le (inter3_subset S j)
      (by rw [h2]; exact (mem_filter.mp hj).2)).symm
  refine card_bij (fun S _ => S 0) ?_ ?_ ?_
  · intro S hS
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [key S hS 0]; exact (mem_filter.mp hS).2⟩
  · intro S hS S' hS' h
    funext j
    rw [key S hS j, key S' hS' j, ← key S hS 0, ← key S' hS' 0]
    exact h
  · intro T hT
    have hT2 : #T = 2 := (mem_powersetCard.mp hT).2
    have hI : inter3 (fun _ : Fin 3 => T) = T := by simp [inter3]
    exact ⟨fun _ => T, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun _ => mem_filter.mpr ⟨mem_univ _, by omega⟩), by rw [hI]; exact hT2⟩, rfl⟩

/-- The number of triples of columns without a common row. -/
theorem count_good (n : ℕ) :
    #((P n).filter (fun S => inter3 S = ∅)) + n ^ 4 = (1 + n + n.choose 2) ^ 3 + n.choose 2 := by
  have hmaps : ∀ S ∈ P n, #(inter3 S) ∈ range 3 := fun S hS =>
    mem_range.mpr (by have := card_inter3_le hS; omega)
  have h1 : #(P n) = ∑ k ∈ range 3, #((P n).filter (fun S => #(inter3 S) = k)) :=
    card_eq_sum_card_fiberwise (fun S hS => mem_coe.mpr (hmaps S (mem_coe.mp hS)))
  have h2 := sum_fiberwise_of_maps_to hmaps (fun S => #(inter3 S))
  have h3 : ∀ k ∈ range 3, ∑ S ∈ (P n).filter (fun S => #(inter3 S) = k), #(inter3 S) =
      k * #((P n).filter (fun S => #(inter3 S) = k)) := by
    intro k _
    rw [sum_congr rfl (fun S hS => (mem_filter.mp hS).2), sum_const, smul_eq_mul, mul_comm]
  rw [sum_congr rfl h3, sum_inter] at h2
  rw [card_P] at h1
  simp only [sum_range_succ, sum_range_zero, zero_add, zero_mul, one_mul] at h1 h2
  have h0 : (P n).filter (fun S => inter3 S = ∅) = (P n).filter (fun S => #(inter3 S) = 0) := by
    ext S
    simp [card_eq_zero]
  rw [h0]
  have h4 := card_two n
  omega

/-! ### Binary matrices -/

/-- Every row and every column of `A` has at most two 1's. -/
def Ok (n m : ℕ) (A : Fin n → Fin m → Bool) : Prop :=
  (∀ i, #(univ.filter (fun j => A i j = true)) ≤ 2) ∧
    (∀ j, #(univ.filter (fun i => A i j = true)) ≤ 2)

instance (n m : ℕ) : DecidablePred (Ok n m) := fun A => by unfold Ok; infer_instance

/-- **T(n,m)** of A401159. -/
def T (n m : ℕ) : ℕ := #(univ.filter (Ok n m))

/-- The same condition for the tuple of columns. -/
def Ok' (n m : ℕ) (S : Fin m → Finset (Fin n)) : Prop :=
  (∀ i, #(univ.filter (fun j => i ∈ S j)) ≤ 2) ∧ (∀ j, #(S j) ≤ 2)

instance (n m : ℕ) : DecidablePred (Ok' n m) := fun S => by unfold Ok'; infer_instance

/-- A matrix as the tuple of its columns. -/
def colEquiv (n m : ℕ) : (Fin n → Fin m → Bool) ≃ (Fin m → Finset (Fin n)) where
  toFun A := fun j => univ.filter (fun i => A i j = true)
  invFun S := fun i j => decide (i ∈ S j)
  left_inv A := by funext i j; simp
  right_inv S := by funext j; ext i; simp

theorem ok_iff (n m : ℕ) (A : Fin n → Fin m → Bool) : Ok n m A ↔ Ok' n m (colEquiv n m A) := by
  simp [Ok, Ok', colEquiv]

theorem T_eq (n m : ℕ) : T n m = #(univ.filter (Ok' n m)) := by
  unfold T
  exact card_equiv (colEquiv n m) (fun A => by
    simp only [mem_filter, mem_univ, true_and]
    exact ok_iff n m A)

/-! ### Two columns -/

theorem ok'_two {n : ℕ} (S : Fin 2 → Finset (Fin n)) : Ok' n 2 S ↔ ∀ j, S j ∈ cols n := by
  simp only [Ok', cols, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun i => (card_le_univ _).trans (by simp), h⟩

/-- **A401159, first conjecture**: `T(n,2) = (1 + n + C(n,2))²`. -/
theorem T_two (n : ℕ) : T n 2 = (1 + n + n.choose 2) ^ 2 := by
  rw [T_eq]
  have h : univ.filter (Ok' n 2) = Fintype.piFinset (fun _ : Fin 2 => cols n) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ok'_two S
  rw [h, Fintype.card_piFinset]
  simp [card_cols]

/-! ### Three columns -/

theorem row_three {n : ℕ} (S : Fin 3 → Finset (Fin n)) (i : Fin n) :
    #(univ.filter (fun j => i ∈ S j)) ≤ 2 ↔ i ∉ inter3 S := by
  rw [mem_inter3]
  have hle : #(univ.filter (fun j : Fin 3 => i ∈ S j)) ≤ 3 := (card_le_univ _).trans (by simp)
  constructor
  · intro h hall
    have e : univ.filter (fun j : Fin 3 => i ∈ S j) = univ := filter_eq_self.mpr (fun j _ => hall j)
    rw [e] at h
    simp at h
  · intro h
    by_contra hc
    have h3 : #(univ.filter (fun j : Fin 3 => i ∈ S j)) = Fintype.card (Fin 3) := by
      rw [Fintype.card_fin]; omega
    have e := eq_univ_of_card _ h3
    have hj : ∀ j, j ∈ univ.filter (fun j : Fin 3 => i ∈ S j) := fun j => by
      rw [e]; exact mem_univ j
    exact h (fun j => (mem_filter.mp (hj j)).2)

theorem ok'_three {n : ℕ} (S : Fin 3 → Finset (Fin n)) :
    Ok' n 3 S ↔ S ∈ P n ∧ inter3 S = ∅ := by
  simp only [Ok', P, Fintype.mem_piFinset, cols, mem_filter, mem_univ, true_and, row_three,
    eq_empty_iff_forall_notMem]
  tauto

/-- **A401159, second conjecture** in subtraction-free form:
`T(n,3) + n⁴ = (1 + n + C(n,2))³ + C(n,2)`. -/
theorem T_three (n : ℕ) : T n 3 + n ^ 4 = (1 + n + n.choose 2) ^ 3 + n.choose 2 := by
  rw [T_eq]
  have h : univ.filter (Ok' n 3) = (P n).filter (fun S => inter3 S = ∅) := by
    ext S
    simp only [mem_filter, mem_univ, true_and]
    exact ok'_three S
  rw [h]
  exact count_good n

/-! ### The polynomial forms stated in the entry -/

theorem choose_two_int (n : ℕ) : (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * n - n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    push_cast
    linear_combination ih

/-- `T(n,2) = (1 + n(n+1)/2)²`, that is `A086601(n)`. -/
theorem T_two_poly (n : ℕ) : (4 : ℤ) * (T n 2 : ℤ) = ((n : ℤ) ^ 2 + n + 2) ^ 2 := by
  rw [T_two]
  push_cast
  have h := choose_two_int n
  have e : (4 : ℤ) * (1 + n + (n.choose 2 : ℤ)) ^ 2 = (2 + 2 * n + 2 * (n.choose 2 : ℤ)) ^ 2 := by
    ring
  rw [e, h]
  ring

/-- `T(n,3) = 1 + n + 11n²/4 + 13n³/8 + n⁴/8 + 3n⁵/8 + n⁶/8`, cleared of denominators. -/
theorem T_three_poly (n : ℕ) : (8 : ℤ) * (T n 3 : ℤ) =
    (n : ℤ) ^ 6 + 3 * n ^ 5 + n ^ 4 + 13 * n ^ 3 + 22 * n ^ 2 + 8 * n + 8 := by
  have hZ : (T n 3 : ℤ) + (n : ℤ) ^ 4 = (1 + n + (n.choose 2 : ℤ)) ^ 3 + (n.choose 2 : ℤ) := by
    exact_mod_cast T_three n
  have hc := choose_two_int n
  have e : (8 : ℤ) * ((1 + n + (n.choose 2 : ℤ)) ^ 3 + (n.choose 2 : ℤ)) =
      (2 + 2 * n + 2 * (n.choose 2 : ℤ)) ^ 3 + 4 * (2 * (n.choose 2 : ℤ)) := by ring
  have h8 : (8 : ℤ) * (T n 3 : ℤ) =
      (2 + 2 * n + 2 * (n.choose 2 : ℤ)) ^ 3 + 4 * (2 * (n.choose 2 : ℤ)) - 8 * (n : ℤ) ^ 4 := by
    linarith
  rw [h8, hc]
  ring

end A401159

#print axioms A401159.T_two_poly
#print axioms A401159.T_three_poly
