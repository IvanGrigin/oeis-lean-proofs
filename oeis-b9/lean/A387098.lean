import Mathlib

/-!
# OEIS A387098

`T(n,k)` = number of ways to place `k` non-attacking kings in each row and each column of an
`n × n` board.  Conjecture of the entry: `T(n,k) = 0` for `n < 4k`, except `T(1,1) = 1`
(this is why the rows of the triangle stop at `k = floor(n/4) + [n=1]`).

Proof: in two adjacent rows the `2k` occupied columns are pairwise at distance `≥ 2`, so
`2·(2k) ≤ n + 1`.  If `n = 4k - 1` the occupied columns of every pair of adjacent rows are exactly
the even ones, so column 1 is empty, contradicting `k ≥ 1`.
-/

open Finset

namespace A387098

/-- Two cells attack each other (as kings) or coincide. -/
def Near (p q : ℕ × ℕ) : Prop := p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1

/-- A valid placement on the `n × n` board (cells `(row, column)` in `[0,n)²`). -/
def Valid (n k : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ i < n, (S.filter (fun p => p.1 = i)).card = k) ∧
  (∀ j < n, (S.filter (fun p => p.2 = j)).card = k) ∧
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ Near p q)

open Classical in
/-- The entry. -/
noncomputable def T (n k : ℕ) : ℕ := ((range n ×ˢ range n).powerset.filter (Valid n k)).card

/-- Packing: a set of positions in `[0,n)` pairwise at distance `≥ 2`. -/
theorem packing {n : ℕ} {C : Finset ℕ} (hC : ∀ a ∈ C, a < n)
    (hgap : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → a + 2 ≤ b ∨ b + 2 ≤ a) :
    2 * C.card ≤ n + 1 ∧ (2 * C.card = n + 1 → ∀ a ∈ C, a % 2 = 0) := by
  have hinj : ∀ (f : ℕ → ℕ), (∀ a b, a + 2 ≤ b → f a < f b) → Set.InjOn f C := by
    intro f hf a ha b hb hab
    by_contra hne
    rcases hgap a ha b hb hne with h | h
    · exact absurd hab (hf a b h).ne
    · exact absurd hab (hf b a h).ne'
  have i1 := hinj (· / 2) (fun a b h => by omega)
  have i2 := hinj (fun a => (a + 1) / 2) (fun a b h => by omega)
  have s1 : C.image (· / 2) ⊆ range ((n + 1) / 2) := by
    intro x hx; simp only [mem_image] at hx; obtain ⟨a, ha, rfl⟩ := hx
    have := hC a ha; simp; omega
  have c1 := card_le_card s1
  rw [card_image_of_injOn i1, card_range] at c1
  refine ⟨by omega, fun heq a ha => ?_⟩
  set m := (n + 1) / 2
  have s2 : C.image (fun a => (a + 1) / 2) ⊆ range m := by
    intro x hx; simp only [mem_image] at hx; obtain ⟨a, ha, rfl⟩ := hx
    have := hC a ha; simp; omega
  have e1 : C.image (· / 2) = range m :=
    eq_of_subset_of_card_le s1 (by rw [card_image_of_injOn i1, card_range]; omega)
  have e2 : C.image (fun a => (a + 1) / 2) = range m :=
    eq_of_subset_of_card_le s2 (by rw [card_image_of_injOn i2, card_range]; omega)
  have h1 := sum_image (f := id) i1
  have h2 := sum_image (f := id) i2
  rw [e1] at h1; rw [e2] at h2
  have hsum : ∑ x ∈ C, (x + 1) / 2 = ∑ x ∈ C, (x / 2 + x % 2) :=
    sum_congr rfl (fun x _ => by omega)
  rw [sum_add_distrib] at hsum
  simp only [id] at h1 h2
  have h0 : ∑ x ∈ C, x % 2 = 0 := by omega
  exact (sum_eq_zero_iff.1 h0) a ha

/-- Columns occupied in row `i`. -/
def cols (S : Finset (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (S.filter (fun p => p.1 = i)).image Prod.snd

theorem mem_cols {S : Finset (ℕ × ℕ)} {i a : ℕ} : a ∈ cols S i ↔ (i, a) ∈ S := by
  simp only [cols, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨r, c⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(i, a), ⟨h, rfl⟩, rfl⟩

theorem card_cols {S : Finset (ℕ × ℕ)} (i : ℕ) : (cols S i).card = (S.filter (fun p => p.1 = i)).card := by
  apply card_image_of_injOn
  rintro ⟨r, c⟩ h ⟨r', c'⟩ h' he
  simp only [coe_filter, Set.mem_setOf_eq] at h h'
  simp only at he
  rw [Prod.mk.injEq]; exact ⟨h.2.trans h'.2.symm, he⟩

/-- Two adjacent rows: their columns form a packing of size `2k`. -/
theorem two_rows {n k : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ range n ×ˢ range n) (hV : Valid n k S)
    {i : ℕ} (hi : i + 1 < n) :
    2 * (cols S i ∪ cols S (i + 1)).card ≤ n + 1 ∧
    (2 * (cols S i ∪ cols S (i + 1)).card = n + 1 → ∀ a ∈ cols S i ∪ cols S (i + 1), a % 2 = 0) ∧
    (cols S i ∪ cols S (i + 1)).card = 2 * k := by
  obtain ⟨hrow, _, hnear⟩ := hV
  have hcol : ∀ r a, (r, a) ∈ S → a < n := fun r a h => by
    have := hS h; simp at this; exact this.2
  have hdisj : Disjoint (cols S i) (cols S (i + 1)) := by
    rw [disjoint_left]; intro a h1 h2
    rw [mem_cols] at h1 h2
    exact hnear _ h1 _ h2 (by simp) (by simp only [Near]; omega)
  have hc : (cols S i ∪ cols S (i + 1)).card = 2 * k := by
    rw [card_union_of_disjoint hdisj, card_cols, card_cols, hrow i (by omega), hrow (i + 1) hi]; ring
  have hp := packing (n := n) (C := cols S i ∪ cols S (i + 1))
    (fun a ha => by
      rcases mem_union.1 ha with h | h <;> rw [mem_cols] at h <;> exact hcol _ _ h)
    (fun a ha b hb hab => by
      have key : ∀ r s, (r, a) ∈ S → (s, b) ∈ S → r ≤ s + 1 → s ≤ r + 1 → a + 2 ≤ b ∨ b + 2 ≤ a := by
        intro r s hra hsb h1 h2
        have := hnear _ hra _ hsb (by simp [hab])
        simp only [Near, not_and_or, not_le] at this
        omega
      rcases mem_union.1 ha with h | h <;> rcases mem_union.1 hb with h' | h' <;>
        rw [mem_cols] at h h' <;> exact key _ _ h h' (by omega) (by omega))
  exact ⟨hp.1, hp.2, hc⟩

/-- **Conjecture of A387098**: `T(n,k) = 0` for `1 ≤ n < 4k`, except `T(1,1)`. -/
theorem T_zero {n k : ℕ} (hn : 1 ≤ n) (hnk : n < 4 * k) (hex : ¬ (n = 1 ∧ k = 1)) : T n k = 0 := by
  classical
  rw [T, card_eq_zero, filter_eq_empty_iff]
  intro S hS hV
  rw [mem_powerset] at hS
  have hk : 1 ≤ k := by omega
  have hcol : ∀ r a, (r, a) ∈ S → r < n ∧ a < n := fun r a h => by
    have := hS h; simp at this; exact this
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · -- n = 1: one row holds at most one king
    have : n = 1 := by omega
    subst this
    have hr := hV.1 0 (by omega)
    have : (S.filter (fun p => p.1 = 0)).card ≤ 1 := by
      rw [← card_cols]
      calc (cols S 0).card ≤ (range 1).card := card_le_card (fun a ha => by
            rw [mem_cols] at ha; simpa using (hcol _ _ ha).2)
        _ = 1 := by simp
    omega
  · obtain ⟨p1, -, p3⟩ := two_rows hS hV (i := 0) (by omega)
    have hn' : n = 4 * k - 1 := by omega
    -- every king is in an even column
    have heven : ∀ r a, (r, a) ∈ S → a % 2 = 0 := by
      intro r a h
      have hr := (hcol r a h).1
      rcases Nat.lt_or_ge (r + 1) n with h1 | h1
      · obtain ⟨_, q2, q3⟩ := two_rows hS hV (i := r) h1
        exact q2 (by omega) a (mem_union_left _ (mem_cols.2 h))
      · obtain ⟨_, q2, q3⟩ := two_rows hS hV (i := r - 1) (by omega)
        exact q2 (by omega) a (mem_union_right _ (mem_cols.2 (by rwa [show r - 1 + 1 = r by omega])))
    have hc1 := hV.2.1 1 (by omega)
    have : (S.filter (fun p => p.2 = 1)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro ⟨r, a⟩ h ha
      simp only at ha; subst ha
      have := heven r 1 h; omega
    omega

end A387098

#print axioms A387098.T_zero
