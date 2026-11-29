import Mathlib

/-!
# OEIS A394694

`a(n)` = number of occurrences of `n` in the triangle A081493, `T(i,j) = i + (i-1)(j-1)`,
`1 ≤ j ≤ i`.  Conjecture of the entry: `a(n) = d(n-1)/2 + e(n)` with `e(n) = 1/2` if `n-1` is a
square, `1` if `n-1` is pronic, `0` otherwise; i.e. (for `n ≥ 2`)
`2 a(n) = d(n-1) + [n-1 square] + 2 [n-1 pronic]`.
-/

open Finset

namespace A394694

/-- The entry: occurrences of `n` in the triangle (every entry `T(i,j) ≥ i`, so `i ≤ n`). -/
def a (n : ℕ) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.2 ≤ p.1 ∧ p.1 + (p.1 - 1) * (p.2 - 1) = n)).card

theorem a_eq_div {N : ℕ} (hN : 0 < N) :
    a (N + 1) = (N.divisors.filter (fun j => j * j ≤ N + j)).card := by
  apply Finset.card_bij' (fun p _ => p.2) (fun j _ => (N / j + 1, j))
  · rintro ⟨i, j⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hi1, _⟩, hj1, _⟩, hji, he⟩ := hp
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj1
    simp only [add_tsub_cancel_left] at he
    have hN' : N = i * (1 + j) := by nlinarith
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨⟨⟨i, by rw [hN']; ring⟩, by omega⟩, ?_⟩
    rw [hN']; nlinarith
  · intro j hj
    simp only [mem_filter, Nat.mem_divisors] at hj
    obtain ⟨⟨⟨q, hq⟩, _⟩, hle⟩ := hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
    have hdiv : N / j = q := by rw [hq, Nat.mul_div_cancel_left _ hj0]
    simp only [mem_filter, mem_product, mem_Icc, hdiv]
    have hjq : j ≤ q + 1 := by
      by_contra h
      have : (q + 1) * j < j * j := by nlinarith
      nlinarith
    have hqN : q ≤ N := by rw [hq]; nlinarith
    have hjN : j ≤ N := by rw [hq]; nlinarith [Nat.pos_of_ne_zero (show q ≠ 0 by rintro rfl; simp at hq; omega)]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, hjq, ?_⟩
    simp only [add_tsub_cancel_right]
    rw [hq]
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj0.ne'
    simp only [add_tsub_cancel_right]; ring
  · rintro ⟨i, j⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hi1, _⟩, hj1, _⟩, _, he⟩ := hp
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj1
    simp only [add_tsub_cancel_left] at he
    have hN' : N = i * (1 + j) := by nlinarith
    rw [hN', Nat.mul_div_cancel _ (by omega)]
    ext <;> simp <;> ring
  · intro j _; rfl

theorem card_lt_eq_card_gt {N : ℕ} (hN : 0 < N) :
    (N.divisors.filter (fun j => j * j < N)).card = (N.divisors.filter (fun j => N < j * j)).card := by
  apply Finset.card_bij' (fun j _ => N / j) (fun j _ => N / j)
  · intro j hj
    simp only [mem_filter, Nat.mem_divisors] at hj ⊢
    obtain ⟨⟨⟨q, hq⟩, _⟩, hlt⟩ := hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
    rw [hq, Nat.mul_div_cancel_left _ hj0]
    refine ⟨⟨⟨j, by ring⟩, by rw [← hq]; omega⟩, ?_⟩
    have : j < q := by nlinarith
    nlinarith
  · intro j hj
    simp only [mem_filter, Nat.mem_divisors] at hj ⊢
    obtain ⟨⟨⟨q, hq⟩, _⟩, hlt⟩ := hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
    rw [hq, Nat.mul_div_cancel_left _ hj0]
    refine ⟨⟨⟨j, by ring⟩, by rw [← hq]; omega⟩, ?_⟩
    have : q < j := by nlinarith
    nlinarith
  · intro j hj
    simp only [mem_filter, Nat.mem_divisors] at hj
    exact Nat.div_div_self hj.1.1 (by omega)
  · intro j hj
    simp only [mem_filter, Nat.mem_divisors] at hj
    exact Nat.div_div_self hj.1.1 (by omega)

/-- The number of `t` with `t * t = N` (0 or 1). -/
theorem card_sq {N : ℕ} (hN : 0 < N) :
    (N.divisors.filter (fun j => j * j = N)).card = if ∃ t ≤ N, t * t = N then 1 else 0 := by
  split_ifs with h
  · obtain ⟨t, -, ht⟩ := h
    rw [card_eq_one]; refine ⟨t, ?_⟩
    ext j; simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨_, hj⟩; rw [← ht] at hj; exact Nat.mul_self_inj.1 hj
    · rintro rfl
      refine ⟨⟨⟨j, ht.symm⟩, ?_⟩, ht⟩
      omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro j hj hjj
    exact h ⟨j, Nat.divisor_le hj, hjj⟩

theorem card_pronic {N : ℕ} (hN : 0 < N) :
    (N.divisors.filter (fun j => N < j * j ∧ j * j ≤ N + j)).card =
      if ∃ t ≤ N, t * (t + 1) = N then 1 else 0 := by
  have key : ∀ j ∈ N.divisors, (N < j * j ∧ j * j ≤ N + j ↔ 1 ≤ j ∧ (j - 1) * j = N) := by
    intro j hj
    rw [Nat.mem_divisors] at hj
    obtain ⟨⟨q, hq⟩, _⟩ := hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj0.ne'
    simp only [add_tsub_cancel_right]
    subst hq
    constructor
    · rintro ⟨h1, h2⟩
      have : q < j' + 1 := by nlinarith
      have : j' + 1 ≤ q + 1 := by nlinarith
      have : q = j' := by omega
      subst this; exact ⟨by omega, by ring⟩
    · rintro ⟨_, h⟩
      have : q = j' := by nlinarith
      subst this; constructor <;> nlinarith
  split_ifs with h
  · obtain ⟨t, -, ht⟩ := h
    rw [card_eq_one]; refine ⟨t + 1, ?_⟩
    ext j; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hj, hc⟩
      obtain ⟨h1, h2⟩ := (key j hj).1 hc
      rw [← ht] at h2
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le h1
      simp only [add_tsub_cancel_left] at h2
      have : j' = t := by
        rcases lt_trichotomy j' t with h | h | h
        · have : j' * (1 + j') < t * (t + 1) := by nlinarith
          omega
        · exact h
        · have : t * (t + 1) < j' * (1 + j') := by nlinarith
          omega
      omega
    · rintro rfl
      have hd : t + 1 ∈ N.divisors := Nat.mem_divisors.2 ⟨⟨t, by rw [← ht]; ring⟩, by omega⟩
      exact ⟨hd, (key _ hd).2 ⟨by omega, by simp [← ht, mul_comm]⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro j hj hc
    obtain ⟨h1, h2⟩ := (key j hj).1 hc
    exact h ⟨j - 1, by have := Nat.divisor_le hj; omega, by
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le h1; simp only [add_tsub_cancel_left] at h2 ⊢
      rw [← h2]; ring⟩

/-- **Conjecture of A394694**: `2 a(n) = d(n-1) + [n-1 square] + 2 [n-1 pronic]` for `n ≥ 2`. -/
theorem conj {n : ℕ} (hn : 2 ≤ n) :
    2 * a n = (n - 1).divisors.card + (if ∃ t ≤ n - 1, t * t = n - 1 then 1 else 0) +
      2 * (if ∃ t ≤ n - 1, t * (t + 1) = n - 1 then 1 else 0) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : 0 < N := by omega
  simp only [add_tsub_cancel_right]
  rw [a_eq_div hN, ← card_sq hN, ← card_pronic hN]
  have h1 := card_lt_eq_card_gt hN
  set D := N.divisors
  have split : ∀ (p q r : ℕ → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r],
      (∀ x, r x ↔ p x ∨ q x) → (∀ x, p x → ¬ q x) →
      (D.filter r).card = (D.filter p).card + (D.filter q).card := by
    intro p q r _ _ _ h hd
    rw [← card_union_of_disjoint (disjoint_filter.2 fun x _ => hd x), ← filter_or]
    congr 1; exact filter_congr (fun x _ => h x)
  have hD0 : D.card = (D.filter (fun j => j * j ≤ N)).card + (D.filter (fun j => N < j * j)).card := by
    rw [← split (fun j => j * j ≤ N) (fun j => N < j * j) (fun _ => True) (fun x => by simp; omega)
      (fun x h1 h2 => by omega), filter_true]
  have hD1 := split (fun j => j * j < N) (fun j => j * j = N) (fun j => j * j ≤ N)
    (fun x => by omega) (fun x h1 h2 => by omega)
  have hgt := split (fun j => N < j * j ∧ j * j ≤ N + j) (fun j => N + j < j * j) (fun j => N < j * j)
    (fun x => by omega) (fun x h1 h2 => by omega)
  have hle := split (fun j => j * j ≤ N) (fun j => N < j * j ∧ j * j ≤ N + j) (fun j => j * j ≤ N + j)
    (fun x => by omega) (fun x h1 h2 => by omega)
  omega

end A394694

#print axioms A394694.conj
