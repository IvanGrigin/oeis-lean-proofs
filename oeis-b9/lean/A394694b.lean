import Mathlib

/-!
# OEIS A394694, second conjecture and the comment on A209297

Companion of `A394694.lean` (that file is unchanged; the definition of `a` and the lemma `a_eq_div`
are copied verbatim, since only `import Mathlib` is allowed).

* A033831(m) = number of divisors `d` of `m` with `d ≥ 3` and `m/d ≤ d - 2`.
* A209297: triangle `T(n,k) = k*n + k - n`, `1 ≤ k ≤ n`.

Statements of the entry A394694:
* "conjecturally: a(n) + A033831(n-1) = A000005(n-1) for n >= 2";
* "the number of occurrences of n in A209297 is A033831(n-1) for n >= 2".
-/

open Finset

namespace A394694b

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

/-- A033831. -/
def A033831 (m : ℕ) : ℕ := (m.divisors.filter (fun d => 3 ≤ d ∧ m / d ≤ d - 2)).card

theorem A033831_eq {N : ℕ} (hN : 0 < N) :
    A033831 N = (N.divisors.filter (fun j => ¬ j * j ≤ N + j)).card := by
  rw [A033831]
  congr 1
  apply filter_congr
  intro j hj
  rw [Nat.mem_divisors] at hj
  obtain ⟨⟨q, hq⟩, _⟩ := hj
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
  rw [hq, Nat.mul_div_cancel_left _ hj0]
  constructor
  · rintro ⟨h3, hle⟩; intro h
    have : q + 2 ≤ j := by omega
    nlinarith
  · intro h
    have : q + 1 < j := by
      by_contra hc
      exact h (by nlinarith)
    omega

/-- **Second conjecture of A394694**: `a(n) + A033831(n-1) = d(n-1)` for `n ≥ 2`. -/
theorem conj2 {n : ℕ} (hn : 2 ≤ n) : a n + A033831 (n - 1) = (n - 1).divisors.card := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : 0 < N := by omega
  simp only [add_tsub_cancel_right]
  rw [a_eq_div hN, A033831_eq hN, card_filter_add_card_filter_not]

/-- The number of occurrences of `m` in the triangle A209297. -/
def occ209297 (m : ℕ) : ℕ :=
  ((Icc 1 m ×ˢ Icc 1 m).filter (fun p => p.2 ≤ p.1 ∧ p.2 * p.1 + p.2 - p.1 = m)).card

/-- **Comment of A394694**: occurrences of `n` in A209297 = A033831(n-1), `n ≥ 2`. -/
theorem occ_eq {n : ℕ} (hn : 2 ≤ n) : occ209297 n = A033831 (n - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
  have hM : 0 < M := by omega
  simp only [add_tsub_cancel_right]
  rw [occ209297, A033831]
  -- T(r,k) = (k-1)(r+1)+1; an occurrence is a pair (r,k), k ≥ 2, with (k-1)(r+1) = M;
  -- we send it to the divisor d = r + 1 of M
  refine Finset.card_bij' (fun p _ => p.1 + 1) (fun d _ => (d - 1, M / d + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨r, k⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨hr1, _⟩, hk1, _⟩, hkr, he⟩ := hp
    have he' : (k - 1) * (r + 1) = M := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk1
      have : (1 + k') * r + (1 + k') - r = r + k' * r + 1 + k' - r := by ring_nf
      simp only [add_tsub_cancel_left]
      have h2 : (1 + k') * r + (1 + k') ≥ r := by nlinarith
      zify [h2] at he
      push_cast at he
      nlinarith
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst this; simp at he'; omega
    have hdiv : M / (r + 1) = k - 1 := by rw [← he', Nat.mul_div_cancel _ (by omega)]
    simp only [mem_filter, Nat.mem_divisors, hdiv]
    refine ⟨⟨⟨k - 1, by rw [← he']; ring⟩, by omega⟩, by omega, by omega⟩
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨e, he⟩, _⟩, hd3, hle⟩ := hd
    have hd0 : 0 < d := by omega
    have hdiv : M / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
    rw [hdiv] at hle ⊢
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
    simp only [mem_filter, mem_product, mem_Icc]
    have hdM : d ≤ M := by rw [he]; nlinarith
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by nlinarith⟩, by omega, ?_⟩
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
    simp only [add_tsub_cancel_left]
    have h2 : (e + 1) * d' + (e + 1) ≥ d' := by nlinarith
    zify [h2]
    push_cast
    rw [he]; push_cast; ring
  · rintro ⟨r, k⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨hr1, _⟩, hk1, _⟩, hkr, he⟩ := hp
    have he' : (k - 1) * (r + 1) = M := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk1
      simp only [add_tsub_cancel_left]
      have h2 : (1 + k') * r + (1 + k') ≥ r := by nlinarith
      zify [h2] at he
      push_cast at he
      nlinarith
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst this; simp at he'; omega
    have hdiv : M / (r + 1) = k - 1 := by rw [← he', Nat.mul_div_cancel _ (by omega)]
    simp only [add_tsub_cancel_right, hdiv]
    ext <;> simp; omega
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    simp only
    omega

end A394694b

#print axioms A394694b.conj2
#print axioms A394694b.occ_eq
