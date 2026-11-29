import Mathlib

/-!
# OEIS A395896: a(n) = 0 for even n

A395896(n) = number of `k < m²` (`k ≥ 1`, as in the entry's examples) such that both `rad k` and
`rad (k+1)` divide `m`, where `m = A019565(n)` is the product of the primes `prime(i+1)` over
the 1-bits `i` of `n`, and `rad = A007947` is the product of the distinct prime factors.

Conjecture of the entry: `a(n) = 0` for even `n`.  Proof: for even `n` the bit `0` is not set,
so `m` is a product of odd primes and is odd; of `k` and `k + 1` one is even, and its radical is
even, so it does not divide `m`.
-/

namespace A395896

/-- A007947: the product of the distinct prime factors. -/
def rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

/-- A019565: product of `prime(i+1)` over the 1-bits `i` of `n`. -/
noncomputable def m (n : ℕ) : ℕ := ((Nat.bitIndices n).map (fun i => Nat.nth Nat.Prime i)).prod

/-- A395896. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 (m n ^ 2)).filter (fun k => rad k ∣ m n ∧ rad (k + 1) ∣ m n)).card

theorem odd_prod (l : List ℕ) (h : ∀ x ∈ l, Odd x) : Odd l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons]
    exact (h x (by simp)).mul (ih fun y hy => h y (by simp [hy]))

theorem m_odd (n : ℕ) (hn : Even n) : Odd (m n) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = 2 * n' := ⟨n / 2, by obtain ⟨t, ht⟩ := hn; omega⟩
  unfold m
  rw [Nat.bitIndices_two_mul, List.map_map]
  apply odd_prod
  intro x hx
  simp only [List.mem_map, Function.comp] at hx
  obtain ⟨i, _, rfl⟩ := hx
  have hp : (Nat.nth Nat.Prime (i + 1)).Prime := Nat.prime_nth_prime _
  have h2 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at h2
  exact hp.odd_of_ne_two h2.ne'

theorem two_dvd_rad {k : ℕ} (hk : k ≠ 0) (he : Even k) : 2 ∣ rad k := by
  apply Finset.dvd_prod_of_mem
  rw [Nat.mem_primeFactors]
  exact ⟨Nat.prime_two, even_iff_two_dvd.1 he, hk⟩

/-- **The conjecture of A395896.** -/
theorem a_even (n : ℕ) (hn : Even n) : a n = 0 := by
  have hm := m_odd n hn
  unfold a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk ⟨h1, h2⟩
  simp only [Finset.mem_Ico] at hk
  have hodd : ¬ 2 ∣ m n := by
    rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 hm
  rcases Nat.even_or_odd k with he | ho
  · exact hodd ((two_dvd_rad (by omega) he).trans h1)
  · exact hodd ((two_dvd_rad (by omega) (ho.add_one)).trans h2)

end A395896

#print axioms A395896.a_even
