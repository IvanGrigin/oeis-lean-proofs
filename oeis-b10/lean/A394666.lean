import Mathlib

/-!
# OEIS A394666

`a(n) = n! mod (2n - 1)`.  Conjecture of the entry: `a(n) = 0` iff `n > 5` and `2n - 1` is not a
prime.

We prove it for `n ≥ 2`.  For `n = 1` the statement fails as written: `a(1) = 1! mod 1 = 0`
although `n ≤ 5` (and `1` is not a prime) — the data indeed starts with `a(1) = 0`.

Proof: if `p = 2n - 1` is prime then `p > n`, so `p ∤ n!`.  If `m = 2n - 1` is composite (odd),
write `m = a·b` with `3 ≤ a ≤ b`; if `a < b` then `b ≤ m/3 ≤ n` and `a·b ∣ n!`; if `a = b` then
`a ≥ 5` (since `n > 5`), `2a ≤ n` and `a·2a ∣ n!`.  For `n = 5`, `5! mod 9 = 3`.
-/

open scoped Nat

namespace A394666

def a (n : ℕ) : ℕ := n ! % (2 * n - 1)

theorem a_one : a 1 = 0 := rfl

/-- `x * y ∣ n!` for `1 ≤ x < y ≤ n`. -/
theorem mul_dvd_fact {x y n : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hyn : y ≤ n) : x * y ∣ n ! := by
  have h1 : x ∣ (y - 1)! := Nat.dvd_factorial hx (by omega)
  have h2 : y * (y - 1)! = y ! := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ y by omega)
    simp [Nat.factorial_succ, add_comm]
  calc x * y ∣ (y - 1)! * y := Nat.mul_dvd_mul_right h1 y
    _ = y ! := by rw [mul_comm, h2]
    _ ∣ n ! := Nat.factorial_dvd_factorial hyn

/-- **Conjecture of A394666** (for `n ≥ 2`). -/
theorem conj {n : ℕ} (hn : 2 ≤ n) : a n = 0 ↔ 5 < n ∧ ¬ (2 * n - 1).Prime := by
  rw [a, ← Nat.dvd_iff_mod_eq_zero]
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * n - 1 := ⟨_, rfl⟩
  rw [← hm]
  constructor
  · intro hd
    refine ⟨?_, fun hp => ?_⟩
    · by_contra h
      subst hm
      interval_cases n <;> simp_all [Nat.factorial] <;> omega
    · rw [hp.dvd_factorial] at hd; omega
  · rintro ⟨h5, hnp⟩
    have hm2 : 2 ≤ m := by omega
    obtain ⟨p, hp⟩ : ∃ p, p = m.minFac := ⟨_, rfl⟩
    have hpp : p.Prime := hp ▸ Nat.minFac_prime (by omega)
    have hdiv : p ≤ m / p := hp ▸ Nat.minFac_le_div (by omega : 0 < m) hnp
    obtain ⟨q, hq⟩ : p ∣ m := hp ▸ Nat.minFac_dvd m
    have hpq : p ≤ q := by rw [hq, Nat.mul_div_cancel_left _ hpp.pos] at hdiv; exact hdiv
    have hp3 : 3 ≤ p := by
      rcases hpp.eq_two_or_odd with h | h
      · exfalso; rw [h] at hq; omega
      · have := hpp.two_le; omega
    rcases hpq.lt_or_eq with hlt | heq
    · have hqn : q ≤ n := by
        have := Nat.mul_le_mul_right q hp3
        omega
      rw [hq]; exact mul_dvd_fact (by omega) hlt hqn
    · rw [← heq] at hq
      have hp5 : 5 ≤ p := by
        by_contra h
        have : p = 3 ∨ p = 4 := by omega
        rcases this with h | h <;> rw [h] at hq <;> omega
      have h2p : 2 * p ≤ n := by
        have := Nat.mul_le_mul_right p hp5
        omega
      rw [hq]
      have := mul_dvd_fact (n := n) (x := p) (y := 2 * p) (by omega) (by omega) h2p
      exact (Dvd.intro (2 : ℕ) (by ring) : p * p ∣ p * (2 * p)).trans this

end A394666

#print axioms A394666.conj
