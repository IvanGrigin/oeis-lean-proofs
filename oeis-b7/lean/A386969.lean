import Mathlib

/-!
# OEIS A386969 (a variant of Recamán's sequence)

`a(0) = 0`; for `n > 0`, `a(n) = a(n-1) - n` if this is nonnegative and not already in the
sequence, otherwise `a(n) = a(n-1) + n + 3`.

Conjectures of the entry (Bill McEachen, Zhuorui He): `a(n) = n + 5` for odd `n > 2`,
`a(n) = 2n + 7` for even `n > 3`, and the g.f. is `x(4+2x+11x^3-2x^4-9x^5)/(1-x^2)^2`.

The definition is formalized literally: `aux n = (a n, [a n, …, a 0])`, and "already in the
sequence" means membership in the list of earlier terms.
-/

namespace A386969

/-- `aux n = (a(n), list of a(0), …, a(n))`. -/
def aux : ℕ → ℕ × List ℕ
  | 0 => (0, [0])
  | n + 1 =>
    let p := aux n
    let y := if n + 1 ≤ p.1 ∧ p.1 - (n + 1) ∉ p.2 then p.1 - (n + 1) else p.1 + (n + 1) + 3
    (y, y :: p.2)

def a (n : ℕ) : ℕ := (aux n).1

example : (List.range 12).map a = [0, 4, 2, 8, 15, 10, 19, 12, 23, 14, 27, 16] := by decide

/-- Closed form. -/
def f (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 4 else if n = 2 then 2 else if n % 2 = 1 then n + 5 else 2 * n + 7

theorem aux_spec : ∀ n, (aux n).1 = f n ∧ ∀ v, v ∈ (aux n).2 ↔ ∃ k ≤ n, f k = v := by
  intro n
  induction n with
  | zero =>
    refine ⟨rfl, fun v => ?_⟩
    simp [aux, f, eq_comm]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hy : (if n + 1 ≤ (aux n).1 ∧ (aux n).1 - (n + 1) ∉ (aux n).2 then (aux n).1 - (n + 1)
        else (aux n).1 + (n + 1) + 3) = f (n + 1) := by
      rw [h1]
      have hmem : (f n - (n + 1) ∈ (aux n).2) ↔ ∃ k ≤ n, f k = f n - (n + 1) := h2 _
      by_cases hn : n ≤ 2
      · interval_cases n <;> simp_all [f] <;> intro x hx <;> interval_cases x <;> simp
      · rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
        · -- n even ≥ 4, n + 1 odd: a(n) - (n+1) = n + 6 is new
          have hfn : f n = 2 * n + 7 := by simp only [f]; split_ifs <;> omega
          have hnot : ¬ ∃ k ≤ n, f k = f n - (n + 1) := by
            rintro ⟨k, hk, hfk⟩
            rw [hfn] at hfk
            simp only [f] at hfk
            split_ifs at hfk <;> omega
          have hf1 : f (n + 1) = n + 1 + 5 := by
            unfold f; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          rw [if_pos ⟨by omega, by rw [hmem]; exact hnot⟩, hfn, hf1]
          omega
        · -- n odd ≥ 3, n + 1 even: a(n) - (n+1) = 4 = a(1) is old
          have hfn : f n = n + 5 := by simp only [f]; split_ifs <;> omega
          have hin : ∃ k ≤ n, f k = f n - (n + 1) := ⟨1, by omega, by rw [hfn]; simp [f]⟩
          have hf1 : f (n + 1) = 2 * (n + 1) + 7 := by
            unfold f; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [if_neg (fun h => h.2 (hmem.2 hin)), hfn, hf1]
          omega
    refine ⟨hy, fun v => ?_⟩
    show v ∈ _ :: _ ↔ _
    rw [List.mem_cons, hy, h2]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨n + 1, le_rfl, rfl⟩
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_or_ge k (n + 1) with h | h
      · exact Or.inr ⟨k, by omega, rfl⟩
      · left; rw [show k = n + 1 by omega]

theorem a_eq_f (n : ℕ) : a n = f n := (aux_spec n).1

/-- **Conjecture of the entry (McEachen)**, odd part. -/
theorem a_odd (n : ℕ) (hn : 2 < n) (ho : Odd n) : a n = n + 5 := by
  rw [a_eq_f]; obtain ⟨t, rfl⟩ := ho; simp only [f]; split_ifs <;> omega

/-- **Conjecture of the entry (McEachen)**, even part. -/
theorem a_even (n : ℕ) (hn : 3 < n) (he : Even n) : a n = 2 * n + 7 := by
  rw [a_eq_f]; obtain ⟨t, rfl⟩ := he; simp only [f]; split_ifs <;> omega

/-- **Conjecture of the entry (McEachen)**: `a(n) = (3+(-1)^n)/2 · n + 6 + (-1)^n` for `n > 2`. -/
theorem a_formula (n : ℕ) (hn : 2 < n) :
    (a n : ℤ) = (3 + (-1) ^ n) / 2 * n + 6 + (-1) ^ n := by
  rcases Nat.even_or_odd n with he | ho
  · rw [a_even n (by obtain ⟨t, rfl⟩ := he; omega) he, he.neg_one_pow]; push_cast; ring_nf
  · rw [a_odd n hn ho, ho.neg_one_pow]; push_cast; ring_nf

open PowerSeries in
/-- **Conjecture of the entry (He)**: the g.f. is `x(4+2x+11x^3-2x^4-9x^5)/(1-x^2)^2`, i.e.
`(1 - x^2)^2 · A(x) = x(4+2x+11x^3-2x^4-9x^5)`. -/
theorem gf : (1 - X ^ 2) ^ 2 * PowerSeries.mk (fun n => (a n : ℤ)) =
    X * (4 + 2 * X + 11 * X ^ 3 - 2 * X ^ 4 - 9 * X ^ 5) := by
  ext n
  have e1 : (1 - X ^ 2 : ℤ⟦X⟧) ^ 2 * PowerSeries.mk (fun n => (a n : ℤ)) =
      PowerSeries.mk (fun n => (a n : ℤ)) - 2 * (X ^ 2 * PowerSeries.mk (fun n => (a n : ℤ))) +
        X ^ 4 * PowerSeries.mk (fun n => (a n : ℤ)) := by ring
  have e2 : (X * (4 + 2 * X + 11 * X ^ 3 - 2 * X ^ 4 - 9 * X ^ 5) : ℤ⟦X⟧) =
      C 4 * X ^ 1 + C 2 * X ^ 2 + C 11 * X ^ 4 - C 2 * X ^ 5 - C 9 * X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [e1, e2]
  simp only [map_add, map_sub, coeff_mk, coeff_X_pow_mul', coeff_C_mul_X_pow]
  rw [show (2 : ℤ⟦X⟧) * (X ^ 2 * PowerSeries.mk (fun n => (a n : ℤ))) =
    C 2 * (X ^ 2 * PowerSeries.mk (fun n => (a n : ℤ))) by simp, coeff_C_mul, coeff_X_pow_mul',
    coeff_mk]
  simp only [a_eq_f]
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> simp [f]
  · rw [if_pos (by omega), if_pos (by omega)]
    simp only [show ¬ n = 1 by omega, show ¬ n = 2 by omega, show ¬ n = 4 by omega,
      show ¬ n = 5 by omega, show ¬ n = 6 by omega, if_false]
    simp only [f]
    split_ifs <;> push_cast <;> omega

end A386969

#print axioms A386969.a_formula
#print axioms A386969.gf
