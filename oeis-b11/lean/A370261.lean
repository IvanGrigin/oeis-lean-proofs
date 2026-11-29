import Mathlib

/-!
# OEIS A370261

`A370259(n) = (T(n, n+1) - 1)/n^3` (`T` = Chebyshev polynomial of the first kind) and
`A370261(n) = sqrt(A370259(2n)/(n+1))`.  Conjecture of the entry: A370261 is integral.

Proof: `T_{2n} - 1 = 2(T_n^2 - 1) = 2(x^2 - 1) U_{n-1}^2` (Pell identity), and at `x = 2n+1`,
`x^2 - 1 = 4n(n+1)`; moreover `n ∣ U_{n-1}(2n+1)` since `2n = x - 1 ∣ U_{n-1}(x) - U_{n-1}(1)` and
`U_{n-1}(1) = n`.  Hence `A370259(2n)/(n+1) = (U_{n-1}(2n+1)/n)^2` is the square of an integer.
-/

open Polynomial Polynomial.Chebyshev

namespace A370261

/-- Cassini-type identity `U_n^2 - U_{n+1} U_{n-1} = 1`. -/
theorem cassini (n : ℕ) : U ℤ n ^ 2 - U ℤ (n + 1) * U ℤ ((n : ℤ) - 1) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := U_add_two ℤ (n : ℤ)
    push_cast
    rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, show (n : ℤ) + 1 - 1 = n by ring, h]
    rw [show ((n : ℤ) - 1) = (n : ℤ) - 1 from rfl] at ih
    have h2 : U ℤ ((n : ℤ) + 1) = 2 * X * U ℤ n - U ℤ ((n : ℤ) - 1) := by
      have := U_add_two ℤ ((n : ℤ) - 1)
      rw [show (n : ℤ) - 1 + 2 = n + 1 by ring, show (n : ℤ) - 1 + 1 = n by ring] at this
      exact this
    linear_combination ih + U ℤ (↑n + 1) * h2

/-- Pell identity `T_{n+1}^2 - (X^2 - 1) U_n^2 = 1`. -/
theorem pell (n : ℕ) : T ℤ ((n : ℤ) + 1) ^ 2 - (X ^ 2 - 1) * U ℤ n ^ 2 = 1 := by
  have h1 : T ℤ ((n : ℤ) + 1) = U ℤ ((n : ℤ) + 1) - X * U ℤ n := by
    have := T_eq_U_sub_X_mul_U ℤ ((n : ℤ) + 1)
    rw [show (n : ℤ) + 1 - 1 = n by ring] at this
    exact this
  have h2 : U ℤ ((n : ℤ) + 1) = 2 * X * U ℤ n - U ℤ ((n : ℤ) - 1) := by
    have := U_add_two ℤ ((n : ℤ) - 1)
    rw [show (n : ℤ) - 1 + 2 = n + 1 by ring, show (n : ℤ) - 1 + 1 = n by ring] at this
    exact this
  have hc := cassini n
  push_cast at hc
  rw [h1]
  linear_combination hc + U ℤ (↑n + 1) * h2

/-- `T_{2n} - 1 = 2 (X^2 - 1) U_{n-1}^2`. -/
theorem T_two_mul (n : ℕ) : T ℤ (2 * ((n : ℤ) + 1)) - 1 = 2 * (X ^ 2 - 1) * U ℤ n ^ 2 := by
  have h := T_mul_T ℤ ((n : ℤ) + 1) ((n : ℤ) + 1)
  rw [sub_self, T_zero, show (n : ℤ) + 1 + (n + 1) = 2 * (n + 1) by ring] at h
  have hp := pell n
  linear_combination -h + 2 * hp

/-- **Conjecture of A370261**, integer form: `T_{2n}(2n+1) - 1 = (n+1)(2n)^3 b^2` with `b ∈ ℤ`. -/
theorem integral (n : ℕ) (hn : 1 ≤ n) :
    ∃ b : ℤ, (T ℤ (2 * n)).eval (2 * n + 1 : ℤ) - 1 = (n + 1) * (2 * n) ^ 3 * b ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set x : ℤ := 2 * ((m : ℤ) + 1) + 1 with hx
  set u : ℤ := (U ℤ m).eval x with hu
  have hdvd : (2 * ((m : ℤ) + 1)) ∣ u - (m + 1) := by
    have := Polynomial.sub_dvd_eval_sub x 1 (U ℤ m)
    rw [U_eval_one] at this
    simpa [hx, hu] using this
  have hdvd' : ((m : ℤ) + 1) ∣ u := by
    have h3 := (Dvd.intro_left 2 rfl : ((m : ℤ) + 1) ∣ 2 * ((m : ℤ) + 1)).trans hdvd
    have := dvd_add h3 (dvd_refl ((m : ℤ) + 1))
    simpa using this
  obtain ⟨b, hb⟩ := hdvd'
  refine ⟨b, ?_⟩
  have hT := congrArg (Polynomial.eval x) (T_two_mul m)
  simp only [eval_sub, eval_one, eval_mul, eval_pow, eval_X, eval_ofNat] at hT
  push_cast
  rw [show (2 * ((m : ℤ) + 1) : ℤ) = 2 * ((m : ℤ) + 1) from rfl, ← hx]
  rw [hT, ← hu, hb, hx]
  ring

/-- A370259(n) = (T(n, n+1) - 1)/n^3, as a real number. -/
noncomputable def A370259 (n : ℕ) : ℝ := (((T ℤ n).eval ((n : ℤ) + 1) - 1 : ℤ) : ℝ) / (n : ℝ) ^ 3

/-- A370261(n) = sqrt(A370259(2n)/(n+1)). -/
noncomputable def a (n : ℕ) : ℝ := Real.sqrt (A370259 (2 * n) / ((n : ℝ) + 1))

/-- **Conjecture of A370261**: `a(n)` is a natural number for `n ≥ 1`. -/
theorem a_integral (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℕ, a n = k := by
  obtain ⟨b, hb⟩ := integral n hn
  refine ⟨b.natAbs, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ((((T ℤ ((2 * n : ℕ) : ℤ)).eval (((2 * n : ℕ) : ℤ) + 1) - 1 : ℤ)) : ℝ) =
      ((n : ℝ) + 1) * (2 * n) ^ 3 * (b : ℝ) ^ 2 := by
    push_cast; exact_mod_cast hb
  rw [a, A370259, key]
  push_cast
  rw [show ((n : ℝ) + 1) * (2 * n) ^ 3 * (b : ℝ) ^ 2 / (2 * n) ^ 3 / (n + 1) = (b : ℝ) ^ 2 by
    field_simp]
  rw [Real.sqrt_sq_eq_abs, Nat.cast_natAbs, Int.cast_abs]

end A370261

#print axioms A370261.integral
#print axioms A370261.a_integral
