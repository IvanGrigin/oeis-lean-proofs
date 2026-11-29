import Mathlib

/-!
# OEIS A391566 and A391346 (Stern polynomials)

Stern polynomials (A125184): `B(0) = 0`, `B(1) = 1`, `B(2n) = x B(n)`, `B(2n+1) = B(n) + B(n+1)`.
* A391566: numbers `k` such that `B(k,x)` is a multiple of `B(5,x)`;
* A391346: numbers `k` such that `B(5k,x)` is a multiple of `B(5,x)`.
"Multiple" is taken in `ℚ[x]` (the PARI program tests `ps(k) % ps(5) == 0`).

Conjecture of both entries: `A391566(n) = 5 · A391346(n)`.

Proof: `B(5,x) = 2x + 1` is primitive, so by Gauss's lemma divisibility holds in `ℤ[x]`.
Moreover `B(k, 2) = k` (the recursion at `x = 2` is the recursion of the identity), so
`B(5) ∣ B(k)` gives `5 ∣ k`.
-/

open Polynomial

namespace A391566

/-- Stern polynomials. -/
noncomputable def B : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if h : (n + 2) % 2 = 0 then X * B ((n + 2) / 2) else B ((n + 2) / 2) + B ((n + 2) / 2 + 1)
decreasing_by all_goals omega

theorem B_even {n : ℕ} (hn : 1 ≤ n) : B (2 * n) = X * B n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 * (1 + m) = 2 * m + 2 by ring, B]
  rw [dif_pos (by omega)]
  congr 2; omega

theorem B_odd {n : ℕ} (hn : 1 ≤ n) : B (2 * n + 1) = B n + B (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 * (1 + m) + 1 = (2 * m + 1) + 2 by ring, B]
  rw [dif_neg (by omega)]
  congr 2 <;> omega

theorem B_two : B 2 = X := by rw [show 2 = 2 * 1 by rfl, B_even le_rfl, B, mul_one]
theorem B_three : B 3 = 1 + X := by rw [show 3 = 2 * 1 + 1 by rfl, B_odd le_rfl, B, B_two]
theorem B_five : B 5 = 2 * X + 1 := by
  rw [show 5 = 2 * 2 + 1 by rfl, B_odd (by norm_num), B_two, B_three]; ring

/-- `B(n, 2) = n`. -/
theorem eval_two (n : ℕ) : (B n).eval 2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp [B]
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m = 2 * m by ring, B_even (by omega), eval_mul, eval_X, ih m (by omega)]
        push_cast; ring
      · rw [B_odd (by omega), eval_add, ih m (by omega), ih (m + 1) (by omega)]
        push_cast; ring

theorem B5_primitive : (B 5).IsPrimitive := by
  rw [B_five]
  intro r ⟨q, hq⟩
  have := congrArg (fun p => p.coeff 0) hq
  simp at this
  exact isUnit_of_dvd_one ⟨q.coeff 0, this⟩

/-- `k` is in A391566 (positive, `B(5) ∣ B(k)` in `ℚ[x]`). -/
def P (k : ℕ) : Prop := 0 < k ∧ (B 5).map (Int.castRingHom ℚ) ∣ (B k).map (Int.castRingHom ℚ)

theorem five_dvd {k : ℕ} (h : P k) : 5 ∣ k := by
  obtain ⟨_, hd⟩ := h
  rw [← IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ B5_primitive] at hd
  obtain ⟨Q, hQ⟩ := hd
  have := congrArg (fun p => p.eval 2) hQ
  simp only [eval_mul, eval_two] at this
  have h5 : (5 : ℤ) ∣ (k : ℤ) := ⟨Q.eval 2, by rw [this]; norm_num⟩
  exact_mod_cast h5

theorem P_pow (j : ℕ) : P (5 * 2 ^ j) := by
  refine ⟨by positivity, ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, show 5 * (2 ^ j * 2) = 2 * (5 * 2 ^ j) by ring, B_even (Nat.one_le_iff_ne_zero.2 (by positivity)),
      Polynomial.map_mul]
    exact Dvd.dvd.mul_left ih _

theorem P_infinite : (Set.ofPred P).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 5 * 2 ^ j)
  · intro a b h
    simp only at h
    exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left (by norm_num) h)
  · intro j; exact P_pow j

/-- A391566 (offset 1). -/
noncomputable def A391566 (n : ℕ) : ℕ := Nat.nth P (n - 1)
/-- A391346 (offset 1). -/
noncomputable def A391346 (n : ℕ) : ℕ := Nat.nth (fun k => P (5 * k)) (n - 1)

/-- **Conjecture of A391566 and A391346**: `A391566(n) = 5 · A391346(n)`. -/
theorem conj (n : ℕ) : A391566 n = 5 * A391346 n := by
  rw [A391566, A391346]
  symm
  exact Nat.nth_comp_of_strictMono (f := fun k => 5 * k) (fun a b h => by simp only; omega)
    (fun k hk => by obtain ⟨m, rfl⟩ := five_dvd hk; exact ⟨m, rfl⟩)
    (fun hf => absurd hf P_infinite)

end A391566

#print axioms A391566.conj
