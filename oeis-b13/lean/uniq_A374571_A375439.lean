import Mathlib

/-!
# Uniqueness for the defining equations of A374571 and A375439

The published files `A374571.lean` and `A375439.lean` (unchanged) define the sequence by a recursion
and prove that its g.f. satisfies the entry's equation (`gf_eq`). Here we prove that the equation has
only one solution with the given constant term, so that g.f. is exactly the entry's series:
* A374571: `B = B(x²) − x·B(x²)²` over `ℤ`, any constant term (the published `A` has `a(0) = 1`);
* A375439: `B = x + x² + (2B³ + B(x³))/3` over `ℚ`, with `B(0) = 0`.
In both cases a change of `B` at order `n ≥ 1` changes the right-hand side only at orders `> n`.
-/

open PowerSeries

namespace A374571

/-- Two solutions of `B = B(x²) − x·B(x²)²` with the same constant term coincide. -/
theorem uniq (B B' : ℤ⟦X⟧) (h0 : constantCoeff B = constantCoeff B')
    (hB : B = expand 2 (by norm_num) B - X * (expand 2 (by norm_num) B) ^ 2)
    (hB' : B' = expand 2 (by norm_num) B' - X * (expand 2 (by norm_num) B') ^ 2) : B = B' := by
  have main : ∀ n, (X : ℤ⟦X⟧) ^ n ∣ B' - B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine X_pow_dvd_iff.mpr fun m hm => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact X_pow_dvd_iff.mp ih m hm
      · rcases Nat.eq_zero_or_pos m with rfl | hpos
        · rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0,
            sub_self]
        · obtain ⟨D, hD⟩ := ih
          have he : expand 2 (by norm_num) B' = expand 2 (by norm_num) B +
              X ^ (2 * m) * expand 2 (by norm_num) D := by
            have h := congrArg (expand 2 (by norm_num : (2 : ℕ) ≠ 0)) hD
            rw [map_sub, map_mul, map_pow, expand_X, ← pow_mul] at h
            linear_combination h
          have hBB : B' - B = X ^ (2 * m) * (expand 2 (by norm_num) D - X * expand 2 (by norm_num) D *
              (expand 2 (by norm_num) B' + expand 2 (by norm_num) B)) := by
            linear_combination hB' - hB +
              (1 - X * (expand 2 (by norm_num) B' + expand 2 (by norm_num) B)) * he
          rw [hBB, coeff_X_pow_mul', if_neg (by omega)]
  ext n
  have h := X_pow_dvd_iff.mp (main (n + 1)) n (by omega)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

end A374571

namespace A375439

/-- Two solutions of `B = x + x² + (2B³ + B(x³))/3` with `B(0) = 0` coincide. -/
theorem uniq (B B' : ℚ⟦X⟧) (h0 : constantCoeff B = 0) (h0' : constantCoeff B' = 0)
    (hB : B = X + X ^ 2 + (1 / 3 : ℚ) • (2 * B ^ 3 + expand 3 (by norm_num) B))
    (hB' : B' = X + X ^ 2 + (1 / 3 : ℚ) • (2 * B' ^ 3 + expand 3 (by norm_num) B')) : B = B' := by
  have main : ∀ n, (X : ℚ⟦X⟧) ^ n ∣ B' - B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine X_pow_dvd_iff.mpr fun m hm => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact X_pow_dvd_iff.mp ih m hm
      · rcases Nat.eq_zero_or_pos m with rfl | hpos
        · rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0,
            h0', sub_self]
        · obtain ⟨D, hD⟩ := ih
          have hdiff : B' - B = (1 / 3 : ℚ) • (2 * (B' ^ 3 - B ^ 3) +
              (expand 3 (by norm_num) B' - expand 3 (by norm_num) B)) := by
            conv_lhs => rw [hB', hB]
            simp only [smul_eq_C_mul]
            ring
          have hcube : B' ^ 3 - B ^ 3 = X ^ m * (D * (B' ^ 2 + B' * B + B ^ 2)) := by
            rw [← mul_assoc, ← hD]; ring
          have hexp : expand 3 (by norm_num) B' - expand 3 (by norm_num) B =
              X ^ (3 * m) * expand 3 (by norm_num) D := by
            rw [← map_sub, hD, map_mul, map_pow, expand_X, ← pow_mul]
          rw [hdiff, coeff_smul, map_add, hcube, hexp, coeff_X_pow_mul', if_neg (by omega),
            show (2 : ℚ⟦X⟧) * (X ^ m * (D * (B' ^ 2 + B' * B + B ^ 2))) =
              X ^ m * (2 * (D * (B' ^ 2 + B' * B + B ^ 2))) by ring,
            coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
          simp [h0, h0']
  ext n
  have h := X_pow_dvd_iff.mp (main (n + 1)) n (by omega)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

end A375439

#print axioms A374571.uniq
#print axioms A375439.uniq
