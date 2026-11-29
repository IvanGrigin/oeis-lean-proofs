import Mathlib

/-!
# A374570 — parity

`A(x)² = A(A(x)·C(x))`, `C(x) = x + C(x)²` (Catalan, A000108), `A = x + x² + 3x³ + …`.
Conjecture (entry): for `n > 1`, `a(n)` is odd iff `n = 2^k + 1`.

* Writing `G(B) = B(B·C) − B² + x·B`, the equation is `x·A = G(A)`. The coefficient `[x^{n+1}]G(B)`
  depends only on `B mod xⁿ` once `B(0) = 0`, `[x¹]B = 1` (`keyP`); hence uniqueness (`uniq`) and the
  recursion defining `a` (`sol`). Note the equation alone does not fix `a(1)`; the entry has `a(1) = 1`.
* Modulo 2: `C = x + C²` and `K = x + x·C` give `K·C = x(C + C²) = x(2C − x) = x²`, so
  `K(K·C) = K(x²) = K²` (Frobenius). By uniqueness `A ≡ K`; thus `a(n) ≡ [x^{n−1}]C` for `n ≥ 2`.
* Modulo 2 again `C = x + C(x²)`, so `[xⁿ]C ≡ 1` iff `n` is a power of 2.
Composition is Mathlib's `PowerSeries.subst`.
-/

open PowerSeries

namespace A374570

variable {R : Type*} [CommRing R]

lemma subst_X_pow_mul {g : R⟦X⟧} (hg : constantCoeff g = 0) (n : ℕ) (h : R⟦X⟧) :
    subst g (X ^ n * h) = g ^ n * subst g h := by
  have ha := HasSubst.of_constantCoeff_zero' hg
  rw [subst_mul ha, subst_pow ha, subst_X ha]

lemma X_pow_dvd_pow {g : R⟦X⟧} (hg : constantCoeff g = 0) (n : ℕ) : (X : R⟦X⟧) ^ n ∣ g ^ n :=
  pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) n

/-- Substitution respects congruences modulo `xⁿ`. -/
lemma congr_subst {f f' g g' : R⟦X⟧} {n : ℕ} (hg : constantCoeff g = 0) (hg' : constantCoeff g' = 0)
    (hf : X ^ n ∣ f - f') (hgg : X ^ n ∣ g - g') : X ^ n ∣ subst g f - subst g' f' := by
  have ha := HasSubst.of_constantCoeff_zero' hg
  have ha' := HasSubst.of_constantCoeff_zero' hg'
  obtain ⟨h, hh⟩ := hf
  have h1 : subst g f - subst g f' = g ^ n * subst g h := by
    rw [← subst_sub ha, hh, subst_X_pow_mul hg]
  obtain ⟨h', hh'⟩ : X ^ n ∣ f' - ((trunc n f' : Polynomial R) : R⟦X⟧) :=
    X_pow_dvd_iff.mpr fun m hm => by rw [map_sub, coeff_coe_trunc_of_lt hm, sub_self]
  have hf' : f' = ((trunc n f' : Polynomial R) : R⟦X⟧) + X ^ n * h' := by rw [← hh']; ring
  have h2 : subst g f' - subst g' f' =
      (Polynomial.aeval g (trunc n f') - Polynomial.aeval g' (trunc n f'))
        + (g ^ n * subst g h' - g' ^ n * subst g' h') := by
    conv_lhs => rw [hf']
    rw [subst_add ha, subst_add ha', subst_coe ha, subst_coe ha', subst_X_pow_mul hg,
      subst_X_pow_mul hg']
    ring
  have h3 : g - g' ∣ Polynomial.aeval g (trunc n f') - Polynomial.aeval g' (trunc n f') := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.eval₂_eq_eval_map]
    exact Polynomial.sub_dvd_eval_sub _ _ _
  rw [show subst g f - subst g' f' = (subst g f - subst g f') + (subst g f' - subst g' f') by ring,
    h1, h2]
  exact dvd_add (Dvd.dvd.mul_right (X_pow_dvd_pow hg n) _)
    (dvd_add (dvd_trans hgg h3)
      (dvd_sub (Dvd.dvd.mul_right (X_pow_dvd_pow hg n) _) (Dvd.dvd.mul_right (X_pow_dvd_pow hg' n) _)))

/-- `G(B) = B(B·C) − B² + x·B`; the entry's equation `A² = A(A·C)` is `x·A = G(A)`. -/
noncomputable def G (C B : R⟦X⟧) : R⟦X⟧ := subst (B * C) B - B ^ 2 + X * B

lemma coeff1 (E : R⟦X⟧) : coeff 1 (X * E) = constantCoeff E := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]

/-- Changing `B` at order `n ≥ 2` does not change `G(B)` below order `n+2`. -/
lemma keyP (E F D : R⟦X⟧) (hE : constantCoeff E = 1) (hF : constantCoeff F = 1) (k : ℕ) :
    X ^ (k + 4) ∣ G (X * F) (X * E + X ^ (k + 2) * D) - G (X * F) (X * E) := by
  have hg0 : constantCoeff (X * E * (X * F)) = 0 := by simp
  have hg'0 : constantCoeff ((X * E + X ^ (k + 2) * D) * (X * F)) = 0 := by simp
  have ha := HasSubst.of_constantCoeff_zero' hg0
  have ha' := HasSubst.of_constantCoeff_zero' hg'0
  have hgg : (X * E + X ^ (k + 2) * D) * (X * F) - X * E * (X * F) = X ^ (k + 3) * (D * F) := by
    ring
  obtain ⟨L, hL⟩ : X ^ (k + 3) ∣
      subst ((X * E + X ^ (k + 2) * D) * (X * F)) E - subst (X * E * (X * F)) E :=
    congr_subst hg'0 hg0 (by simp) (by rw [hgg]; exact dvd_mul_right _ _)
  have hcE : constantCoeff (subst ((X * E + X ^ (k + 2) * D) * (X * F)) E) = 1 := by
    have h := constantCoeff_subst_of_constantCoeff_zero hg'0 E
    rw [hE, Algebra.algebraMap_self_apply] at h
    exact h
  obtain ⟨K, hK⟩ : X ∣ D * F * subst ((X * E + X ^ (k + 2) * D) * (X * F)) E - 2 * D * E + D :=
    X_dvd_iff.mpr (by simp only [map_add, map_sub, map_mul, map_ofNat, hcE, hE, hF]; ring)
  have hpow : ((X * E + X ^ (k + 2) * D) * (X * F)) ^ (k + 2) =
      X ^ (2 * k + 4) * ((E + X ^ (k + 1) * D) * F) ^ (k + 2) := by
    rw [show (X * E + X ^ (k + 2) * D) * (X * F) = X ^ 2 * ((E + X ^ (k + 1) * D) * F) by ring,
      mul_pow, ← pow_mul]
    ring_nf
  unfold G
  rw [subst_add ha', subst_mul ha', subst_X ha', subst_X_pow_mul hg'0, subst_mul ha, subst_X ha,
    hpow]
  refine ⟨K + X * E * F * L + X ^ k * (((E + X ^ (k + 1) * D) * F) ^ (k + 2) *
    subst ((X * E + X ^ (k + 2) * D) * (X * F)) D - D ^ 2), ?_⟩
  linear_combination X ^ (k + 3) * hK + (X * E * (X * F)) * hL

/-- `B` solves the equation with `B(0) = 0`, `[x¹]B = 1`. -/
def Sol (C B : R⟦X⟧) : Prop := constantCoeff B = 0 ∧ coeff 1 B = 1 ∧ X * B = G C B

lemma uniq {C B B' : R⟦X⟧} (hC0 : constantCoeff C = 0) (hC1 : coeff 1 C = 1)
    (hB : Sol C B) (hB' : Sol C B') : B = B' := by
  obtain ⟨F, rfl⟩ := X_dvd_iff.mpr hC0
  have hF : constantCoeff F = 1 := by rw [← coeff1]; exact hC1
  have main : ∀ n, (X : R⟦X⟧) ^ n ∣ B' - B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine X_pow_dvd_iff.mpr fun m hm => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact X_pow_dvd_iff.mp ih m hm
      · rw [map_sub, sub_eq_zero]
        rcases m with _ | _ | k
        · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hB.1, hB'.1]
        · rw [hB.2.1, hB'.2.1]
        · obtain ⟨D, hD⟩ := ih
          obtain ⟨E, hEB⟩ := X_dvd_iff.mpr hB.1
          have hE : constantCoeff E = 1 := by rw [← coeff1, ← hEB]; exact hB.2.1
          have hB'eq : B' = X * E + X ^ (k + 2) * D := by rw [← hEB, ← hD]; ring
          have hP := keyP E F D hE hF k
          rw [← hB'eq, ← hEB, ← hB.2.2, ← hB'.2.2, hB'eq, hEB,
            show X * (X * E + X ^ (k + 2) * D) - X * (X * E) = X ^ (k + 3) * D by ring] at hP
          obtain ⟨Q, hQ⟩ := hP
          have h0 := congrArg (coeff (k + 3)) hQ
          rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, show k + 3 = (k + 4) - 1 by omega,
            coeff_X_pow_mul', if_neg (by omega)] at h0
          rw [hB'eq, map_add, ← hEB, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
            coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, h0, add_zero]
  ext n
  have h0 := X_pow_dvd_iff.mp (main (n + 1)) n (by omega)
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

lemma map_G {S : Type*} [CommRing S] (f : R →+* S) (C B : R⟦X⟧) (hB : constantCoeff B = 0) :
    map f (G C B) = G (map f C) (map f B) := by
  unfold G
  have h := map_subst (h := f) (HasSubst.of_constantCoeff_zero' (by simp [hB] :
    constantCoeff (B * C) = 0)) B
  rw [map_add, map_sub, map_pow, map_mul, map_X, ← map_mul]
  rw [show (map f) (subst (B * C) B) = subst ((map f) (B * C)) ((map f) B) from h]

/-! ## The sequence (over ℤ) -/

/-- The Catalan function `C(x) = Σ catalan(n) x^{n+1}`. -/
noncomputable def Cz : ℤ⟦X⟧ := X * map (Nat.castRingHom ℤ) catalanSeries

lemma Cz_eq : Cz = X + Cz ^ 2 := by
  have h := congrArg (map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  unfold Cz
  linear_combination (-X) * h

lemma Cz0 : constantCoeff Cz = 0 := by simp [Cz]

lemma Cz1 : coeff 1 Cz = 1 := by
  rw [Cz, coeff1, ← coeff_zero_eq_constantCoeff_apply, coeff_map, catalanSeries_coeff]; simp

/-- `a 0 = 0`, `a 1 = 1`, `a n = [x^{n+1}] G(Σ_{i<n} a(i) xⁱ)` for `n ≥ 2`. -/
noncomputable def a : ℕ → ℤ
  | n => if n < 2 then (if n = 1 then 1 else 0) else
      coeff (n + 1) (G Cz (PowerSeries.mk fun i => if h : i < n then a i else 0))
decreasing_by all_goals first | assumption | omega

noncomputable def T (n : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun i => if i < n then a i else 0

lemma a_eq (n : ℕ) (hn : 2 ≤ n) : a n = coeff (n + 1) (G Cz (T n)) := by
  rw [a, if_neg (by omega)]
  simp only [T, dite_eq_ite]

lemma a0 : a 0 = 0 := by rw [a]; simp

lemma a1 : a 1 = 1 := by rw [a]; simp

/-- The g.f. `A = Σ a(n) xⁿ`. -/
noncomputable def A : ℤ⟦X⟧ := PowerSeries.mk a

/-- `A` satisfies the entry's equation `A² = A(A·C)` (in the form `x·A = G(A)`), with `a(1) = 1`. -/
theorem sol : Sol Cz A := by
  obtain ⟨F, hF⟩ := X_dvd_iff.mpr Cz0
  have hF0 : constantCoeff F = 1 := by rw [← coeff1, ← hF]; exact Cz1
  have hA0 : constantCoeff A = 0 := by rw [← coeff_zero_eq_constantCoeff_apply, A, coeff_mk, a0]
  have hA1 : coeff 1 A = 1 := by rw [A, coeff_mk, a1]
  refine ⟨hA0, hA1, ?_⟩
  obtain ⟨E, hE⟩ := X_dvd_iff.mpr hA0
  have hE0 : constantCoeff E = 1 := by rw [← coeff1, ← hE]; exact hA1
  ext N
  rcases Nat.lt_or_ge N 3 with hN | hN
  · -- low orders: `G(A) = x²·(E·F·E(g) − E² + E)`
    have hg0 : constantCoeff (X * E * (X * F)) = 0 := by simp
    have ha := HasSubst.of_constantCoeff_zero' hg0
    have hlow : G Cz A = X ^ 2 * (E * F * subst (X * E * (X * F)) E - E ^ 2 + E) := by
      unfold G; rw [hF, hE, subst_mul ha, subst_X ha]; ring
    have hcE : constantCoeff (subst (X * E * (X * F)) E) = 1 := by
      have h := constantCoeff_subst_of_constantCoeff_zero hg0 E
      rw [hE0, Algebra.algebraMap_self_apply] at h; exact h
    rw [hlow]
    interval_cases N
    · simp [hA0]
    · rw [coeff1, hA0, coeff_X_pow_mul', if_neg (by omega)]
    · rw [show (2 : ℕ) = 1 + 1 from rfl, coeff_succ_X_mul, hA1, coeff_X_pow_mul', if_pos le_rfl,
        Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
      simp [hcE, hE0, hF0]
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [coeff_succ_X_mul, A, coeff_mk, a_eq n (by omega)]
    -- `A ≡ T n (mod xⁿ)`, so the coefficients of `G` agree up to order `n+1`
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hT0 : constantCoeff (T (k + 2)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, T, coeff_mk, if_pos (by omega), a0]
    obtain ⟨ET, hET⟩ := X_dvd_iff.mpr hT0
    have hET0 : constantCoeff ET = 1 := by
      rw [← coeff1, ← hET, T, coeff_mk, if_pos (by omega), a1]
    obtain ⟨D, hD⟩ : X ^ (k + 2) ∣ A - T (k + 2) :=
      X_pow_dvd_iff.mpr fun m hm => by simp [A, T, hm]
    have hAeq : A = X * ET + X ^ (k + 2) * D := by rw [← hET, ← hD]; ring
    obtain ⟨Q, hQ⟩ := keyP ET F D hET0 hF0 k
    rw [← hAeq, ← hET, ← hF] at hQ
    have h0 := congrArg (coeff (k + 3)) hQ
    rw [map_sub, coeff_X_pow_mul', if_neg (by omega), sub_eq_zero] at h0
    exact h0.symm

/-! ## Modulo 2 -/

lemma frob2 (f : (ZMod 2)⟦X⟧) : expand 2 two_ne_zero f = f ^ 2 := by
  have h := FiniteField.PowerSeries.expand_card f
  simp only [ZMod.card] at h
  exact h

noncomputable def C2 : (ZMod 2)⟦X⟧ := map (Int.castRingHom (ZMod 2)) Cz

lemma C2_eq : C2 = X + C2 ^ 2 := by
  have h := congrArg (map (Int.castRingHom (ZMod 2))) Cz_eq
  rw [map_add, map_pow, map_X] at h
  exact h

lemma two_eq : (2 : (ZMod 2)⟦X⟧) = 0 := by
  calc (2 : (ZMod 2)⟦X⟧) = PowerSeries.C (R := ZMod 2) (2 : ZMod 2) := (map_ofNat _ 2).symm
    _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, map_zero]

/-- The mod-2 solution `K = x + x·C`. -/
noncomputable def K : (ZMod 2)⟦X⟧ := X + X * C2

lemma K_sol : Sol C2 K := by
  have hC0 : constantCoeff C2 = 0 := by
    rw [C2, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, Cz0,
      map_zero]
  refine ⟨by simp [K], ?_, ?_⟩
  · rw [K, map_add, coeff1, coeff_X, if_pos rfl, hC0, add_zero]
  · have hKC : K * C2 = X ^ 2 := by
      unfold K
      linear_combination (-X) * C2_eq + (X * C2 - X ^ 2) * two_eq
    unfold G
    rw [hKC, ← expand_apply 2 two_ne_zero, frob2]
    ring

lemma map_A : map (Int.castRingHom (ZMod 2)) A = K := by
  have hA := sol
  have hC0 : constantCoeff C2 = 0 := by
    rw [C2, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, Cz0,
      map_zero]
  have hC1 : coeff 1 C2 = 1 := by rw [C2, coeff_map, Cz1, map_one]
  apply uniq hC0 hC1 _ K_sol
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hA.1,
      map_zero]
  · rw [coeff_map, hA.2.1, map_one]
  · have h := congrArg (map (Int.castRingHom (ZMod 2))) hA.2.2
    rw [map_mul, map_X, map_G _ _ _ hA.1] at h
    exact h

/-- Mod 2, `[xⁿ]C ≠ 0` iff `n` is a power of 2. -/
lemma C2_coeff (n : ℕ) : coeff n C2 ≠ 0 ↔ ∃ k, n = 2 ^ k := by
  have hrec : ∀ m, coeff m C2 = (if m = 1 then 1 else 0) + (if 2 ∣ m then coeff (m / 2) C2 else 0) := by
    intro m
    conv_lhs => rw [C2_eq, ← frob2]
    rw [map_add, coeff_X, coeff_expand]
  have hC0 : coeff 0 C2 = 0 := by
    rw [C2, coeff_map, coeff_zero_eq_constantCoeff_apply, Cz0, map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [add_zero] at hm; subst hm
      rw [hC0]
      simp only [ne_eq, not_true_eq_false, false_iff, not_exists]
      intro k hk; exact absurd hk.symm (by positivity)
    · have hc : coeff n C2 = coeff m C2 := by
        rw [hrec, if_neg (show n ≠ 1 by omega), if_pos ⟨m, by omega⟩, zero_add,
          show n / 2 = m by omega]
      rw [hc]
      refine (ih m (by omega)).trans ?_
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k + 1, by rw [hm, pow_succ]; ring⟩
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · omega
        · exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rw [hrec, if_neg (show ¬ 2 ∣ n by omega), add_zero]
    constructor
    · intro h
      split_ifs at h with h1
      · exact ⟨0, by simp [h1]⟩
      · exact absurd rfl h
    · rintro ⟨k, hk⟩
      rcases k with _ | k
      · simp at hk; rw [if_pos hk]; exact one_ne_zero
      · exfalso; rw [pow_succ] at hk; omega

/-- **A374570, parity conjecture**: for `n > 1`, `a(n)` is odd iff `n = 2^k + 1`. -/
theorem oeis_A374570_parity (n : ℕ) (hn : 2 ≤ n) : Odd (a n) ↔ ∃ k, n = 2 ^ k + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := congrArg (coeff (m + 1)) map_A
  rw [coeff_map, K, map_add, coeff_X, if_neg (by omega), zero_add, coeff_succ_X_mul, A,
    coeff_mk] at h
  have hz := ZMod.intCast_zmod_eq_zero_iff_dvd (a (m + 1)) 2
  push_cast at hz
  rw [← Int.not_even_iff_odd, even_iff_two_dvd, ← hz]
  simp only [eq_intCast] at h
  rw [h, ← ne_eq, C2_coeff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩

end A374570

#print axioms A374570.oeis_A374570_parity
#print axioms A374570.sol
