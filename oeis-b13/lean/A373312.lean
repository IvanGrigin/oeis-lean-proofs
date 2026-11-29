import Mathlib

/-!
# A373312 — parity

`A(x)² = A(x·A(x)/(1 − A(x))²)`, `A = x + 2x² + 9x³ + …`.
Conjecture (entry): `a(n)` is odd iff `n = 2^k − 1` for some `k ≥ 1`.

* With `u = 1/(1−B)`, `W(B) = x·B·u²` and `G(B) = B(W(B)) − B² + x·B`, the equation is `x·A = G(A)`.
  If `B(0) = 0`, `[x¹]B = 1`, then `[x^{n+1}]G(B)` depends only on `B mod xⁿ` (`keyP`): the order-(n+1)
  contributions of a change `xⁿD` are `d₀` (from `B(W)`), `−2d₀` (from `B²`), `d₀` (from `x·B`).
  Hence uniqueness (`uniq`) and the recursion defining `a` (`sol`). The equation alone does not fix
  `a(1)` (`a(1)² = a(1)²`); the entry has `a(1) = 1`.
* Modulo 2, let `K = x·c(x²)` (`c` = Catalan series), so `K = x + x·K²`. Then `x·K = x²(1 + K²)
  = x²(1 − K)²`, i.e. `W(K) = x²`, and `K(W(K)) = K(x²) = K²` (Frobenius): `K` solves the equation,
  so `A ≡ K`. Modulo 2, `K = x + x·K(x²)` gives `[xⁿ]K ≡ 1` iff `n + 1` is a power of 2 (`≥ 2`).
Composition is Mathlib's `PowerSeries.subst`; `1/(1−B)` is `invOfUnit (1 − B) 1`.
-/

open PowerSeries

namespace A373312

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

/-- `1/(1−B)`. -/
noncomputable def inv1 (B : R⟦X⟧) : R⟦X⟧ := invOfUnit (1 - B) 1

lemma inv1_mul {B : R⟦X⟧} (hB : constantCoeff B = 0) : inv1 B * (1 - B) = 1 :=
  invOfUnit_mul _ _ (by simp [hB])

lemma cc_inv1 (B : R⟦X⟧) : constantCoeff (inv1 B) = 1 := by
  simp [inv1, constantCoeff_invOfUnit]

/-- `W(B) = x·B/(1−B)²`. -/
noncomputable def W (B : R⟦X⟧) : R⟦X⟧ := X * B * inv1 B ^ 2

/-- `G(B) = B(W(B)) − B² + x·B`; the entry's equation `A² = A(W(A))` is `x·A = G(A)`. -/
noncomputable def G (B : R⟦X⟧) : R⟦X⟧ := subst (W B) B - B ^ 2 + X * B

lemma coeff1 (E : R⟦X⟧) : coeff 1 (X * E) = constantCoeff E := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]

lemma keyP (E D : R⟦X⟧) (hE : constantCoeff E = 1) (k : ℕ) :
    X ^ (k + 4) ∣ G (X * E + X ^ (k + 2) * D) - G (X * E) := by
  have hB0 : constantCoeff (X * E) = 0 := by simp
  have hB'0 : constantCoeff (X * E + X ^ (k + 2) * D) = 0 := by simp
  set u := inv1 (X * E) with hudef
  set u' := inv1 (X * E + X ^ (k + 2) * D) with hu'def
  have hU := inv1_mul hB0
  have hU' := inv1_mul hB'0
  rw [← hudef] at hU
  rw [← hu'def] at hU'
  have hcu : constantCoeff u = 1 := cc_inv1 _
  have hcu' : constantCoeff u' = 1 := cc_inv1 _
  have hu : u' - u = u * u' * (X ^ (k + 2) * D) := by
    linear_combination (-u') * hU + u * hU'
  have hg0 : constantCoeff (X * (X * E) * u ^ 2) = 0 := by simp
  have hg'0 : constantCoeff (X * (X * E + X ^ (k + 2) * D) * u' ^ 2) = 0 := by simp
  have ha := HasSubst.of_constantCoeff_zero' hg0
  have ha' := HasSubst.of_constantCoeff_zero' hg'0
  have hgg : X * (X * E + X ^ (k + 2) * D) * u' ^ 2 - X * (X * E) * u ^ 2 =
      X ^ (k + 3) * (D * (u' ^ 2 + X * E * u * u' * (u' + u))) := by
    linear_combination X * (X * E) * (u' + u) * hu
  obtain ⟨L, hL⟩ : X ^ (k + 3) ∣
      subst (X * (X * E + X ^ (k + 2) * D) * u' ^ 2) E - subst (X * (X * E) * u ^ 2) E :=
    congr_subst hg'0 hg0 (by simp) (by rw [hgg]; exact dvd_mul_right _ _)
  have hcE : constantCoeff (subst (X * (X * E + X ^ (k + 2) * D) * u' ^ 2) E) = 1 := by
    have h := constantCoeff_subst_of_constantCoeff_zero hg'0 E
    rw [hE, Algebra.algebraMap_self_apply] at h
    exact h
  obtain ⟨K, hK⟩ : X ∣ D * (u' ^ 2 + X * E * u * u' * (u' + u)) *
      subst (X * (X * E + X ^ (k + 2) * D) * u' ^ 2) E - 2 * D * E + D :=
    X_dvd_iff.mpr (by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hcE, hE, hcu, hcu',
        constantCoeff_X]
      ring)
  have hpow : (X * (X * E + X ^ (k + 2) * D) * u' ^ 2) ^ (k + 2) =
      X ^ (2 * k + 4) * ((E + X ^ (k + 1) * D) * u' ^ 2) ^ (k + 2) := by
    rw [show X * (X * E + X ^ (k + 2) * D) * u' ^ 2 = X ^ 2 * ((E + X ^ (k + 1) * D) * u' ^ 2) by
      ring, mul_pow, ← pow_mul]
    ring_nf
  unfold G W
  rw [← hudef, ← hu'def, subst_add ha', subst_mul ha', subst_X ha', subst_X_pow_mul hg'0,
    subst_mul ha, subst_X ha, hpow]
  refine ⟨K + X * E * u ^ 2 * L + X ^ k * (((E + X ^ (k + 1) * D) * u' ^ 2) ^ (k + 2) *
    subst (X * (X * E + X ^ (k + 2) * D) * u' ^ 2) D - D ^ 2), ?_⟩
  linear_combination X ^ (k + 3) * hK + (X * (X * E) * u ^ 2) * hL +
    (X * (X * E) * (u' + u) * subst (X * (X * E + X ^ (k + 2) * D) * u' ^ 2) E) * hu

/-- `B` solves the equation with `B(0) = 0`, `[x¹]B = 1`. -/
def Sol (B : R⟦X⟧) : Prop := constantCoeff B = 0 ∧ coeff 1 B = 1 ∧ X * B = G B

lemma uniq {B B' : R⟦X⟧} (hB : Sol B) (hB' : Sol B') : B = B' := by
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
          have hP := keyP E D hE k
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

lemma map_inv1 {S : Type*} [CommRing S] (f : R →+* S) (B : R⟦X⟧) (hB : constantCoeff B = 0) :
    map f (inv1 B) = inv1 (map f B) := by
  have h1 := congrArg (map f) (inv1_mul hB)
  rw [map_mul, map_sub, map_one] at h1
  have hmB : constantCoeff (map f B) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hB,
      map_zero]
  have h2 := inv1_mul hmB
  linear_combination (inv1 (map f B)) * h1 - (map f (inv1 B)) * h2

lemma map_G {S : Type*} [CommRing S] (f : R →+* S) (B : R⟦X⟧) (hB : constantCoeff B = 0) :
    map f (G B) = G (map f B) := by
  unfold G
  have h := map_subst (h := f) (HasSubst.of_constantCoeff_zero' (by simp [W, hB] :
    constantCoeff (W B) = 0)) B
  rw [map_add, map_sub, map_pow, map_mul, map_X]
  rw [show (map f) (subst (W B) B) = subst ((map f) (W B)) ((map f) B) from h]
  rw [W, W, map_mul, map_mul, map_pow, map_X, map_inv1 f B hB]

/-! ## The sequence (over ℤ) -/

/-- `a 0 = 0`, `a 1 = 1`, `a n = [x^{n+1}] G(Σ_{i<n} a(i) xⁱ)` for `n ≥ 2`. -/
noncomputable def a : ℕ → ℤ
  | n => if n < 2 then (if n = 1 then 1 else 0) else
      coeff (n + 1) (G (PowerSeries.mk fun i => if h : i < n then a i else 0))
decreasing_by all_goals first | assumption | omega

noncomputable def T (n : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun i => if i < n then a i else 0

lemma a_eq (n : ℕ) (hn : 2 ≤ n) : a n = coeff (n + 1) (G (T n)) := by
  rw [a, if_neg (by omega)]
  simp only [T, dite_eq_ite]

lemma a0 : a 0 = 0 := by rw [a]; simp

lemma a1 : a 1 = 1 := by rw [a]; simp

/-- The g.f. `A = Σ a(n) xⁿ`. -/
noncomputable def A : ℤ⟦X⟧ := PowerSeries.mk a

/-- `A` satisfies the entry's equation `A² = A(x·A/(1−A)²)` (as `x·A = G(A)`), with `a(1) = 1`. -/
theorem sol : Sol A := by
  have hA0 : constantCoeff A = 0 := by rw [← coeff_zero_eq_constantCoeff_apply, A, coeff_mk, a0]
  have hA1 : coeff 1 A = 1 := by rw [A, coeff_mk, a1]
  refine ⟨hA0, hA1, ?_⟩
  obtain ⟨E, hE⟩ := X_dvd_iff.mpr hA0
  have hE0 : constantCoeff E = 1 := by rw [← coeff1, ← hE]; exact hA1
  ext N
  rcases Nat.lt_or_ge N 3 with hN | hN
  · have hg0 : constantCoeff (X * (X * E) * inv1 (X * E) ^ 2) = 0 := by simp
    have ha := HasSubst.of_constantCoeff_zero' hg0
    have hlow : G A = X ^ 2 * (E * inv1 (X * E) ^ 2 * subst (X * (X * E) * inv1 (X * E) ^ 2) E
        - E ^ 2 + E) := by
      unfold G W; rw [hE, subst_mul ha, subst_X ha]; ring
    have hcE : constantCoeff (subst (X * (X * E) * inv1 (X * E) ^ 2) E) = 1 := by
      have h := constantCoeff_subst_of_constantCoeff_zero hg0 E
      rw [hE0, Algebra.algebraMap_self_apply] at h; exact h
    rw [hlow]
    interval_cases N
    · simp [hA0]
    · rw [coeff1, hA0, coeff_X_pow_mul', if_neg (by omega)]
    · rw [show (2 : ℕ) = 1 + 1 from rfl, coeff_succ_X_mul, hA1, coeff_X_pow_mul', if_pos le_rfl,
        Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
      simp [hcE, hE0, cc_inv1]
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [coeff_succ_X_mul, A, coeff_mk, a_eq n (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hT0 : constantCoeff (T (k + 2)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, T, coeff_mk, if_pos (by omega), a0]
    obtain ⟨ET, hET⟩ := X_dvd_iff.mpr hT0
    have hET0 : constantCoeff ET = 1 := by
      rw [← coeff1, ← hET, T, coeff_mk, if_pos (by omega), a1]
    obtain ⟨D, hD⟩ : X ^ (k + 2) ∣ A - T (k + 2) :=
      X_pow_dvd_iff.mpr fun m hm => by simp [A, T, hm]
    have hAeq : A = X * ET + X ^ (k + 2) * D := by rw [← hET, ← hD]; ring
    obtain ⟨Q, hQ⟩ := keyP ET D hET0 k
    rw [← hAeq, ← hET] at hQ
    have h0 := congrArg (coeff (k + 3)) hQ
    rw [map_sub, coeff_X_pow_mul', if_neg (by omega), sub_eq_zero] at h0
    exact h0.symm

/-! ## Modulo 2 -/

lemma frob2 (f : (ZMod 2)⟦X⟧) : expand 2 two_ne_zero f = f ^ 2 := by
  have h := FiniteField.PowerSeries.expand_card f
  simp only [ZMod.card] at h
  exact h

lemma two_eq : (2 : (ZMod 2)⟦X⟧) = 0 := by
  calc (2 : (ZMod 2)⟦X⟧) = PowerSeries.C (R := ZMod 2) (2 : ZMod 2) := (map_ofNat _ 2).symm
    _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, map_zero]

/-- `Y = x·c(x²)` over `ℤ`, so `Y = x + x·Y²`. -/
noncomputable def Y : ℤ⟦X⟧ := X * expand 2 two_ne_zero (map (Nat.castRingHom ℤ) catalanSeries)

lemma Y_eq : Y = X + X * Y ^ 2 := by
  have h := congrArg (fun f => expand 2 two_ne_zero (map (Nat.castRingHom ℤ) f))
    catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one, expand_X] at h
  unfold Y
  linear_combination (-X) * h

/-- The mod-2 solution. -/
noncomputable def K : (ZMod 2)⟦X⟧ := map (Int.castRingHom (ZMod 2)) Y

lemma K_eq : K = X + X * K ^ 2 := by
  have h := congrArg (map (Int.castRingHom (ZMod 2))) Y_eq
  rw [map_add, map_mul, map_pow, map_X] at h
  exact h

lemma K0 : constantCoeff K = 0 := by
  rw [K_eq]; simp

lemma K_sol : Sol K := by
  refine ⟨K0, ?_, ?_⟩
  · rw [K_eq, map_add, coeff_X, if_pos rfl, coeff1, map_pow, K0]; simp
  · have hU := inv1_mul K0
    have hW : W K = X ^ 2 := by
      unfold W
      linear_combination (inv1 K ^ 2 * X) * K_eq + (inv1 K ^ 2 * X ^ 2 * K) * two_eq
        + X ^ 2 * (inv1 K * (1 - K) + 1) * hU
    unfold G
    rw [hW, ← expand_apply 2 two_ne_zero, frob2]
    ring

lemma map_A : map (Int.castRingHom (ZMod 2)) A = K := by
  have hA := sol
  apply uniq _ K_sol
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hA.1,
      map_zero]
  · rw [coeff_map, hA.2.1, map_one]
  · have h := congrArg (map (Int.castRingHom (ZMod 2))) hA.2.2
    rw [map_mul, map_X, map_G _ _ hA.1] at h
    exact h

/-- Mod 2, `[xⁿ]K ≠ 0` iff `n + 1 = 2^(j+1)`. -/
lemma K_coeff (n : ℕ) : coeff n K ≠ 0 ↔ ∃ j, n + 1 = 2 ^ (j + 1) := by
  have hrec : ∀ m, coeff (m + 1) K = (if m = 0 then 1 else 0) +
      (if 2 ∣ m then coeff (m / 2) K else 0) := by
    intro m
    conv_lhs => rw [K_eq, ← frob2]
    rw [map_add, coeff_succ_X_mul, coeff_expand, coeff_X]
    simp only [show (m + 1 = 1) = (m = 0) from propext (by omega)]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | m
  · rw [coeff_zero_eq_constantCoeff_apply, K0]
    simp only [ne_eq, not_true_eq_false, false_iff, not_exists]
    intro j hj
    have : 2 ≤ 2 ^ (j + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rw [hrec]
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [if_pos (show 2 ∣ m from ⟨r, by omega⟩), show m / 2 = r by omega]
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · have hm : m = 0 := by omega
        subst hm
        rw [if_pos rfl, coeff_zero_eq_constantCoeff_apply, K0, add_zero]
        exact ⟨fun _ => ⟨0, by norm_num⟩, fun _ => one_ne_zero⟩
      · rw [if_neg (show m ≠ 0 by omega), zero_add]
        refine (ih r (by omega)).trans ?_
        constructor
        · rintro ⟨j, hj⟩; exact ⟨j + 1, by rw [pow_succ]; omega⟩
        · rintro ⟨j, hj⟩
          rcases j with _ | j
          · omega
          · exact ⟨j, by rw [pow_succ] at hj; omega⟩
    · rw [if_neg (show m ≠ 0 by omega), if_neg (show ¬ 2 ∣ m by omega), add_zero]
      simp only [ne_eq, not_true_eq_false, false_iff, not_exists]
      intro j hj
      rw [pow_succ] at hj
      omega

/-- **A373312, parity conjecture**: `a(n)` is odd iff `n = 2^k − 1` for some `k ≥ 1`. -/
theorem oeis_A373312_parity (n : ℕ) : Odd (a n) ↔ ∃ k, 1 ≤ k ∧ n = 2 ^ k - 1 := by
  have h := congrArg (coeff n) map_A
  rw [coeff_map, A, coeff_mk] at h
  have hz := ZMod.intCast_zmod_eq_zero_iff_dvd (a n) 2
  push_cast at hz
  rw [← Int.not_even_iff_odd, even_iff_two_dvd, ← hz]
  simp only [eq_intCast] at h
  rw [h, ← ne_eq, K_coeff]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨j + 1, by omega, by omega⟩
  · rintro ⟨k, hk, hn⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    exact ⟨j, by omega⟩

end A373312

#print axioms A373312.oeis_A373312_parity
#print axioms A373312.sol
