import Mathlib

/-!
# A378575 (mod 4) and A378576 (mod 5): `A = x + x·A^{∘l}`

A378575: `A(x) = x + x·A(A(A(A(A(x)))))` (l = 5); conjecture `a(n) ≡ 1 (mod 4)`.
A378576: `A(x) = x + x·A^{∘6}(x)` (l = 6); conjecture `a(n) ≡ 1 (mod 5)`.

General theorem: for the solution of `A = x + x·A^{∘(m+1)}` one has `a(n) ≡ 1 (mod m)` for `n ≥ 1`.
* `congr_subst`: substitution respects congruence modulo `xⁿ` (for inner series with zero constant
  term); hence so do iterates (`congr_it`), and the equation has a unique solution (`uniq`).
* `it_G`: the `k`-th iterate of `G = x/(1−x)` is `x/(1−kx)`. Over `ℤ/m`, `m+1 = 1`, so `G` solves the
  equation; by uniqueness `A ≡ G (mod m)`, and every coefficient of `G` (n ≥ 1) is 1.
Composition is Mathlib's `PowerSeries.subst`; `it A k` is the `k`-th iterate (`it A 0 = X`).
-/

open PowerSeries

namespace A378575

variable {R : Type*} [CommRing R]

/-- `k`-th iterate: `it A 0 = X`, `it A (k+1) = A ∘ (it A k)`. -/
noncomputable def it (A : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => X
  | k + 1 => subst (it A k) A

lemma cc_it (A : R⟦X⟧) (hA : constantCoeff A = 0) (k : ℕ) : constantCoeff (it A k) = 0 := by
  induction k with
  | zero => simp [it]
  | succ k ih => exact constantCoeff_subst_eq_zero ih A hA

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

lemma congr_it {A A' : R⟦X⟧} {n : ℕ} (hA : constantCoeff A = 0) (hA' : constantCoeff A' = 0)
    (h : X ^ n ∣ A - A') (k : ℕ) : X ^ n ∣ it A k - it A' k := by
  induction k with
  | zero => simp [it]
  | succ k ih => exact congr_subst (cc_it A hA k) (cc_it A' hA' k) h ih

/-- `B` solves `B = x + x·B^{∘l}`. -/
def IsSol (l : ℕ) (B : R⟦X⟧) : Prop := B = X + X * it B l

lemma cc_sol {l : ℕ} {B : R⟦X⟧} (hB : IsSol l B) : constantCoeff B = 0 := by
  rw [hB]; simp

lemma coeff_succ_sol {l : ℕ} {B : R⟦X⟧} (hB : IsSol l B) (j : ℕ) :
    coeff (j + 1) B = coeff (j + 1) (X : R⟦X⟧) + coeff j (it B l) := by
  conv_lhs => rw [hB]
  rw [map_add, coeff_succ_X_mul]

/-- Uniqueness of the solution. -/
lemma uniq {l : ℕ} {B B' : R⟦X⟧} (hB : IsSol l B) (hB' : IsSol l B') : B = B' := by
  have main : ∀ n, (X : R⟦X⟧) ^ n ∣ B - B' := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine X_pow_dvd_iff.mpr fun m hm => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact X_pow_dvd_iff.mp ih m hm
      · rw [map_sub, sub_eq_zero]
        rcases m with _ | j
        · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, cc_sol hB,
            cc_sol hB']
        · rw [coeff_succ_sol hB, coeff_succ_sol hB']
          have := congr_it (cc_sol hB) (cc_sol hB') ih l
          have h0 := X_pow_dvd_iff.mp this j (by omega)
          rw [map_sub, sub_eq_zero] at h0
          rw [h0]
  ext n
  have h0 := X_pow_dvd_iff.mp (main (n + 1)) n (by omega)
  rwa [map_sub, sub_eq_zero] at h0

lemma map_it {S : Type*} [CommRing S] (f : R →+* S) (A : R⟦X⟧) (hA : constantCoeff A = 0) (k : ℕ) :
    map f (it A k) = it (map f A) k := by
  induction k with
  | zero => simp [it]
  | succ k ih =>
    simp only [it]
    rw [← ih]
    exact map_subst (HasSubst.of_constantCoeff_zero' (cc_it A hA k)) A

/-! ## The sequence (over ℤ) -/

/-- `a l 0 = 0`, `a l (n+1) = [n=0] + [xⁿ] (Σ_{i≤n} a l i · xⁱ)^{∘l}`. -/
noncomputable def a (l : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => (if n = 0 then 1 else 0) +
      coeff n (it (PowerSeries.mk fun i => if h : i < n + 1 then a l i else 0) l)
decreasing_by all_goals first | assumption | omega

noncomputable def T (l m : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun i => if i < m then a l i else 0

lemma a_succ (l n : ℕ) : a l (n + 1) = (if n = 0 then 1 else 0) + coeff n (it (T l (n + 1)) l) := by
  rw [a]; simp only [T, dite_eq_ite]

lemma a_zero (l : ℕ) : a l 0 = 0 := by rw [a]

/-- The g.f. -/
noncomputable def A (l : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (a l)

/-- The g.f. satisfies the entry's equation `A = x + x·A^{∘l}`. -/
theorem sol (l : ℕ) : IsSol l (A l) := by
  unfold IsSol
  ext n
  rcases n with _ | n
  · simp [A, a_zero]
  · rw [map_add, coeff_succ_X_mul, A, coeff_mk, a_succ, coeff_X]
    have hcA : constantCoeff (A l) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, A, coeff_mk, a_zero]
    have hcT : constantCoeff (T l (n + 1)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, T, coeff_mk, if_pos (by omega), a_zero]
    have hd : (X : ℤ⟦X⟧) ^ (n + 1) ∣ T l (n + 1) - A l :=
      X_pow_dvd_iff.mpr fun m hm => by have := Nat.lt_succ_iff.mp hm; simp [T, A, this]
    have h0 := X_pow_dvd_iff.mp (congr_it hcT hcA hd l) n (by omega)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0]
    simp [A]

/-! ## `x/(1−x)` and its iterates -/

/-- `M c = 1/(1 − c x)`. -/
noncomputable def M (c : R) : R⟦X⟧ := rescale c (mk 1)

lemma hM (c : R) : M c * (1 - C c * X) = 1 := by
  have := congrArg (rescale c) (mk_one_mul_one_sub_eq_one R)
  simpa [M, map_mul, map_sub, rescale_X] using this

lemma step (c : R) : subst (X * M c) (X * mk 1 : R⟦X⟧) = X * M (c + 1) := by
  have hB : constantCoeff (X * M c) = 0 := by simp
  have ha := HasSubst.of_constantCoeff_zero' hB
  set Q := subst (X * M c) (mk 1 : R⟦X⟧) with hQdef
  have e2 : Q * (1 - X * M c) = 1 := by
    have := congrArg (subst (X * M c)) (mk_one_mul_one_sub_eq_one R)
    rw [subst_mul ha, subst_sub ha, subst_X ha, ← coe_substAlgHom ha, map_one] at this
    rw [hQdef, ← coe_substAlgHom ha]
    exact this
  have e1 := hM c
  have e3 := hM (c + 1)
  have e4 : (C (c + 1) : R⟦X⟧) = C c + 1 := by rw [map_add, map_one]
  rw [subst_mul ha, subst_X ha, ← hQdef]
  have key : M c * Q = M (c + 1) := by
    linear_combination (-(M c * Q)) * e3 + M (c + 1) * ((Q * (1 - X * M c) + M c * Q * X) * e1 + e2
      - M c * Q * X * e4)
  rw [mul_assoc, key]

lemma M_zero : M (0 : R) = 1 := by
  ext n
  rcases n with _ | n <;> simp [M]

lemma it_G (k : ℕ) : it (X * mk 1 : R⟦X⟧) k = X * M (k : R) := by
  induction k with
  | zero => simp [it, M_zero]
  | succ k ih =>
    simp only [it]
    rw [ih, step]
    push_cast
    rfl

lemma G_sol (m : ℕ) : IsSol (m + 1) (X * mk 1 : (ZMod m)⟦X⟧) := by
  unfold IsSol
  rw [it_G]
  have h1 : ((m + 1 : ℕ) : ZMod m) = 1 := by simp
  rw [h1, M, rescale_one, RingHom.id_apply]
  have := mk_one_mul_one_sub_eq_one (ZMod m)
  linear_combination X * this

/-- **General theorem**: the solution of `A = x + x·A^{∘(m+1)}` satisfies `a(n) ≡ 1 (mod m)`, n ≥ 1. -/
theorem mod_m (m n : ℕ) (hn : 1 ≤ n) : a (m + 1) n ≡ 1 [ZMOD m] := by
  have hcA : constantCoeff (A (m + 1)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, A, coeff_mk, a_zero]
  have hmap : IsSol (m + 1) (map (Int.castRingHom (ZMod m)) (A (m + 1))) := by
    have h := congrArg (map (Int.castRingHom (ZMod m))) (sol (m + 1))
    unfold IsSol
    conv_lhs => rw [h]
    rw [map_add, map_mul, map_X, map_it _ _ hcA]
  have hu := uniq hmap (G_sol m)
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h := congrArg (coeff (j + 1)) hu
  rw [coeff_map, coeff_succ_X_mul, A, coeff_mk, coeff_mk] at h
  have h' : ((a (m + 1) (j + 1) : ℤ) : ZMod m) = ((1 : ℤ) : ZMod m) := by simpa using h
  exact (ZMod.intCast_eq_intCast_iff _ _ m).mp h'

/-- **A378575**: for `A = x + x·A^{∘5}`, `a(n) ≡ 1 (mod 4)` for `n ≥ 1`. -/
theorem oeis_A378575 (n : ℕ) (hn : 1 ≤ n) : a 5 n ≡ 1 [ZMOD 4] := mod_m 4 n hn

/-- **A378576**: for `A = x + x·A^{∘6}`, `a(n) ≡ 1 (mod 5)` for `n ≥ 1`. -/
theorem oeis_A378576 (n : ℕ) (hn : 1 ≤ n) : a 6 n ≡ 1 [ZMOD 5] := mod_m 5 n hn

end A378575

#print axioms A378575.oeis_A378575
#print axioms A378575.oeis_A378576
#print axioms A378575.sol
