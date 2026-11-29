import Mathlib

/-!
# A377100 — a(n) ≡ 1 (mod 3)

The g.f. `A(x) = Σ_{n≥1} a(n) xⁿ` satisfies `A(x) = A(x³)/A(x²) + A(x)²`.
Conjecture (entry): `a(n) ≡ 1 (mod 3)` for `n ≥ 1`.

Since `A(x²)` is a non-zero-divisor, the equation is `E(A) = 0`, where
`E(B) = B·B(x²) − B(x³) − B²·B(x²)` (`gf_eq` restates it with the quotient `Y = A(x³)/A(x²)`).
* `key`: if `B = X·C` and `n = k+2`, then `[x^{n+2}] E(B + xⁿD) = [x^{n+2}] E(B) + D(0)·C(0)`.
  So `E(B) = 0`, `B(0) = 0`, `[x¹]B = 1` determine `B` (`uniq`). It also gives the recursion that
  defines `a` (`E_A`).
* Modulo 3, `G = x/(1−x)` satisfies `E(G) = 0`: with `u = 1−x` one has `u³ = 1 − x³`
  and `u(1−2x) = u(1+x) = 1 − x²`. By `uniq`, `A ≡ G`, i.e. every `a(n) ≡ 1`.
-/

open PowerSeries

namespace A377100

variable {R : Type*} [CommRing R]

/-- `E(B) = B·B(x²) − B(x³) − B²·B(x²)`; the entry's equation is `E(A) = 0`. -/
noncomputable def E (B : R⟦X⟧) : R⟦X⟧ :=
  B * expand 2 two_ne_zero B - expand 3 three_ne_zero B - B ^ 2 * expand 2 two_ne_zero B

lemma cc_expand (p : ℕ) (hp : p ≠ 0) (B : R⟦X⟧) :
    constantCoeff (expand p hp B) = constantCoeff B := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_expand]
  simp

lemma key (C D : R⟦X⟧) (k : ℕ) :
    coeff (k + 4) (E (X * C + X ^ (k + 2) * D)) =
      coeff (k + 4) (E (X * C)) + coeff 0 D * coeff 0 C := by
  have h : E (X * C + X ^ (k + 2) * D) = E (X * C)
      + X ^ (k + 4) * (D * expand 2 two_ne_zero C)
      + X ^ (k + 5) * (X ^ k * C * expand 2 two_ne_zero D
        + X ^ (2 * k + 1) * D * expand 2 two_ne_zero D - X ^ (2 * k + 1) * expand 3 three_ne_zero D
        - 2 * C * D * expand 2 two_ne_zero C - 2 * X ^ (2 * k + 2) * C * D * expand 2 two_ne_zero D
        - X ^ (k + 1) * D ^ 2 * expand 2 two_ne_zero C
        - X ^ (3 * k + 3) * D ^ 2 * expand 2 two_ne_zero D
        - X ^ (k + 1) * C ^ 2 * expand 2 two_ne_zero D) := by
    unfold E
    simp only [map_add, map_mul, map_pow, expand_X]
    ring
  rw [h, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', if_pos le_rfl, if_neg (by omega),
    Nat.sub_self, add_zero]
  congr 1
  simp only [coeff_zero_eq_constantCoeff_apply, map_mul, cc_expand]

/-- Uniqueness: `E(B) = 0` with `B(0) = 0`, `[x¹]B = 1` has at most one solution. -/
lemma uniq (B B' : R⟦X⟧) (h0 : coeff 0 B = 0) (h0' : coeff 0 B' = 0)
    (h1 : coeff 1 B = 1) (h1' : coeff 1 B' = 1) (hE : E B = 0) (hE' : E B' = 0) : B = B' := by
  have main : ∀ n, ∀ m < n, coeff m B = coeff m B' := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact ih m hm
      · rcases m with _ | _ | k
        · rw [h0, h0']
        · rw [h1, h1']
        · obtain ⟨C, hC⟩ : X ∣ B := X_dvd_iff.mpr (by rw [← coeff_zero_eq_constantCoeff_apply, h0])
          obtain ⟨D, hD⟩ : X ^ (k + 2) ∣ B' - B :=
            X_pow_dvd_iff.mpr (fun m hm => by rw [map_sub, ih m hm, sub_self])
          have hB' : B' = X * C + X ^ (k + 2) * D := by rw [← hC, ← hD]; ring
          have hc0 : coeff 0 C = 1 := by
            rw [hC, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul] at h1; exact h1
          have hk := key C D k
          rw [← hB', hE', ← hC, hE, map_zero, zero_add, hc0, mul_one] at hk
          rw [hB', map_add, ← hC, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← hk, add_zero]
  ext n
  exact main (n + 1) n (by omega)

/-! ## The sequence -/

/-- Recursion: `a 0 = 0`, `a 1 = 1`, `a n = −[x^{n+2}] E(Σ_{i<n} a(i) xⁱ)` for `n ≥ 2`. -/
noncomputable def a : ℕ → ℤ
  | n => if n < 2 then (if n = 1 then 1 else 0) else
      -coeff (n + 2) (E (PowerSeries.mk fun i => if h : i < n then a i else 0))
decreasing_by all_goals first | assumption | omega

/-- Truncation `Σ_{i<n} a(i) xⁱ`. -/
noncomputable def T (n : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun i => if i < n then a i else 0

lemma a_eq (n : ℕ) (hn : 2 ≤ n) : a n = -coeff (n + 2) (E (T n)) := by
  rw [a, if_neg (by omega)]
  simp only [T, dite_eq_ite]

lemma a0 : a 0 = 0 := by rw [a]; simp

lemma a1 : a 1 = 1 := by rw [a]; simp

/-- The g.f. -/
noncomputable def A : ℤ⟦X⟧ := PowerSeries.mk a

theorem E_A : E A = 0 := by
  ext N
  rw [map_zero]
  obtain ⟨C, hC⟩ : X ∣ A := X_dvd_iff.mpr (by rw [← coeff_zero_eq_constantCoeff_apply]; simp [A, a0])
  have hc0 : constantCoeff C = 1 := by
    have : coeff 1 A = coeff 0 C := by rw [hC, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
    rw [← coeff_zero_eq_constantCoeff_apply, ← this]; simp [A, a1]
  rcases Nat.lt_or_ge N 4 with hN | hN
  · have h3 : E A = X ^ 3 * (C * expand 2 two_ne_zero C - expand 3 three_ne_zero C
        - X * C ^ 2 * expand 2 two_ne_zero C) := by
      rw [hC]; unfold E; simp only [map_mul, map_pow, expand_X]; ring
    rw [h3, coeff_X_pow_mul']
    interval_cases N
    · simp
    · simp
    · simp
    · rw [if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
      simp [cc_expand, hc0]
  · obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
    obtain ⟨CT, hCT⟩ : X ∣ T (k + 2) :=
      X_dvd_iff.mpr (by rw [← coeff_zero_eq_constantCoeff_apply, T, coeff_mk]; simp [a0])
    have hcT : coeff 0 CT = 1 := by
      have : coeff 1 (T (k + 2)) = coeff 0 CT := by
        rw [hCT, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
      rw [← this, T, coeff_mk, if_pos (by omega), a1]
    obtain ⟨D, hD⟩ : X ^ (k + 2) ∣ A - T (k + 2) :=
      X_pow_dvd_iff.mpr (fun m hm => by simp [A, T, hm])
    have hA : A = X * CT + X ^ (k + 2) * D := by rw [← hCT, ← hD]; ring
    have hD0 : coeff 0 D = a (k + 2) := by
      have := congrArg (coeff (k + 2)) hD
      rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at this
      rw [← this]; simp [A, T]
    rw [hA, key, ← hCT, hcT, mul_one, hD0, a_eq (k + 2) (by omega)]
    ring

/-- The entry's equation `A = A(x³)/A(x²) + A²`, with the quotient `Y` (`Y·A(x²) = A(x³)`). -/
theorem gf_eq : ∃ Y : ℤ⟦X⟧, Y * expand 2 two_ne_zero A = expand 3 three_ne_zero A ∧
    A = Y + A ^ 2 := by
  refine ⟨A - A ^ 2, ?_, by ring⟩
  have h := E_A
  unfold E at h
  linear_combination h

/-! ## Modulo 3 -/

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

lemma map_E {S : Type*} [CommRing S] (f : R →+* S) (B : R⟦X⟧) : map f (E B) = E (map f B) := by
  simp [E, map_expand]

lemma E_G : E (X * mk 1 : (ZMod 3)⟦X⟧) = 0 := by
  have h1 : (mk 1 : (ZMod 3)⟦X⟧) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one _
  have h2 : expand 2 two_ne_zero (mk 1 : (ZMod 3)⟦X⟧) * (1 - X ^ 2) = 1 := by
    have := congrArg (expand 2 two_ne_zero) h1
    simpa [map_mul, map_sub, expand_X] using this
  have h3 : expand 3 three_ne_zero (mk 1 : (ZMod 3)⟦X⟧) * (1 - X ^ 3) = 1 := by
    have := congrArg (expand 3 three_ne_zero) h1
    simpa [map_mul, map_sub, expand_X] using this
  have h30 : (3 : (ZMod 3)⟦X⟧) = 0 := by
    calc (3 : (ZMod 3)⟦X⟧) = PowerSeries.C (R := ZMod 3) (3 : ZMod 3) := (map_ofNat _ 3).symm
      _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, map_zero]
  set H : (ZMod 3)⟦X⟧ := mk 1
  set H2 := expand 2 two_ne_zero H
  set H3 := expand 3 three_ne_zero H
  have hZ : (1 - X) ^ 3 * (H * H2 - H3 - X * H ^ 2 * H2) = 0 := by
    linear_combination ((1 - X) ^ 2 * H2 - X * (1 - X) * H2 * (H * (1 - X) + 1)) * h1 - h3 + h2
      + (H2 - H3) * (X ^ 2 - X) * h30
  have hZ' : H * H2 - H3 - X * H ^ 2 * H2 = 0 := by
    calc H * H2 - H3 - X * H ^ 2 * H2 = (H * (1 - X)) ^ 3 * (H * H2 - H3 - X * H ^ 2 * H2) := by
          rw [h1]; ring
      _ = H ^ 3 * ((1 - X) ^ 3 * (H * H2 - H3 - X * H ^ 2 * H2)) := by ring
      _ = 0 := by rw [hZ, mul_zero]
  unfold E
  simp only [map_mul, expand_X]
  linear_combination X ^ 3 * hZ'

lemma map_A : map (Int.castRingHom (ZMod 3)) A = X * mk 1 := by
  apply uniq
  · simp [A, a0]
  · simp
  · simp [A, a1]
  · rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]; simp
  · rw [← map_E, E_A, map_zero]
  · exact E_G

/-- **A377100, conjecture**: `a(n) ≡ 1 (mod 3)` for `n ≥ 1`. -/
theorem oeis_A377100_mod3 (n : ℕ) (hn : 1 ≤ n) : a n ≡ 1 [ZMOD 3] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := congrArg (coeff (m + 1)) map_A
  rw [coeff_map, coeff_succ_X_mul, A, coeff_mk, coeff_mk] at h
  have h' : ((a (m + 1) : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) := by simpa using h
  exact (ZMod.intCast_eq_intCast_iff _ _ 3).mp h'

end A377100

#print axioms A377100.oeis_A377100_mod3
#print axioms A377100.gf_eq
