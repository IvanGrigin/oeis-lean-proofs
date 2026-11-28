/-
A402435Primary (Opus C, 28.11.2026): the file research/A402435/opus-a/lean/A402435Full.lean of
Opus A (sha256 0be6f320ec355712db45d11b7f3133cf29c8d9efa6fa00d16c375b8d8b82449f), copied verbatim,
followed by the definition bridge of research/A386381/opus-c/lean/A386381Def.lean (Opus C) placed in
the same namespace (it uses the single copies of S, T, E, zig, A defined below), and the final
theorems for the primary definition of A386381, the main diagonal of A386363:
  `oeis_A402435_primary`, `oeis_A386381_dvd_primary` (with `A386381 n = R n n`).
The remark "the equivalence ... is NOT formalized" in Opus A's header below is superseded by
`diag_eq_conv` in this file.
-/
/-
OEIS A402435 (Luschny): for every n ≥ 1, v₂(A386381(n)) = n + 1 − A402435(n).
Unconditional Lean formalization (Opus A) of Codex's proof (research/A402435/codex/PROOF.md),
reviewed by Fav 5.2 (research/A402435/fav-5.2/REVIEW.md).

Definitions as in the entries:
* A000111: E n = n!·[xⁿ](sec x + tan x) over ℚ (sec = cos⁻¹, tan = sin·sec), shown to be a natural
  number `zig n`.
* A386381: `A` by Luschny's convolution A(n+2) = Σ_j C(n,j)²·j!·E_j·A(n+1−j), A 0 = A 1 = 1.
  (The entry's primary definition is the diagonal of A386363; the equivalence is Codex's Appendix
  and is NOT formalized.)
* A402435: `a402435`, a transcription of the entry's Maple program (copied from Opus B).

Proof structure:
§1  Lp = (S + T)p for p = Σ A(m+1)xᵐ/(m!)², L = (x·d/dx)′; parity via rescale (−1); equation (1).
§2  Coefficient extraction: W(h+1) = Σ_{r≤h} C(h,r)·W(h−r), W_h = A(2h+2)/4^h (`W_rec2`).
    ℤ₍₂₎ = rationals with odd denominator (`Z2`, `M16`, `E2`), tangent coefficients in ℤ₍₂₎,
    v₂(C(h,r)) ≥ 4 for r ≥ 4, closed forms of C(h,r) for r ≤ 3 and their residues mod 16
    (64-row tables checked by `decide`). Hence W_h ∈ ℤ (`hW`) and congruence (4) (`hrec`).
§3  Opus B's certificate and propagation (copied) ⇒ even n.
§4  Odd n: formulas (5), (6) ⇒ A(2k+1)/(2k)! is a 2-adic unit ⇒ v₂ = 2k − s(2k).
Main theorems: `oeis_A402435`; corollary `oeis_A386381_dvd` (conjecture in A386381:
A060818(n) = 2^(n − s(n)) divides 2·A386381(n)).
-/
import Mathlib

open PowerSeries Finset

namespace A402435


noncomputable def S : ℚ⟦X⟧ := (cos ℚ)⁻¹
noncomputable def T : ℚ⟦X⟧ := sin ℚ * S

theorem coeff_cos (n : ℕ) : coeff n (cos ℚ) = if Even n then (-1) ^ (n / 2) / (n.factorial : ℚ) else 0 := by
  simp [cos, coeff_mk]

theorem coeff_sin (n : ℕ) : coeff n (sin ℚ) = if Even n then 0 else (-1) ^ (n / 2) / (n.factorial : ℚ) := by
  simp [sin, coeff_mk]

theorem dsin : d⁄dX (sin ℚ) = cos ℚ := by
  ext n
  rw [coeff_derivative, coeff_sin, coeff_cos]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ¬ Even (k + k + 1) := Nat.not_even_iff_odd.mpr ⟨k, by ring⟩
    rw [if_neg h1, if_pos ⟨k, rfl⟩, show (k + k + 1) / 2 = (k + k) / 2 by omega,
      Nat.factorial_succ]
    push_cast
    have : ((k + k).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · have h1 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    have h2 : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    rw [if_pos h1, if_neg h2, zero_mul]

theorem dcos : d⁄dX (cos ℚ) = -sin ℚ := by
  ext n
  rw [coeff_derivative, map_neg, coeff_sin, coeff_cos]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ¬ Even (k + k + 1) := Nat.not_even_iff_odd.mpr ⟨k, by ring⟩
    rw [if_neg h1, if_pos ⟨k, rfl⟩]
    simp
  · have h1 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    have h2 : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    rw [if_pos h1, if_neg h2, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show (2 * k + 1) / 2 = k by omega, Nat.factorial_succ (2 * k + 1)]
    push_cast
    have : ((2 * k + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring

theorem cos_const : constantCoeff (cos ℚ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_cos]; simp

theorem sin_const : constantCoeff (sin ℚ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sin]; simp

theorem cos_sq_add_sin_sq : cos ℚ ^ 2 + sin ℚ ^ 2 = 1 := by
  apply derivative.ext
  · rw [sq, sq, map_add, Derivation.leibniz, Derivation.leibniz, dsin, dcos, derivative_one]
    simp only [smul_eq_mul]
    ring
  · rw [map_add, map_pow, map_pow, cos_const, sin_const, map_one]; norm_num

theorem S_mul_cos : S * cos ℚ = 1 :=
  PowerSeries.inv_mul_cancel _ (by rw [cos_const]; norm_num)

theorem dS : d⁄dX S = S * T := by
  show d⁄dX (cos ℚ)⁻¹ = (cos ℚ)⁻¹ * (sin ℚ * (cos ℚ)⁻¹)
  rw [derivative_inv', dcos]
  ring

theorem T_mul_cos : T * cos ℚ = sin ℚ := by
  unfold T
  rw [mul_assoc, S_mul_cos, mul_one]

theorem dT : d⁄dX T = 1 + T ^ 2 := by
  have h : d⁄dX T = sin ℚ * (S * T) + S * cos ℚ := by
    show d⁄dX (sin ℚ * S) = _
    rw [Derivation.leibniz, dsin, dS, smul_eq_mul, smul_eq_mul]
  rw [h, S_mul_cos]
  unfold T
  ring

theorem S_sq : S ^ 2 = 1 + T ^ 2 := by
  have h := congrArg (fun f => S ^ 2 * f) cos_sq_add_sin_sq
  simp only [mul_one] at h
  rw [← h]
  have e : S ^ 2 * (cos ℚ ^ 2 + sin ℚ ^ 2) = (S * cos ℚ) ^ 2 + (S * sin ℚ) ^ 2 := by ring
  rw [e, S_mul_cos]
  unfold T
  ring

/-! ### Parity -/

theorem rescale_cos : rescale (-1 : ℚ) (cos ℚ) = cos ℚ := by
  ext n
  rw [coeff_rescale, coeff_cos]
  split_ifs with h
  · rw [h.neg_one_pow, one_mul]
  · rw [mul_zero]

theorem rescale_sin : rescale (-1 : ℚ) (sin ℚ) = -sin ℚ := by
  ext n
  rw [coeff_rescale, map_neg, coeff_sin]
  split_ifs with h
  · simp
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring

theorem rescale_S : rescale (-1 : ℚ) S = S := by
  have h1 : rescale (-1 : ℚ) S * cos ℚ = 1 := by
    rw [← rescale_cos, ← map_mul, S_mul_cos, map_one]
  calc rescale (-1 : ℚ) S = rescale (-1 : ℚ) S * (cos ℚ * S) := by
        rw [mul_comm (cos ℚ) S, S_mul_cos, mul_one]
    _ = S := by rw [← mul_assoc, h1, one_mul]

theorem rescale_T : rescale (-1 : ℚ) T = -T := by
  unfold T
  rw [map_mul, rescale_sin, rescale_S]
  ring

theorem S_odd (n : ℕ) (hn : ¬ Even n) : coeff n S = 0 := by
  have h := congrArg (coeff n) rescale_S
  rw [coeff_rescale, (Nat.not_even_iff_odd.mp hn).neg_one_pow] at h
  linarith

theorem T_even (n : ℕ) (hn : Even n) : coeff n T = 0 := by
  have h := congrArg (coeff n) rescale_T
  rw [coeff_rescale, hn.neg_one_pow, map_neg] at h
  linarith

/-! ### Exponential generating functions -/

/-- n!·[xⁿ](f·g) = Σ_k C(n,k)·(k!·[x^k]f)·((n−k)!·[x^(n−k)]g). -/
theorem egf_mul (f g : ℚ⟦X⟧) (n : ℕ) :
    (n.factorial : ℚ) * coeff n (f * g) = ∑ k ∈ range (n + 1), (n.choose k : ℚ) *
      ((k.factorial : ℚ) * coeff k f) * (((n - k).factorial : ℚ) * coeff (n - k) g) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
  have h' : (n.factorial : ℚ) = (n.choose k : ℚ) * k.factorial * (n - k).factorial := by
    exact_mod_cast h.symm
  rw [h']
  ring

/-- The secant and tangent numbers. -/
noncomputable def sn (n : ℕ) : ℚ := n.factorial * coeff n S
noncomputable def tn (n : ℕ) : ℚ := n.factorial * coeff n T

theorem coeff_succ_eq (f : ℚ⟦X⟧) (n : ℕ) :
    ((n + 1).factorial : ℚ) * coeff (n + 1) f = n.factorial * coeff n (d⁄dX f) := by
  rw [coeff_derivative, Nat.factorial_succ]
  push_cast
  ring

theorem sn_succ (n : ℕ) :
    sn (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℚ) * sn k * tn (n - k) := by
  unfold sn tn
  rw [coeff_succ_eq, dS, egf_mul]

theorem tn_succ (n : ℕ) :
    tn (n + 1) = (if n = 0 then 1 else 0) + ∑ k ∈ range (n + 1), (n.choose k : ℚ) * tn k * tn (n - k) := by
  unfold tn
  rw [coeff_succ_eq, dT, map_add, mul_add, sq, egf_mul]
  congr 1
  rw [coeff_one]
  split_ifs <;> simp_all

theorem sn_zero : sn 0 = 1 := by
  unfold sn S
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, cos_const]
  simp

theorem tn_zero : tn 0 = 0 := by
  unfold tn T
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, sin_const, zero_mul, mul_zero]

/-- Secant and tangent numbers are natural numbers. -/
theorem st_nat (n : ℕ) : (∃ z : ℕ, sn n = z) ∧ (∃ z : ℕ, tn n = z) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · exact ⟨⟨1, by rw [sn_zero]; simp⟩, ⟨0, by rw [tn_zero]; simp⟩⟩
  · have hs : ∀ k ∈ range (n + 1), ∃ z : ℕ, (n.choose k : ℚ) * sn k * tn (n - k) = z := by
      intro k hk
      simp only [Finset.mem_range] at hk
      obtain ⟨a, ha⟩ := (ih k (by omega)).1
      obtain ⟨b, hb⟩ := (ih (n - k) (by omega)).2
      exact ⟨n.choose k * a * b, by rw [ha, hb]; push_cast; ring⟩
    have ht : ∀ k ∈ range (n + 1), ∃ z : ℕ, (n.choose k : ℚ) * tn k * tn (n - k) = z := by
      intro k hk
      simp only [Finset.mem_range] at hk
      obtain ⟨a, ha⟩ := (ih k (by omega)).2
      obtain ⟨b, hb⟩ := (ih (n - k) (by omega)).2
      exact ⟨n.choose k * a * b, by rw [ha, hb]; push_cast; ring⟩
    have sum_nat : ∀ (g : ℕ → ℚ), (∀ k ∈ range (n + 1), ∃ z : ℕ, g k = z) →
        ∃ z : ℕ, ∑ k ∈ range (n + 1), g k = z := by
      intro g hg
      choose! zz hzz using hg
      exact ⟨∑ k ∈ range (n + 1), zz k, by rw [Nat.cast_sum]; exact Finset.sum_congr rfl hzz⟩
    obtain ⟨a, ha⟩ := sum_nat _ hs
    obtain ⟨b, hb⟩ := sum_nat _ ht
    refine ⟨⟨a, by rw [sn_succ, ha]⟩, ⟨(if n = 0 then 1 else 0) + b, by rw [tn_succ, hb]; push_cast; split_ifs <;> simp⟩⟩

/-- A000111: E(n) = n!·[xⁿ](sec x + tan x). -/
noncomputable def E (n : ℕ) : ℚ := n.factorial * coeff n (S + T)

theorem E_eq (n : ℕ) : E n = sn n + tn n := by
  unfold E sn tn; rw [map_add]; ring

theorem E_nat (n : ℕ) : ∃ z : ℕ, E n = z := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := st_nat n
  exact ⟨a + b, by rw [E_eq, ha, hb]; push_cast; rfl⟩

/-- The zigzag numbers as natural numbers. -/
noncomputable def zig (n : ℕ) : ℕ := Classical.choose (E_nat n)

theorem zig_spec (n : ℕ) : (zig n : ℚ) = E n := (Classical.choose_spec (E_nat n)).symm


/-! ## A386381 and the power series p -/

/-- A386381 via Luschny's convolution formula of the entry. -/
noncomputable def A : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => ∑ j ∈ range (n + 1), (n.choose j) ^ 2 * j.factorial * zig j * A (n + 1 - j)
decreasing_by omega

theorem A_succ_succ (n : ℕ) : (A (n + 2) : ℚ) =
    ∑ j ∈ range (n + 1), ((n.choose j : ℕ) : ℚ) ^ 2 * j.factorial * E j * A (n + 1 - j) := by
  rw [A]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [zig_spec]

/-- p = Σ_m A(m+1) x^m/(m!)². -/
noncomputable def p : ℚ⟦X⟧ := PowerSeries.mk fun m => (A (m + 1) : ℚ) / (m.factorial : ℚ) ^ 2

/-- L f = (x f′)′. -/
noncomputable def L (f : ℚ⟦X⟧) : ℚ⟦X⟧ := d⁄dX (X * d⁄dX f)

theorem coeff_L (f : ℚ⟦X⟧) (m : ℕ) : coeff m (L f) = ((m : ℚ) + 1) ^ 2 * coeff (m + 1) f := by
  unfold L
  rw [coeff_derivative, coeff_succ_X_mul, coeff_derivative]
  ring

theorem coeff_SpT (k : ℕ) : coeff k (S + T) = E k / k.factorial := by
  unfold E
  have : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem Lp_eq : L p = (S + T) * p := by
  ext m
  rw [coeff_L, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [p, coeff_mk, coeff_SpT]
  rw [show m + 1 + 1 = m + 2 by ring, A_succ_succ, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  have hjm : j ≤ m := by omega
  rw [show m - j + 1 = m + 1 - j by omega]
  have h1 := Nat.choose_mul_factorial_mul_factorial hjm
  have h2 : ((m.choose j : ℕ) : ℚ) = (m.factorial : ℚ) / (j.factorial * (m - j).factorial) := by
    rw [Nat.cast_choose ℚ hjm]
  rw [h2, Nat.factorial_succ]
  have a1 : (m.factorial : ℚ) ≠ 0 := by positivity
  have a2 : (j.factorial : ℚ) ≠ 0 := by positivity
  have a3 : ((m - j).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-! ## Parity via σ = rescale (−1) -/

noncomputable abbrev σ : ℚ⟦X⟧ →+* ℚ⟦X⟧ := rescale (-1 : ℚ)

theorem σ_L (f : ℚ⟦X⟧) : σ (L f) = -L (σ f) := by
  ext m
  rw [map_neg, coeff_rescale, coeff_L, coeff_L, coeff_rescale, pow_succ]
  ring

theorem L_add (f g : ℚ⟦X⟧) : L (f + g) = L f + L g := by
  unfold L; rw [map_add, mul_add, map_add]

theorem L_sub (f g : ℚ⟦X⟧) : L (f - g) = L f - L g := by
  unfold L; rw [map_sub, mul_sub, map_sub]

theorem L_neg (f : ℚ⟦X⟧) : L (-f) = -L f := by
  unfold L; rw [map_neg, mul_neg, map_neg]

/-- 2·(odd part) and 2·(even part) of p. -/
noncomputable def V2 : ℚ⟦X⟧ := p - σ p
noncomputable def P2 : ℚ⟦X⟧ := p + σ p
noncomputable def u2 : ℚ⟦X⟧ := S * P2

theorem Lσp : L (σ p) = (T - S) * σ p := by
  have h := σ_L p
  rw [Lp_eq, map_mul, map_add, rescale_S, rescale_T] at h
  linear_combination h

theorem LV2 : L V2 = S * P2 + T * V2 := by
  unfold V2 P2
  rw [L_sub, Lp_eq, Lσp]
  ring

theorem LP2 : L P2 = S * V2 + T * P2 := by
  unfold V2 P2
  rw [L_add, Lp_eq, Lσp]
  ring

theorem P2_eq : P2 = cos ℚ * u2 := by
  unfold u2
  rw [← mul_assoc, mul_comm (cos ℚ) S, S_mul_cos, one_mul]

theorem E1 : L V2 = u2 + T * V2 := by rw [LV2]; rfl

theorem E2 : L (cos ℚ * u2) = S * V2 + sin ℚ * u2 := by
  rw [← P2_eq, LP2, P2_eq, ← mul_assoc, T_mul_cos]

/-! ## The product rule for L and equation (1) -/

theorem L_mul (f g : ℚ⟦X⟧) :
    L (f * g) = L f * g + f * L g + 2 * X * d⁄dX f * d⁄dX g := by
  unfold L
  simp only [Derivation.leibniz, map_add, smul_eq_mul, derivative_X, mul_add]
  ring

theorem L_cos : L (cos ℚ) = -(sin ℚ + X * cos ℚ) := by
  unfold L
  rw [dcos, mul_neg, map_neg, Derivation.leibniz, dsin, derivative_X, smul_eq_mul, smul_eq_mul]
  ring

theorem dT2 : d⁄dX (1 + T ^ 2) = 2 * T * (1 + T ^ 2) := by
  rw [map_add, derivative_one, sq, Derivation.leibniz, dT]
  simp only [smul_eq_mul]
  ring

theorem L_T : L T = (1 + T ^ 2) + 2 * X * T * (1 + T ^ 2) := by
  unfold L
  rw [dT, Derivation.leibniz, dT2, derivative_X, smul_eq_mul, smul_eq_mul]
  ring

theorem S_sin : S * sin ℚ = T := by unfold T; ring

/-- Equation (1) of Codex's proof, for V2 = 2v. -/
theorem eq1 : L (L V2) = X * L V2 + 2 * X * d⁄dX V2 + 2 * V2 +
    T * (2 * X * d⁄dX (L V2) + 3 * L V2 - X * V2) := by
  have hu : u2 = L V2 - T * V2 := by rw [E1]; ring
  have D1 : d⁄dX u2 = d⁄dX (L V2) - (1 + T ^ 2) * V2 - T * d⁄dX V2 := by
    rw [hu, map_sub, Derivation.leibniz, dT, smul_eq_mul, smul_eq_mul]
    ring
  have D2 : L (L V2) = L u2 + L T * V2 + T * L V2 + 2 * X * (1 + T ^ 2) * d⁄dX V2 := by
    have h := congrArg L hu
    rw [L_sub, L_mul, dT] at h
    linear_combination -h
  have E2' := E2
  rw [L_mul, L_cos, dcos] at E2'
  have hc := S_mul_cos
  have hs := S_sin
  have hS2 := S_sq
  have hLu : L u2 = (1 + T ^ 2) * V2 + 2 * T * u2 + X * u2 + 2 * X * T * d⁄dX u2 := by
    linear_combination S * E2' + (X * u2 - L u2) * hc + (2 * u2 + 2 * X * d⁄dX u2) * hs
      + V2 * hS2
  have hLT := L_T
  linear_combination D2 + hLu + (2 * T + X) * hu + (2 * X * T) * D1 + V2 * hLT

/-! ## Coefficients: the recurrence for the odd coefficients -/

/-- The coefficients of 2v. -/
noncomputable def c (d : ℕ) : ℚ := coeff d V2

theorem c_even (d : ℕ) (hd : Even d) : c d = 0 := by
  unfold c V2
  rw [map_sub, coeff_rescale, hd.neg_one_pow, one_mul, sub_self]

theorem c_odd (j : ℕ) : c (2 * j + 1) = 2 * (A (2 * j + 2) : ℚ) / ((2 * j + 1).factorial : ℚ) ^ 2 := by
  unfold c V2
  rw [map_sub, coeff_rescale, (show Odd (2 * j + 1) from ⟨j, rfl⟩).neg_one_pow]
  simp only [p, coeff_mk, show 2 * j + 1 + 1 = 2 * j + 2 by ring]
  ring

/-- Equation (1) without numerals. -/
theorem eq1' : L (L V2) = X * L V2 + X * d⁄dX V2 + X * d⁄dX V2 + V2 + V2 +
    T * (X * d⁄dX (L V2) + X * d⁄dX (L V2) + L V2 + L V2 + L V2 - X * V2) := by
  linear_combination eq1

noncomputable def Fs : ℚ⟦X⟧ := X * d⁄dX (L V2) + X * d⁄dX (L V2) + L V2 + L V2 + L V2 - X * V2

theorem coeff_Fs (j : ℕ) :
    coeff j Fs = (2 * (j : ℚ) + 3) * ((j : ℚ) + 1) ^ 2 * c (j + 1) - (if j = 0 then 0 else c (j - 1)) := by
  unfold Fs c
  rcases j with _ | j
  · simp only [map_sub, map_add, coeff_zero_X_mul, coeff_L]
    simp
    ring
  · simp only [map_sub, map_add, coeff_succ_X_mul, coeff_derivative, coeff_L]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    push_cast
    ring

/-- The raw recurrence: coefficient of x^m in (1), m ≥ 1. -/
theorem raw_rec (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℚ) + 1) ^ 2 * ((m : ℚ) + 2) ^ 2 * c (m + 2) =
      ((m : ℚ) ^ 2 + 2 * m + 2) * c m + ∑ k ∈ range (m + 1), coeff k T * coeff (m - k) Fs := by
  have h := congrArg (coeff m) eq1'
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [show (T * (X * d⁄dX (L V2) + X * d⁄dX (L V2) + L V2 + L V2 + L V2 - X * V2)) = T * Fs from rfl] at h
  simp only [map_add, coeff_L, coeff_succ_X_mul, coeff_derivative] at h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  unfold c
  push_cast at h ⊢
  rw [show j + 1 + 1 + 1 = j + 1 + 2 by ring] at h
  linear_combination h

theorem sum_range_double (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ r ∈ range n, (f (2 * r) + f (2 * r + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- W_h = A(2h+2)/4^h. -/
noncomputable def W (h : ℕ) : ℚ := (A (2 * h + 2) : ℚ) / 4 ^ h

theorem c_W (i : ℕ) : c (2 * i + 1) = 2 * 4 ^ i * W i / ((2 * i + 1).factorial : ℚ) ^ 2 := by
  rw [c_odd]
  unfold W
  have : (4 : ℚ) ^ i ≠ 0 := by positivity
  field_simp

/-- β(h,r) and γ(h,r): the contributions of T_r to W_{h−r} and to W_{h−r−1}. -/
noncomputable def β (h r : ℕ) : ℚ :=
  (((2 * h + 1).factorial : ℚ) / ((2 * (h - r) + 1).factorial : ℚ)) ^ 2 * coeff (2 * r + 1) T *
    (2 * (2 * (h - r) + 1 : ℚ) + 1) * ((2 * (h - r) + 1 : ℚ)) ^ 2 / 4 ^ (r + 1)

noncomputable def γ (h r : ℕ) : ℚ :=
  (((2 * h + 1).factorial : ℚ) / ((2 * (h - r - 1) + 1).factorial : ℚ)) ^ 2 * coeff (2 * r + 1) T /
    4 ^ (r + 2)

/-- One term of the sum, with h = r + t. -/
theorem term_eq (r t : ℕ) :
    coeff (2 * r + 1) T * coeff (2 * (r + t) + 1 - (2 * r + 1)) Fs =
      (((2 * (r + t) + 1).factorial : ℚ) ^ 2)⁻¹ * (2 * 4 ^ (r + t + 1)) *
        (β (r + t) r * W t - (if 0 < t then γ (r + t) r * W (t - 1) else 0)) := by
  rw [show 2 * (r + t) + 1 - (2 * r + 1) = 2 * t by omega, coeff_Fs, c_W]
  unfold β γ
  rw [show r + t - r = t by omega]
  have hf1 : (((2 * (r + t) + 1).factorial : ℚ)) ≠ 0 := by positivity
  have hf2 : (((2 * t + 1).factorial : ℚ)) ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [mul_zero, if_true, lt_irrefl, if_false, sub_zero, add_zero, pow_zero]
    rw [show r + 0 + 1 = r + 1 by ring]
    push_cast
    field_simp
    ring
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [if_neg (by omega), if_pos ht, show 2 * (s + 1) - 1 = 2 * s + 1 by omega, c_W,
      show s + 1 - 1 = s by omega]
    have hf3 : (((2 * s + 1).factorial : ℚ)) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- **The recurrence (2)** in the split form
W(h+1) = (m²+2m+2)/4·W(h) + Σ_{r≤h} β(h,r) W(h−r) − Σ_{r<h} γ(h,r) W(h−r−1), m = 2h+1. -/
theorem W_rec (h : ℕ) :
    W (h + 1) = (((2 * h + 1 : ℕ) : ℚ) ^ 2 + 2 * (2 * h + 1 : ℕ) + 2) / 4 * W h +
      ∑ r ∈ range (h + 1), β h r * W (h - r) - ∑ r ∈ range h, γ h r * W (h - r - 1) := by
  have hr := raw_rec (2 * h + 1) (by omega)
  rw [show 2 * h + 1 + 1 = 2 * (h + 1) by omega, sum_range_double] at hr
  have hTe : ∀ r, coeff (2 * r) T = 0 := fun r => T_even _ ⟨r, by ring⟩
  simp only [hTe, zero_mul, zero_add] at hr
  have hF : ∀ r ∈ range (h + 1), coeff (2 * r + 1) T * coeff (2 * h + 1 - (2 * r + 1)) Fs =
      (((2 * h + 1).factorial : ℚ) ^ 2)⁻¹ * (2 * 4 ^ (h + 1)) *
        (β h r * W (h - r) - (if r < h then γ h r * W (h - r - 1) else 0)) := by
    intro r hr'
    simp only [Finset.mem_range] at hr'
    have := term_eq r (h - r)
    rw [show r + (h - r) = h by omega] at this
    rw [this]
    congr 2
    by_cases hrh : r < h
    · rw [if_pos (by omega), if_pos hrh, show h - r - 1 = h - r - 1 from rfl]
    · rw [if_neg (by omega), if_neg hrh]
  rw [Finset.sum_congr rfl hF, ← Finset.mul_sum, Finset.sum_sub_distrib] at hr
  rw [show ∑ r ∈ range (h + 1), (if r < h then γ h r * W (h - r - 1) else 0) =
      ∑ r ∈ range h, γ h r * W (h - r - 1) by
    rw [Finset.sum_range_succ, if_neg (lt_irrefl h), add_zero]
    exact Finset.sum_congr rfl (fun r hr => by rw [if_pos (Finset.mem_range.mp hr)])] at hr
  rw [show 2 * h + 1 + 2 = 2 * (h + 1) + 1 by ring, c_W, c_W] at hr
  have hfm : (((2 * h + 1).factorial : ℚ)) ≠ 0 := by positivity
  have hf2 : (((2 * (h + 1) + 1).factorial : ℚ)) =
      ((2 * h + 1 : ℕ) + 2) * ((2 * h + 1 : ℕ) + 1) * (2 * h + 1).factorial := by
    rw [show 2 * (h + 1) + 1 = 2 * h + 1 + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [hf2] at hr
  have hK : (2 * 4 ^ (h + 1) / ((2 * h + 1).factorial : ℚ) ^ 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ hK
  have hm1 : (((2 * h + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  have hm2 : (((2 * h + 1 : ℕ) : ℚ) + 2) ≠ 0 := by positivity
  have lhs : 2 * 4 ^ (h + 1) / ((2 * h + 1).factorial : ℚ) ^ 2 * W (h + 1) =
      (((2 * h + 1 : ℕ) : ℚ) + 1) ^ 2 * (((2 * h + 1 : ℕ) : ℚ) + 2) ^ 2 *
        (2 * 4 ^ (h + 1) * W (h + 1) /
          ((((2 * h + 1 : ℕ) : ℚ) + 2) * (((2 * h + 1 : ℕ) : ℚ) + 1) * ((2 * h + 1).factorial : ℚ)) ^ 2) := by
    field_simp
  rw [lhs, hr, pow_succ (4 : ℚ) h]
  field_simp
  ring

/-! ## Rationals with odd denominator (ℤ₍₂₎) and the ideals 2ℤ₍₂₎, 16ℤ₍₂₎ -/

/-- q ∈ ℤ₍₂₎. -/
def Z2 (q : ℚ) : Prop := ∃ a b : ℤ, Odd b ∧ q * b = a
/-- q ∈ 16·ℤ₍₂₎. -/
def M16 (q : ℚ) : Prop := ∃ a b : ℤ, Odd b ∧ q * b = 16 * a
/-- q ∈ 2·ℤ₍₂₎. -/
def Ev2 (q : ℚ) : Prop := ∃ a b : ℤ, Odd b ∧ q * b = 2 * a

theorem odd_ne_zero {b : ℤ} (hb : Odd b) : (b : ℚ) ≠ 0 := by
  have : b ≠ 0 := by rintro rfl; simp at hb
  exact_mod_cast this

theorem Z2_int (z : ℤ) : Z2 z := ⟨z, 1, odd_one, by simp⟩
theorem Z2_nat (n : ℕ) : Z2 n := ⟨n, 1, odd_one, by simp⟩
theorem Z2_zero : Z2 0 := ⟨0, 1, odd_one, by simp⟩
theorem Z2_one : Z2 1 := ⟨1, 1, odd_one, by simp⟩

theorem Z2_add {q r : ℚ} (hq : Z2 q) (hr : Z2 r) : Z2 (q + r) := by
  obtain ⟨a, b, hb, h1⟩ := hq
  obtain ⟨c, d, hd, h2⟩ := hr
  exact ⟨a * d + c * b, b * d, hb.mul hd, by push_cast; rw [← h1, ← h2]; ring⟩

theorem Z2_mul {q r : ℚ} (hq : Z2 q) (hr : Z2 r) : Z2 (q * r) := by
  obtain ⟨a, b, hb, h1⟩ := hq
  obtain ⟨c, d, hd, h2⟩ := hr
  exact ⟨a * c, b * d, hb.mul hd, by push_cast; rw [← h1, ← h2]; ring⟩

theorem Z2_neg {q : ℚ} (hq : Z2 q) : Z2 (-q) := by
  obtain ⟨a, b, hb, h1⟩ := hq
  exact ⟨-a, b, hb, by push_cast; rw [← h1]; ring⟩

theorem Z2_sub {q r : ℚ} (hq : Z2 q) (hr : Z2 r) : Z2 (q - r) := by
  rw [sub_eq_add_neg]; exact Z2_add hq (Z2_neg hr)

theorem Z2_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Z2 (f i)) :
    Z2 (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using Z2_zero
  | cons a s ha ih =>
    rw [sum_cons]
    exact Z2_add (h a (mem_cons_self a s)) (ih fun i hi => h i (mem_cons_of_mem hi))

theorem Z2_div_odd {q : ℚ} (hq : Z2 q) {b : ℤ} (hb : Odd b) : Z2 (q / b) := by
  obtain ⟨a, d, hd, h1⟩ := hq
  have := odd_ne_zero hb
  exact ⟨a, d * b, hd.mul hb, by push_cast; rw [← h1]; field_simp⟩

theorem M16_Z2 {q : ℚ} (h : M16 q) : Z2 q := by
  obtain ⟨a, b, hb, h1⟩ := h
  exact ⟨16 * a, b, hb, by push_cast; exact h1⟩

theorem M16_zero : M16 0 := ⟨0, 1, odd_one, by simp⟩

theorem M16_add {q r : ℚ} (hq : M16 q) (hr : M16 r) : M16 (q + r) := by
  obtain ⟨a, b, hb, h1⟩ := hq
  obtain ⟨c, d, hd, h2⟩ := hr
  exact ⟨a * d + c * b, b * d, hb.mul hd, by
    push_cast; linear_combination (d : ℚ) * h1 + (b : ℚ) * h2⟩

theorem M16_neg {q : ℚ} (hq : M16 q) : M16 (-q) := by
  obtain ⟨a, b, hb, h1⟩ := hq
  exact ⟨-a, b, hb, by push_cast; linear_combination -h1⟩

theorem M16_sub {q r : ℚ} (hq : M16 q) (hr : M16 r) : M16 (q - r) := by
  rw [sub_eq_add_neg]; exact M16_add hq (M16_neg hr)

theorem M16_mul {q r : ℚ} (hq : M16 q) (hr : Z2 r) : M16 (q * r) := by
  obtain ⟨a, b, hb, h1⟩ := hq
  obtain ⟨c, d, hd, h2⟩ := hr
  exact ⟨a * c, b * d, hb.mul hd, by push_cast; linear_combination (r * d) * h1 + (16 * a) * h2⟩

theorem M16_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, M16 (f i)) :
    M16 (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using M16_zero
  | cons a s ha ih =>
    rw [sum_cons]
    exact M16_add (h a (mem_cons_self a s)) (ih fun i hi => h i (mem_cons_of_mem hi))

theorem M16_16 {q : ℚ} (h : Z2 q) : M16 (16 * q) := by
  obtain ⟨a, b, hb, h1⟩ := h
  exact ⟨a, b, hb, by rw [mul_assoc, h1]⟩

theorem Ev2_add {q r : ℚ} (hq : Ev2 q) (hr : Ev2 r) : Ev2 (q + r) := by
  obtain ⟨a, b, hb, h1⟩ := hq
  obtain ⟨c, d, hd, h2⟩ := hr
  exact ⟨a * d + c * b, b * d, hb.mul hd, by
    push_cast; linear_combination (d : ℚ) * h1 + (b : ℚ) * h2⟩

theorem Ev2_mul {q r : ℚ} (hq : Ev2 q) (hr : Z2 r) : Ev2 (q * r) := by
  obtain ⟨a, b, hb, h1⟩ := hq
  obtain ⟨c, d, hd, h2⟩ := hr
  exact ⟨a * c, b * d, hb.mul hd, by push_cast; linear_combination (r * d) * h1 + (2 * a) * h2⟩

theorem Ev2_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Ev2 (f i)) :
    Ev2 (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 1, odd_one, by simp⟩
  | cons a s ha ih =>
    rw [sum_cons]
    exact Ev2_add (h a (mem_cons_self a s)) (ih fun i hi => h i (mem_cons_of_mem hi))

theorem odd_coprime_two_pow {b : ℤ} (hb : Odd b) (k : ℕ) : IsCoprime ((2 : ℤ) ^ k) b := by
  apply IsCoprime.pow_left
  obtain ⟨m, rfl⟩ := hb
  exact ⟨-m, 1, by ring⟩

/-- A rational with odd denominator whose product with 2^k is an integer is an integer. -/
theorem int_of_Z2 {q : ℚ} (hq : Z2 q) (N : ℤ) (k : ℕ) (h : q * 2 ^ k = N) : ∃ z : ℤ, q = z := by
  obtain ⟨a, b, hb, h1⟩ := hq
  have key : ((N * b : ℤ) : ℚ) = ((2 ^ k * a : ℤ) : ℚ) := by push_cast; rw [← h, ← h1]; ring
  have key' : N * b = 2 ^ k * a := by exact_mod_cast key
  obtain ⟨z, hz⟩ := (odd_coprime_two_pow hb k).dvd_of_dvd_mul_right ⟨a, key'⟩
  refine ⟨z, ?_⟩
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  have : q * 2 ^ k = z * 2 ^ k := by rw [h, hz]; push_cast; ring
  exact mul_right_cancel₀ h2 this

theorem int_M16 {z : ℤ} (h : M16 z) : (z : ZMod 16) = 0 := by
  obtain ⟨a, b, hb, h1⟩ := h
  have key : z * b = 16 * a := by exact_mod_cast h1
  have hc : IsCoprime (16 : ℤ) b := by
    have := odd_coprime_two_pow hb 4; norm_num at this; exact this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z 16).mpr (hc.dvd_of_dvd_mul_right ⟨a, key⟩)

/-- From 4·D·q = P with D odd and P ≡ 4·D·c (mod 64): q ≡ c (mod 16ℤ₍₂₎). -/
theorem M16_of_mod64 {q : ℚ} {D P c : ℤ} (hD : Odd D) (hq : 4 * D * q = P)
    (hP : (P : ZMod 64) = ((4 * D * c : ℤ) : ZMod 64)) : M16 (q - c) := by
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hP.symm
  refine ⟨a, D, hD, ?_⟩
  have : ((P - 4 * D * c : ℤ) : ℚ) = ((64 * a : ℤ) : ℚ) := by rw [ha]; push_cast; ring
  push_cast at this
  rw [← hq] at this
  linear_combination (1 / 4 : ℚ) * this

/-! ## Factorial divisibility -/

theorem ratio_dvd (n k : ℕ) : ∃ E : ℕ, ((n + k).factorial : ℚ) / n.factorial = k.factorial * E := by
  obtain ⟨E, hE⟩ := Nat.factorial_mul_factorial_dvd_factorial_add n k
  refine ⟨E, ?_⟩
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [hE]; push_cast; field_simp

theorem fact_ratio (n k : ℕ) :
    ((n + k).factorial : ℚ) / n.factorial = ∏ i ∈ range k, ((n + 1 + i : ℕ) : ℚ) := by
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  induction k with
  | zero => simp [this]
  | succ k ih =>
    rw [prod_range_succ, ← ih, show n + (k + 1) = n + k + 1 by ring, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem two_pow_fact (r : ℕ) : 2 ^ r * r.factorial ∣ (2 * r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨k, hk⟩ := ih
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, Nat.factorial_succ (2 * r + 1),
      Nat.factorial_succ (2 * r), hk, Nat.factorial_succ r, pow_succ]
    exact ⟨(2 * r + 1) * k, by ring⟩

theorem two_pow_fact3 (r : ℕ) (hr : 4 ≤ r) : ∃ F, (2 * r).factorial = 2 ^ (r + 3) * F := by
  obtain ⟨k, hk⟩ := two_pow_fact r
  obtain ⟨j, hj⟩ := Nat.factorial_dvd_factorial hr
  refine ⟨3 * j * k, ?_⟩
  rw [hk, hj, show Nat.factorial 4 = 8 * 3 by rfl, pow_add]
  ring

/-! ## The coefficient table of Codex (copied from Opus B) and the polynomials P_r -/

def ctab (r i : ℕ) : ℤ :=
  match r with
  | 0 => [2, 4, 14, 8, 10, 12, 6, 0, 2, 4, 14, 8, 10, 12, 6, 0].getD i 0
  | 1 => [0, 0, 4, 12, 0, 0, 4, 12, 0, 0, 4, 12, 0, 0, 4, 12].getD i 0
  | 2 => [0, 0, 15, 7, 12, 12, 15, 7, 0, 0, 7, 15, 12, 12, 7, 15].getD i 0
  | 3 => [0, 0, 0, 3, 0, 12, 0, 11, 0, 0, 0, 11, 0, 12, 0, 3].getD i 0
  | _ => 0

theorem ctab_big (r i : ℕ) (hr : 4 ≤ r) : ctab r i = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 4 := ⟨r - 4, by omega⟩
  rfl

theorem ctab_low (r h : ℕ) (hrh : h < r) : ctab r (h % 16) = 0 := by
  by_cases hr : 4 ≤ r
  · exact ctab_big r _ hr
  · interval_cases r <;> interval_cases h <;> rfl

/-- 4·D_r·C_r(t + r) for r = 0, 1, 2, 3 (D = 1, 3, 15, 315). -/
def Q0 {R : Type*} [CommRing R] (t : R) : R :=
  (2 * t + 1) ^ 2 + 2 * (2 * t + 1) + 2 + (2 * (2 * t + 1) + 1) * (2 * t + 1) ^ 2
def Q1 {R : Type*} [CommRing R] (t : R) : R :=
  ((t + 1) * (2 * t + 3)) ^ 2 * ((4 * t + 3) * (2 * t + 1) ^ 2 - 3)
def Q2 {R : Type*} [CommRing R] (t : R) : R :=
  ((t + 1) * (2 * t + 3) * (t + 2) * (2 * t + 5)) ^ 2 * (2 * (4 * t + 3) * (2 * t + 1) ^ 2 - 5)
def Q3 {R : Type*} [CommRing R] (t : R) : R :=
  ((t + 1) * (2 * t + 3) * (t + 2) * (2 * t + 5) * (t + 3) * (2 * t + 7)) ^ 2 *
    (17 * (4 * t + 3) * (2 * t + 1) ^ 2 - 42)

theorem tab0 : ∀ i < 64, Q0 ((i : ℕ) : ZMod 64) = ((4 * 1 * ctab 0 ((i + 0) % 16) : ℤ) : ZMod 64) := by
  decide
theorem tab1 : ∀ i < 64, Q1 ((i : ℕ) : ZMod 64) = ((4 * 3 * ctab 1 ((i + 1) % 16) : ℤ) : ZMod 64) := by
  decide
theorem tab2 : ∀ i < 64, Q2 ((i : ℕ) : ZMod 64) = ((4 * 15 * ctab 2 ((i + 2) % 16) : ℤ) : ZMod 64) := by
  decide
theorem tab3 : ∀ i < 64, Q3 ((i : ℕ) : ZMod 64) =
    ((4 * 315 * ctab 3 ((i + 3) % 16) : ℤ) : ZMod 64) := by
  decide

/-- Transfer of a 64-row table to all t. -/
theorem tab_transfer (F : ∀ {R : Type} [CommRing R], R → R)
    (hF : ∀ t : ℕ, ((F (t : ℤ) : ℤ) : ZMod 64) = F ((t : ℕ) : ZMod 64))
    (g : ℕ → ℤ) (hg : ∀ t, g t = g (t % 64))
    (htab : ∀ i < 64, F ((i : ℕ) : ZMod 64) = ((g i : ℤ) : ZMod 64)) (t : ℕ) :
    ((F (t : ℤ) : ℤ) : ZMod 64) = ((g t : ℤ) : ZMod 64) := by
  rw [hF, hg t, ← htab (t % 64) (Nat.mod_lt _ (by norm_num)), ZMod.natCast_mod]

theorem res0 (t : ℕ) : ((Q0 (t : ℤ) : ℤ) : ZMod 64) = ((4 * 1 * ctab 0 ((t + 0) % 16) : ℤ) : ZMod 64) :=
  tab_transfer Q0 (fun t => by simp [Q0]) (fun t => 4 * 1 * ctab 0 ((t + 0) % 16))
    (fun t => by congr 2; omega) tab0 t
theorem res1 (t : ℕ) : ((Q1 (t : ℤ) : ℤ) : ZMod 64) = ((4 * 3 * ctab 1 ((t + 1) % 16) : ℤ) : ZMod 64) :=
  tab_transfer Q1 (fun t => by simp [Q1]) (fun t => 4 * 3 * ctab 1 ((t + 1) % 16))
    (fun t => by congr 2; omega) tab1 t
theorem res2 (t : ℕ) : ((Q2 (t : ℤ) : ℤ) : ZMod 64) = ((4 * 15 * ctab 2 ((t + 2) % 16) : ℤ) : ZMod 64) :=
  tab_transfer Q2 (fun t => by simp [Q2]) (fun t => 4 * 15 * ctab 2 ((t + 2) % 16))
    (fun t => by congr 2; omega) tab2 t
theorem res3 (t : ℕ) :
    ((Q3 (t : ℤ) : ℤ) : ZMod 64) = ((4 * 315 * ctab 3 ((t + 3) % 16) : ℤ) : ZMod 64) :=
  tab_transfer Q3 (fun t => by simp [Q3]) (fun t => 4 * 315 * ctab 3 ((t + 3) % 16))
    (fun t => by congr 2; omega) tab3 t

/-! ## Legendre -/

theorem val_fact_lt (j : ℕ) (hj : 0 < j) : multiplicity 2 j.factorial + 1 ≤ j :=
  multiplicity_factorial_lt_of_ne_zero 2 hj.ne'

/-- n = 2^v·o with o odd, v = v₂(n). -/
theorem two_pow_odd (n : ℕ) (hn : n ≠ 0) : ∃ o : ℕ, Odd o ∧ n = 2 ^ multiplicity 2 n * o := by
  obtain ⟨o, ho⟩ := pow_multiplicity_dvd 2 n
  refine ⟨o, ?_, ho⟩
  rw [Nat.odd_iff]
  by_contra hc
  obtain ⟨o', rfl⟩ : 2 ∣ o := by omega
  exact pow_succ_multiplicity_not_dvd (p := 2) hn ⟨o', ho.trans (by ring)⟩

/-- 2^j/j! ∈ 2ℤ₍₂₎ for j ≥ 1. -/
theorem Ev2_pow_div_fact (j : ℕ) (hj : 0 < j) : Ev2 ((2 : ℚ) ^ j / j.factorial) := by
  obtain ⟨o, ho, he⟩ := two_pow_odd j.factorial (Nat.factorial_ne_zero j)
  have hv := val_fact_lt j hj
  set v := multiplicity 2 j.factorial
  refine ⟨2 ^ (j - v - 1), o, by exact_mod_cast ho, ?_⟩
  have ho0 : (o : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by rintro rfl; simp at ho)).ne'
  have hfac : (j.factorial : ℚ) = 2 ^ v * o := by exact_mod_cast he
  rw [hfac]
  push_cast
  have : (2 : ℚ) ^ j = 2 ^ v * (2 * 2 ^ (j - v - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [this]
  field_simp

/-! ## Tangent coefficients lie in ℤ₍₂₎ -/

theorem τrec (k : ℕ) : coeff (k + 1) T * ((k : ℚ) + 1) =
    (if k = 0 then 1 else 0) + ∑ i ∈ range (k + 1), coeff i T * coeff (k - i) T := by
  have hd := congrArg (coeff k) dT
  rw [coeff_derivative, map_add, coeff_one, pow_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hd
  exact hd

theorem τZ2 (n : ℕ) : Z2 (coeff n T) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : Even n
    · rw [T_even n hn]; exact Z2_zero
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
        ⟨n - 1, by have : n ≠ 0 := by rintro rfl; exact hn ⟨0, rfl⟩
                   omega⟩
      have hk : Odd ((k : ℤ) + 1) := by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hn
        exact ⟨m, by exact_mod_cast hm⟩
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      have e : coeff (k + 1) T = ((if k = 0 then 1 else 0) +
          ∑ i ∈ range (k + 1), coeff i T * coeff (k - i) T) / (((k : ℤ) + 1 : ℤ) : ℚ) := by
        rw [← τrec k]; push_cast; field_simp
      rw [e]
      refine Z2_div_odd (Z2_add ?_ (Z2_sum _ _ fun i hi => Z2_mul (ih i ?_) (ih _ ?_))) hk
      · split_ifs
        exacts [Z2_one, Z2_zero]
      · simp only [mem_range] at hi; omega
      · omega

theorem T0v : coeff 0 T = 0 := T_even 0 ⟨0, rfl⟩
theorem T2v : coeff 2 T = 0 := T_even 2 ⟨1, rfl⟩
theorem T4v : coeff 4 T = 0 := T_even 4 ⟨2, rfl⟩
theorem T6v : coeff 6 T = 0 := T_even 6 ⟨3, rfl⟩

theorem T1v : coeff 1 T = 1 := by
  have h := τrec 0; simp [T0v] at h; linarith
theorem T3v : coeff 3 T = 1 / 3 := by
  have h := τrec 2; simp [sum_range_succ, T0v, T1v, T2v] at h; linarith
theorem T5v : coeff 5 T = 2 / 15 := by
  have h := τrec 4; simp [sum_range_succ, T0v, T1v, T2v, T3v, T4v] at h; linarith
theorem T7v : coeff 7 T = 17 / 315 := by
  have h := τrec 6; simp [sum_range_succ, T0v, T1v, T2v, T3v, T4v, T5v, T6v] at h; linarith

/-! ## The coefficients C_r(h) of recurrence (2) -/

/-- C(h,0) = (m²+2m+2)/4 + β(h,0); C(h,r) = β(h,r) − γ(h,r−1) for r ≥ 1. -/
noncomputable def Cf (h r : ℕ) : ℚ :=
  if r = 0 then (((2 * h + 1 : ℕ) : ℚ) ^ 2 + 2 * (2 * h + 1 : ℕ) + 2) / 4 + β h 0
  else β h r - γ h (r - 1)

/-- **Recurrence (2)**: W(h+1) = Σ_{r ≤ h} C(h,r)·W(h−r). -/
theorem W_rec2 (h : ℕ) : W (h + 1) = ∑ r ∈ range (h + 1), Cf h r * W (h - r) := by
  rw [W_rec, sum_range_succ' (fun r => Cf h r * W (h - r)),
    sum_range_succ' (fun r => β h r * W (h - r))]
  have e : ∀ r ∈ range h, Cf h (r + 1) * W (h - (r + 1)) =
      β h (r + 1) * W (h - (r + 1)) - γ h r * W (h - r - 1) := by
    intro r _
    rw [Cf, if_neg (Nat.succ_ne_zero r), Nat.add_sub_cancel, Nat.sub_add_eq]
    ring
  rw [sum_congr rfl e, sum_sub_distrib, Cf, if_pos rfl, Nat.sub_zero]
  ring

/-- v₂(β(h,r)) ≥ 4 for r ≥ 4. -/
theorem β_M16 (r t : ℕ) (hr : 4 ≤ r) : M16 (β (r + t) r) := by
  obtain ⟨E, hE⟩ := ratio_dvd (2 * t + 1) (2 * r)
  obtain ⟨F, hF⟩ := two_pow_fact3 r hr
  have hβ : β (r + t) r = 16 * ((((F * E) ^ 2 : ℕ) : ℚ) * coeff (2 * r + 1) T *
      (((4 * t + 3) * (2 * t + 1) ^ 2 : ℕ) : ℚ)) := by
    unfold β
    rw [show r + t - r = t by omega, show 2 * (r + t) + 1 = 2 * t + 1 + 2 * r by ring, hE, hF,
      show (4 : ℚ) ^ (r + 1) = (2 ^ (r + 1)) ^ 2 by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring]
    push_cast
    field_simp
    ring
  rw [hβ]
  exact M16_16 (Z2_mul (Z2_mul (Z2_nat _) (τZ2 _)) (Z2_nat _))

/-- v₂(γ(h,r)) ≥ 4 for r ≥ 3. -/
theorem γ_M16 (r t : ℕ) (hr : 3 ≤ r) : M16 (γ (r + 1 + t) r) := by
  obtain ⟨E, hE⟩ := ratio_dvd (2 * t + 1) (2 * (r + 1))
  obtain ⟨F, hF⟩ := two_pow_fact3 (r + 1) (by omega)
  have hγ : γ (r + 1 + t) r = 16 * ((((F * E) ^ 2 : ℕ) : ℚ) * coeff (2 * r + 1) T) := by
    unfold γ
    rw [show r + 1 + t - r - 1 = t by omega,
      show 2 * (r + 1 + t) + 1 = 2 * t + 1 + 2 * (r + 1) by ring, hE, hF,
      show (4 : ℚ) ^ (r + 2) = (2 ^ (r + 2)) ^ 2 by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring]
    push_cast
    field_simp
    ring
  rw [hγ]
  exact M16_16 (Z2_mul (Z2_nat _) (τZ2 _))

/-- Closed form of C(t + r, r), r ≥ 1. -/
theorem Cr_eq (r t : ℕ) (hr : r ≠ 0) :
    Cf (t + r) r = (∏ i ∈ range (2 * r), ((2 * t + 1 + 1 + i : ℕ) : ℚ)) ^ 2 *
      (coeff (2 * r + 1) T * (((4 * t + 3) * (2 * t + 1) ^ 2 : ℕ) : ℚ) - coeff (2 * r - 1) T) /
        4 ^ (r + 1) := by
  unfold Cf β γ
  rw [if_neg hr, show t + r - r = t by omega, show t + r - (r - 1) - 1 = t by omega,
    show 2 * (t + r) + 1 = 2 * t + 1 + 2 * r by ring, fact_ratio,
    show 2 * (r - 1) + 1 = 2 * r - 1 by omega, show r - 1 + 2 = r + 1 by omega]
  push_cast
  ring

theorem C0_eq (t : ℕ) : 4 * ((1 : ℤ) : ℚ) * Cf (t + 0) 0 = ((Q0 (t : ℤ) : ℤ) : ℚ) := by
  unfold Cf β
  have hf : ((2 * t + 1).factorial : ℚ) ≠ 0 := by positivity
  rw [if_pos rfl, add_zero, Nat.sub_zero, div_self hf, show 2 * 0 + 1 = 1 by rfl, T1v]
  push_cast [Q0]
  ring

theorem C1_eq (t : ℕ) : 4 * ((3 : ℤ) : ℚ) * Cf (t + 1) 1 = ((Q1 (t : ℤ) : ℤ) : ℚ) := by
  rw [Cr_eq 1 t one_ne_zero]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, T3v, T1v, prod_range_succ,
    prod_range_zero]
  push_cast [Q1]
  ring

theorem C2_eq (t : ℕ) : 4 * ((15 : ℤ) : ℚ) * Cf (t + 2) 2 = ((Q2 (t : ℤ) : ℤ) : ℚ) := by
  rw [Cr_eq 2 t two_ne_zero]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, T5v, T3v, prod_range_succ,
    prod_range_zero]
  push_cast [Q2]
  ring

theorem C3_eq (t : ℕ) : 4 * ((315 : ℤ) : ℚ) * Cf (t + 3) 3 = ((Q3 (t : ℤ) : ℤ) : ℚ) := by
  rw [Cr_eq 3 t (by norm_num)]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, T7v, T5v, prod_range_succ,
    prod_range_zero]
  push_cast [Q3]
  ring

/-- **The coefficients mod 16**: C(h,r) ≡ ctab r (h mod 16) in ℤ₍₂₎/16 (ctab r = 0 for r ≥ 4). -/
theorem C_M16 (h r : ℕ) (hrh : r ≤ h) : M16 (Cf h r - ctab r (h % 16)) := by
  by_cases hr : r ≤ 3
  · obtain ⟨t, rfl⟩ : ∃ t, h = t + r := ⟨h - r, by omega⟩
    interval_cases r
    · exact M16_of_mod64 odd_one (C0_eq t) (res0 t)
    · exact M16_of_mod64 ⟨1, by norm_num⟩ (C1_eq t) (res1 t)
    · exact M16_of_mod64 ⟨7, by norm_num⟩ (C2_eq t) (res2 t)
    · exact M16_of_mod64 ⟨157, by norm_num⟩ (C3_eq t) (res3 t)
  · rw [ctab_big r _ (by omega), Int.cast_zero, sub_zero]
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, h = s + 1 + t := ⟨h - (s + 1), by omega⟩
    unfold Cf
    rw [if_neg (by omega), Nat.add_sub_cancel]
    exact M16_sub (β_M16 (s + 1) t (by omega)) (γ_M16 s t (by omega))

theorem C_Z2 (h r : ℕ) (hrh : r ≤ h) : Z2 (Cf h r) := by
  have := Z2_add (M16_Z2 (C_M16 h r hrh)) (Z2_int (ctab r (h % 16)))
  rwa [sub_add_cancel] at this

/-! ## Integrality of W_h (hypothesis `hW`) and congruence (4) (hypothesis `hrec`) -/

theorem A_one : A 1 = 1 := by rw [A]

theorem A_two : A 2 = 1 := by
  have h := A_succ_succ 0
  rw [sum_range_one, E_eq, sn_zero, tn_zero, A_one] at h
  simp at h
  exact_mod_cast h

theorem W_int (h : ℕ) : ∃ z : ℤ, W h = z := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rcases h with _ | h
    · exact ⟨(A 2 : ℤ), by simp [W]⟩
    · have hZ : Z2 (W (h + 1)) := by
        rw [W_rec2]
        apply Z2_sum
        intro r hr
        simp only [mem_range] at hr
        obtain ⟨z, hz⟩ := ih (h - r) (by omega)
        rw [hz]
        exact Z2_mul (C_Z2 h r (by omega)) (Z2_int z)
      apply int_of_Z2 hZ (A (2 * (h + 1) + 2)) (2 * (h + 1))
      have h4 : (4 : ℚ) ^ (h + 1) ≠ 0 := by positivity
      unfold W
      rw [pow_mul, show ((2 : ℚ) ^ 2) = 4 by norm_num, div_mul_cancel₀ _ h4]
      simp

noncomputable def Wz (h : ℕ) : ℤ := Classical.choose (W_int h)

theorem Wz_spec (h : ℕ) : W h = Wz h := Classical.choose_spec (W_int h)

/-- **Hypothesis `hW` of Opus B, proved**: A(2h+2) = 4^h·W_h with W_h ∈ ℤ. -/
theorem hW (h : ℕ) : (A (2 * h + 2) : ℤ) = 4 ^ h * Wz h := by
  have e := Wz_spec h
  unfold W at e
  have h4 : (4 : ℚ) ^ h ≠ 0 := by positivity
  have : ((A (2 * h + 2) : ℤ) : ℚ) = ((4 ^ h * Wz h : ℤ) : ℚ) := by
    push_cast
    rw [← e]
    field_simp
  exact_mod_cast this

/-- **Hypothesis `hrec` of Opus B, proved**: congruence (4) with Codex's table. -/
theorem hrec (h : ℕ) : ((Wz (h + 1) : ℤ) : ZMod 16) =
    ((ctab 0 (h % 16) * Wz h + ctab 1 (h % 16) * Wz (h - 1) + ctab 2 (h % 16) * Wz (h - 2)
      + ctab 3 (h % 16) * Wz (h - 3) : ℤ) : ZMod 16) := by
  rw [← sub_eq_zero, ← Int.cast_sub]
  apply int_M16
  have e1 : ∑ r ∈ range (h + 1), (ctab r (h % 16) : ℚ) * W (h - r) =
      ∑ r ∈ range 4, (ctab r (h % 16) : ℚ) * W (h - r) := by
    rw [sum_subset (range_mono (by omega : h + 1 ≤ h + 4)) (fun x _ hx => by
          rw [ctab_low x h (by simp only [mem_range] at hx; omega)]; simp),
        sum_subset (range_mono (by omega : 4 ≤ h + 4)) (fun x _ hx => by
          rw [ctab_big x _ (by simp only [mem_range] at hx; omega)]; simp)]
  have e2 : ((Wz (h + 1) - (ctab 0 (h % 16) * Wz h + ctab 1 (h % 16) * Wz (h - 1) +
      ctab 2 (h % 16) * Wz (h - 2) + ctab 3 (h % 16) * Wz (h - 3)) : ℤ) : ℚ) =
      ∑ r ∈ range (h + 1), (Cf h r - ctab r (h % 16)) * W (h - r) := by
    rw [sum_congr rfl (fun r _ => sub_mul _ _ _), sum_sub_distrib, ← W_rec2, e1]
    simp only [sum_range_succ, sum_range_zero, Wz_spec, Nat.sub_zero]
    push_cast
    ring
  rw [e2]
  apply M16_sum
  intro r hr
  simp only [mem_range] at hr
  rw [Wz_spec]
  exact M16_mul (C_M16 h r (by omega)) (Z2_int _)

/-! ## Even n: the certificate and propagation of Opus B (copied), now unconditional -/

/-- A402435, transcribed from the entry's Maple program. -/
def a402435 (n : ℕ) : ℕ :=
  if n % 2 = 1 then 1 + (Nat.digits 2 n).sum
  else if n % 16 = 0 ∨ n % 16 = 2 ∨ n % 16 = 8 ∨ n % 16 = 10 then (if n = 0 then 1 else 3)
  else if n % 16 = 4 ∨ n % 16 = 12 then 2
  else if n % 16 = 6 then 0
  else 1

/-- Codex's periodic solution `w` (row `h mod 16`). -/
def wtab (i : ℕ) : ℤ := [1, 2, 8, 7, 9, 10, 12, 7, 9, 2, 8, 7, 9, 10, 12, 15].getD i 0

theorem certificate : ∀ i < 16,
    ((ctab 0 i * wtab i + ctab 1 i * wtab ((i + 15) % 16) + ctab 2 i * wtab ((i + 14) % 16)
      + ctab 3 i * wtab ((i + 13) % 16) : ℤ) : ZMod 16) = (wtab ((i + 1) % 16) : ZMod 16) := by
  decide

theorem propagate (W : ℕ → ℤ) (h0 : W 0 = 1)
    (hrec : ∀ h, ((W (h + 1) : ℤ) : ZMod 16) =
      ((ctab 0 (h % 16) * W h + ctab 1 (h % 16) * W (h - 1) + ctab 2 (h % 16) * W (h - 2)
        + ctab 3 (h % 16) * W (h - 3) : ℤ) : ZMod 16)) :
    ∀ h, ((W h : ℤ) : ZMod 16) = (wtab (h % 16) : ZMod 16) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rcases h with _ | h
    · rw [h0]; decide
    · rw [hrec h]
      push_cast
      by_cases hs : h < 3
      · interval_cases h
        · rw [ih 0 (by omega)]; decide
        · rw [ih 1 (by omega), ih 0 (by omega)]; decide
        · rw [ih 2 (by omega), ih 1 (by omega), ih 0 (by omega)]; decide
      · rw [ih h (by omega), ih (h - 1) (by omega), ih (h - 2) (by omega), ih (h - 3) (by omega)]
        have e1 : (h - 1) % 16 = (h % 16 + 15) % 16 := by omega
        have e2 : (h - 2) % 16 = (h % 16 + 14) % 16 := by omega
        have e3 : (h - 3) % 16 = (h % 16 + 13) % 16 := by omega
        have e4 : (h + 1) % 16 = (h % 16 + 1) % 16 := by omega
        rw [e1, e2, e3, e4]
        have := certificate (h % 16) (Nat.mod_lt _ (by norm_num))
        push_cast at this
        exact this

theorem val_of_row (x : ℤ) (i : ℕ) (hi : i < 16) (hx : (x : ZMod 16) = (wtab i : ZMod 16)) :
    (2 : ℤ) ^ (3 - a402435 (2 * i + 2)) ∣ x ∧ ¬ (2 : ℤ) ^ (3 - a402435 (2 * i + 2) + 1) ∣ x := by
  have h16 : (16 : ℤ) ∣ x - wtab i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hx.symm
  interval_cases i <;> simp [a402435, wtab] at h16 ⊢ <;> omega

theorem a402435_period (h : ℕ) : a402435 (2 * h + 2) = a402435 (2 * (h % 16) + 2) := by
  have e : (2 * h + 2) % 16 = (2 * (h % 16) + 2) % 16 := by omega
  unfold a402435
  rw [if_neg (show ¬ (2 * h + 2) % 2 = 1 by omega),
    if_neg (show ¬ (2 * (h % 16) + 2) % 2 = 1 by omega), e]
  have h1 : 2 * h + 2 ≠ 0 := by omega
  have h2 : 2 * (h % 16) + 2 ≠ 0 := by omega
  simp only [h1, h2, if_false]

theorem a402435_le (h : ℕ) : a402435 (2 * h + 2) ≤ 3 := by
  simp only [a402435]; split_ifs <;> omega

/-- **Even n = 2h + 2**: v₂(A386381(n)) = n + 1 − A402435(n). -/
theorem even_valuation (h : ℕ) :
    (2 : ℤ) ^ (2 * h + 2 + 1 - a402435 (2 * h + 2)) ∣ (A (2 * h + 2) : ℤ) ∧
      ¬ (2 : ℤ) ^ (2 * h + 2 + 2 - a402435 (2 * h + 2)) ∣ (A (2 * h + 2) : ℤ) := by
  have h0 : Wz 0 = 1 := by have := hW 0; simp [A_two] at this; linarith
  have hp := propagate Wz h0 hrec h
  have hv := val_of_row (Wz h) (h % 16) (Nat.mod_lt _ (by norm_num)) hp
  rw [← a402435_period] at hv
  have hle := a402435_le h
  set e := 3 - a402435 (2 * h + 2) with he
  have h1 : 2 * h + 2 + 1 - a402435 (2 * h + 2) = 2 * h + e := by omega
  have h2 : 2 * h + 2 + 2 - a402435 (2 * h + 2) = 2 * h + (e + 1) := by omega
  rw [h1, h2, hW h, pow_add, pow_add, show (2 : ℤ) ^ (2 * h) = 4 ^ h by rw [pow_mul]; norm_num]
  have h4 : (4 : ℤ) ^ h ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · exact mul_dvd_mul_left _ hv.1
  · intro hd
    exact hv.2 ((mul_dvd_mul_iff_left h4).mp hd)

/-! ## Odd n (Codex §4): formulas (5) and (6) -/

/-- U_h = ((2h)!)²·[x^{2h}]u / 2^{2h} with u = u2/2 the even-part factor, p_even = cos·u. -/
noncomputable def U (h : ℕ) : ℚ := ((2 * h).factorial : ℚ) ^ 2 * coeff (2 * h) u2 / 2 ^ (2 * h + 1)

noncomputable def G (r t : ℕ) : ℚ :=
  (((2 * (r + 1 + t)).factorial : ℚ) / ((2 * t + 1).factorial : ℚ)) ^ 2 / 4 ^ (r + 1)

/-- The factorial ratio in (5) contains r + 1 even factors. -/
theorem G_int (r t : ℕ) : ∃ z : ℕ, G r t = z := by
  obtain ⟨E, hE⟩ := ratio_dvd (2 * t + 1) (2 * r)
  obtain ⟨k, hk⟩ := two_pow_fact r
  refine ⟨((t + r + 1) * r.factorial * k * E) ^ 2, ?_⟩
  have h1 : ((2 * (r + 1 + t)).factorial : ℚ) =
      ((2 * t + 1 + 2 * r + 1 : ℕ) : ℚ) * ((2 * t + 1 + 2 * r).factorial : ℚ) := by
    rw [show 2 * (r + 1 + t) = 2 * t + 1 + 2 * r + 1 by ring, Nat.factorial_succ]; push_cast; ring
  unfold G
  rw [h1, mul_div_assoc, hE, hk, show (4 : ℚ) ^ (r + 1) = (2 ^ (r + 1)) ^ 2 by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring]
  push_cast
  field_simp
  ring

/-- **Formula (5)**. -/
theorem U_eq (h : ℕ) :
    U h = W h - ∑ r ∈ range h, coeff (2 * r + 1) T * G r (h - r - 1) * W (h - r - 1) := by
  have hE := congrArg (coeff (2 * h)) E1
  rw [map_add, coeff_L, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, sum_range_double] at hE
  have hTe : ∀ r, coeff (2 * r) T = 0 := fun r => T_even _ ⟨r, by ring⟩
  simp only [hTe, zero_mul, zero_add, add_zero] at hE
  have hc : ∀ r ∈ range h, coeff (2 * r + 1) T * coeff (2 * h - (2 * r + 1)) V2 =
      coeff (2 * r + 1) T * (2 * 4 ^ (h - r - 1) * W (h - r - 1) /
        ((2 * (h - r - 1) + 1).factorial : ℚ) ^ 2) := by
    intro r hr
    simp only [mem_range] at hr
    rw [show 2 * h - (2 * r + 1) = 2 * (h - r - 1) + 1 by omega]
    exact congrArg _ (c_W _)
  rw [sum_congr rfl hc] at hE
  have hu : coeff (2 * h) u2 = (2 * (h : ℚ) + 1) ^ 2 * c (2 * h + 1) -
      ∑ r ∈ range h, coeff (2 * r + 1) T * (2 * 4 ^ (h - r - 1) * W (h - r - 1) /
        ((2 * (h - r - 1) + 1).factorial : ℚ) ^ 2) := by
    unfold c; push_cast at hE ⊢; linear_combination -hE
  have h2 : (2 : ℚ) ^ (2 * h + 1) = 2 * 4 ^ h := by
    rw [pow_succ, pow_mul]; norm_num; ring
  unfold U
  rw [hu, c_W, mul_sub, sub_div, mul_sum, sum_div]
  congr 1
  · rw [h2, Nat.factorial_succ]
    have : ((2 * h).factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  · apply sum_congr rfl
    intro r hr
    simp only [mem_range] at hr
    obtain ⟨t, rfl⟩ : ∃ t, h = r + 1 + t := ⟨h - r - 1, by omega⟩
    rw [show r + 1 + t - r - 1 = t by omega, h2]
    unfold G
    have : ((2 * t + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring

theorem U_Z2 (h : ℕ) : Z2 (U h) := by
  rw [U_eq]
  refine Z2_sub (by rw [Wz_spec]; exact Z2_int _) (Z2_sum _ _ fun r _ => ?_)
  obtain ⟨z, hz⟩ := G_int r (h - r - 1)
  rw [Wz_spec, hz]
  exact Z2_mul (Z2_mul (τZ2 _) (Z2_nat _)) (Z2_int _)

theorem U0 : U 0 = 1 := by
  rw [U_eq]; simp [W, A_two]

theorem cos_even (j : ℕ) : coeff (2 * j) (cos ℚ) = (-1) ^ j / ((2 * j).factorial : ℚ) := by
  rw [coeff_cos, if_pos ⟨j, by ring⟩, show 2 * j / 2 = j by omega]

theorem cos_odd (j : ℕ) : coeff (2 * j + 1) (cos ℚ) = 0 := by
  rw [coeff_cos, if_neg (by rintro ⟨x, hx⟩; omega)]

theorem P2_coeff (m : ℕ) (hm : Even m) :
    coeff m P2 = 2 * (A (m + 1) : ℚ) / (m.factorial : ℚ) ^ 2 := by
  unfold P2
  rw [map_add, coeff_rescale, hm.neg_one_pow, one_mul]
  simp only [p, coeff_mk]
  ring

/-- p_even = cos·u, coefficient of x^{2k}. -/
theorem P2_expand (k : ℕ) : coeff (2 * k) P2 =
    ∑ i ∈ range (k + 1), coeff (2 * i) u2 * ((-1) ^ (k - i) / ((2 * (k - i)).factorial : ℚ)) := by
  rw [P2_eq, mul_comm (cos ℚ) u2, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, sum_range_double,
    sum_range_succ (fun i => coeff (2 * i) u2 * ((-1) ^ (k - i) / ((2 * (k - i)).factorial : ℚ))) k]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp only [mem_range] at hi
    dsimp only
    rw [show 2 * k - 2 * i = 2 * (k - i) by omega,
      show 2 * k - (2 * i + 1) = 2 * (k - i - 1) + 1 by omega, cos_even, cos_odd, mul_zero, add_zero]
  · simp [coeff_cos]

/-- **Formula (6)**: A(2k+1)/(2k)! = Σ_{i ≤ k} (−1)^{k−i} C(2k,2i)·2^{2i}/(2i)!·U_i. -/
theorem odd_expand (k : ℕ) : (A (2 * k + 1) : ℚ) / ((2 * k).factorial : ℚ) =
    ∑ i ∈ range (k + 1), (-1) ^ (k - i) * ((2 * k).choose (2 * i) : ℚ) *
      (2 ^ (2 * i) / ((2 * i).factorial : ℚ)) * U i := by
  have h := P2_expand k
  rw [P2_coeff _ ⟨k, by ring⟩] at h
  have hg : ∀ i ∈ range (k + 1), (-1) ^ (k - i) * ((2 * k).choose (2 * i) : ℚ) *
      (2 ^ (2 * i) / ((2 * i).factorial : ℚ)) * U i = ((2 * k).factorial : ℚ) / 2 *
        (coeff (2 * i) u2 * ((-1) ^ (k - i) / ((2 * (k - i)).factorial : ℚ))) := by
    intro i hi
    simp only [mem_range] at hi
    rw [Nat.cast_choose ℚ (by omega : 2 * i ≤ 2 * k), show 2 * k - 2 * i = 2 * (k - i) by omega]
    unfold U
    have : ((2 * i).factorial : ℚ) ≠ 0 := by positivity
    have : ((2 * (k - i)).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  rw [sum_congr rfl hg, ← mul_sum, ← h]
  have : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- A(2k+1)/(2k)! is a 2-adic unit. -/
theorem odd_unit (k : ℕ) : ∃ a b : ℤ, Odd a ∧ Odd b ∧
    (A (2 * k + 1) : ℚ) / ((2 * k).factorial : ℚ) * b = a := by
  rw [odd_expand, sum_range_succ']
  have hE : Ev2 (∑ i ∈ range k, (-1) ^ (k - (i + 1)) * ((2 * k).choose (2 * (i + 1)) : ℚ) *
      (2 ^ (2 * (i + 1)) / ((2 * (i + 1)).factorial : ℚ)) * U (i + 1)) := by
    apply Ev2_sum
    intro i _
    have hz : Z2 ((-1) ^ (k - (i + 1)) * ((2 * k).choose (2 * (i + 1)) : ℚ) * U (i + 1)) := by
      refine Z2_mul (Z2_mul ?_ (Z2_nat _)) (U_Z2 _)
      have := Z2_int ((-1) ^ (k - (i + 1)))
      push_cast at this
      exact this
    have := Ev2_mul (Ev2_pow_div_fact (2 * (i + 1)) (by omega)) hz
    convert this using 1
    ring
  obtain ⟨a, b, hb, h1⟩ := hE
  refine ⟨2 * a + (-1) ^ k * b, b, ?_, hb, ?_⟩
  · exact (even_two_mul a).add_odd (odd_neg_one.pow.mul hb)
  · simp only [Nat.sub_zero, mul_zero, Nat.choose_zero_right, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one, U0]
    push_cast
    linear_combination h1

theorem dsum_odd (k : ℕ) : (Nat.digits 2 (2 * k + 1)).sum = 1 + (Nat.digits 2 k).sum := by
  rw [Nat.digits_def' (by norm_num) (by omega), List.sum_cons,
    show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]

theorem dsum_even (k : ℕ) : (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.digits_def' (by norm_num) (by omega), List.sum_cons,
      show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, zero_add]

/-- **Odd n = 2k + 1**: v₂(A386381(n)) = n − s(n) = n + 1 − A402435(n). -/
theorem odd_valuation (k : ℕ) :
    (2 : ℤ) ^ (2 * k + 1 + 1 - a402435 (2 * k + 1)) ∣ (A (2 * k + 1) : ℤ) ∧
      ¬ (2 : ℤ) ^ (2 * k + 1 + 2 - a402435 (2 * k + 1)) ∣ (A (2 * k + 1) : ℤ) := by
  obtain ⟨a, b, ha, hb, h1⟩ := odd_unit k
  obtain ⟨o, ho, hfo⟩ := two_pow_odd (2 * k).factorial (Nat.factorial_ne_zero _)
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (n := 2 * k) Nat.prime_two
  have ha4 : a402435 (2 * k + 1) = 1 + (1 + (Nat.digits 2 k).sum) := by
    unfold a402435
    rw [if_pos (by omega), dsum_odd]
  have hsle := Nat.digit_sum_le 2 k
  rw [dsum_even] at hleg
  set e := multiplicity 2 (2 * k).factorial with he
  have e1 : 2 * k + 1 + 1 - a402435 (2 * k + 1) = e := by omega
  have e2 : 2 * k + 1 + 2 - a402435 (2 * k + 1) = e + 1 := by omega
  rw [e1, e2]
  have hF : ((2 * k).factorial : ℚ) = 2 ^ e * o := by exact_mod_cast hfo
  have ho0 : (o : ℚ) ≠ 0 := by exact_mod_cast (show o ≠ 0 by rintro rfl; simp at ho)
  have key : (A (2 * k + 1) : ℤ) * b = 2 ^ e * (o * a) := by
    have : (((A (2 * k + 1) : ℤ) * b : ℤ) : ℚ) = ((2 ^ e * (o * a) : ℤ) : ℚ) := by
      push_cast
      rw [← h1, hF]
      field_simp
    exact_mod_cast this
  have h2e : (2 : ℤ) ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
  have hoa : Odd ((o : ℤ) * a) := ((Int.odd_coe_nat o).mpr ho).mul ha
  constructor
  · exact (odd_coprime_two_pow hb e).dvd_of_dvd_mul_right ⟨o * a, key⟩
  · rintro ⟨c, hc⟩
    have h3 : (2 : ℤ) ^ e * (o * a) = 2 ^ e * (2 * (c * b)) := by rw [← key, hc]; ring
    rw [mul_left_cancel₀ h2e h3] at hoa
    exact Int.not_even_iff_odd.mpr hoa ⟨c * b, by ring⟩

/-- **Luschny's conjecture in A402435**: for every n ≥ 1, v₂(A386381(n)) = n + 1 − A402435(n),
i.e. 2^(n+1−a(n)) divides A386381(n) and 2^(n+2−a(n)) does not. -/
theorem oeis_A402435 (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℤ) ^ (n + 1 - a402435 n) ∣ (A n : ℤ) ∧ ¬ (2 : ℤ) ^ (n + 2 - a402435 n) ∣ (A n : ℤ) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨k, hk⟩
  · obtain ⟨h, rfl⟩ : ∃ h, n = 2 * h + 2 := ⟨m - 1, by omega⟩
    exact even_valuation h
  · subst hk
    exact odd_valuation k

/-! ## Corollary: Luschny's conjecture in A386381 -/

theorem dsum_pos (n : ℕ) (hn : 0 < n) : 1 ≤ (Nat.digits 2 n).sum := by
  have h1 := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) Nat.prime_two
  have h2 := val_fact_lt n hn
  omega

theorem a402435_bound (n : ℕ) (hn : 1 ≤ n) :
    a402435 n ≤ (Nat.digits 2 n).sum + 2 ∧ a402435 n ≤ n + 1 := by
  have hs := dsum_pos n (by omega)
  have hsn := Nat.digit_sum_le 2 n
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨k, hk⟩
  · obtain ⟨h, rfl⟩ : ∃ h, n = 2 * h + 2 := ⟨m - 1, by omega⟩
    have := a402435_le h
    omega
  · have : a402435 n = 1 + (Nat.digits 2 n).sum := by
      unfold a402435; rw [if_pos (by omega)]
    omega

/-- **Conjecture in A386381** (Luschny): 2·A386381(n) is divisible by A060818(n) = 2^(n − s(n)),
for every n ≥ 0. -/
theorem oeis_A386381_dvd (n : ℕ) : (2 : ℤ) ^ (n - (Nat.digits 2 n).sum) ∣ 2 * (A n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨h1, h2⟩ := a402435_bound n hn
    have hd := (oeis_A402435 n hn).1
    have : (2 : ℤ) ^ (n - (Nat.digits 2 n).sum) ∣ 2 ^ (n + 1 - a402435 n + 1) :=
      pow_dvd_pow 2 (by omega)
    exact this.trans (by rw [pow_succ, mul_comm]; exact mul_dvd_mul_left 2 hd)


/-! ## Bridge to the primary definition (Opus C, from A386381Def.lean) -/

/-! ## The triangle A386363 and its diagonal -/

/-- Row n+1 from row n: R(n+1,0) = 0, R(n+1,1) = R(n,n),
R(n+1,k) = R(n+1,k-1) + (n-1)·R(n,n+1-k) for 2 ≤ k ≤ n+1 (and 0 outside the triangle). -/
def rowStep (n : ℕ) (prev : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => prev n
  | k + 2 => if k + 2 ≤ n + 1 then rowStep n prev (k + 1) + (n - 1) * prev (n + 1 - (k + 2)) else 0

/-- A386363: R n k = T(n,k) for 0 ≤ k ≤ n (and 0 for k > n). -/
def R : ℕ → ℕ → ℕ
  | 0 => fun k => if k = 0 then 1 else 0
  | n + 1 => rowStep n (R n)

/-- A386381: the main diagonal of A386363. -/
def A386381 (n : ℕ) : ℕ := R n n

theorem R_zero_zero : R 0 0 = 1 := rfl

theorem R_col0 (n : ℕ) (hn : 0 < n) : R n 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rfl

theorem R_col1 (n : ℕ) (hn : 0 < n) : R n 1 = R (n - 1) (n - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rfl

theorem R_step (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    R n k = R n (k - 1) + (n - 2) * R (n - 1) (n - k) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  show rowStep n (R n) (k + 2) = rowStep n (R n) (k + 2 - 1) + (n + 1 - 2) * R (n + 1 - 1) (n + 1 - (k + 2))
  rw [rowStep, if_pos hkn, show k + 2 - 1 = k + 1 from rfl, show n + 1 - 2 = n - 1 by omega,
    show n + 1 - 1 = n from rfl]

theorem A386363_data : (List.range 7).map (fun n => (List.range (n + 1)).map (R n)) =
    [[1], [0, 1], [0, 1, 1], [0, 1, 2, 2], [0, 2, 6, 8, 8], [0, 8, 32, 50, 56, 56],
      [0, 56, 280, 480, 608, 640, 640]] := by decide

theorem A386381_data : (List.range 9).map A386381 = [1, 1, 1, 2, 8, 56, 640, 10960, 264640] := by
  decide

/-! ## 1. Unrolling the rows -/

/-- The iterated operators of the appendix. -/
def P : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 1
  | m, k + 1, i => ∑ j ∈ Ico 1 (i + 1), P (m - 1) k (m - j)

theorem P_zero (m i : ℕ) : P m 0 i = 1 := rfl

theorem P_succ (m k i : ℕ) : P m (k + 1) i = ∑ j ∈ Ico 1 (i + 1), P (m - 1) k (m - j) := rfl

theorem R_row_sum (m i : ℕ) (hi : i ≤ m) :
    R (m + 2) (i + 1) = A386381 (m + 1) + m * ∑ j ∈ Ico 1 (i + 1), R (m + 1) (m + 1 - j) := by
  induction i with
  | zero => simp only [zero_add, Ico_self, sum_empty, mul_zero, add_zero]; rfl
  | succ i ih =>
    rw [R_step (m + 2) (i + 1 + 1) (by omega) (by omega)]
    rw [show i + 1 + 1 - 1 = i + 1 from rfl, show m + 2 - 2 = m from rfl,
      show m + 2 - 1 = m + 1 from rfl, show m + 2 - (i + 1 + 1) = m + 1 - (i + 1) by omega]
    rw [ih (by omega), sum_Ico_succ_top (show 1 ≤ i + 1 by omega)]
    ring

theorem unroll (m : ℕ) : ∀ i ≤ m,
    R (m + 2) (i + 1) = ∑ k ∈ range (m + 1), m.descFactorial k * A386381 (m + 1 - k) * P m k i := by
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp only [zero_add, range_one, sum_singleton, Nat.descFactorial_zero, P_zero, one_mul, mul_one]
    rfl
  | succ m ih =>
    intro i hi
    rw [R_row_sum (m + 1) i hi]
    have h1 : ∀ j ∈ Ico 1 (i + 1), R (m + 1 + 1) (m + 1 + 1 - j) =
        ∑ k ∈ range (m + 1), m.descFactorial k * A386381 (m + 1 - k) * P m k (m + 1 - j) := by
      intro j hj
      rw [mem_Ico] at hj
      rw [show m + 1 + 1 - j = (m + 1 - j) + 1 by omega]
      exact ih (m + 1 - j) (by omega)
    rw [sum_congr rfl h1, sum_comm, mul_sum, sum_range_succ' _ (m + 1)]
    rw [Nat.descFactorial_zero, P_zero, one_mul, mul_one, Nat.sub_zero, add_comm]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    rw [Nat.succ_descFactorial_succ, P_succ, show m + 1 - 1 = m from rfl,
      show m + 1 + 1 - (k + 1) = m + 1 - k by omega, ← mul_sum]
    ring

/-! ## 2. The closed form of P -/

theorem B3 (M s t : ℕ) : ∀ i ≤ M, ∑ u ∈ range i, (M - 1 - u).choose s * u.choose t =
    ∑ u ∈ range (s + 1), i.choose (t + 1 + u) * (M - i).choose (s - u) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [range_zero, sum_empty]
    symm
    apply sum_eq_zero
    intro u _
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  | succ i ih =>
    intro hi
    obtain ⟨N, hN⟩ : ∃ N, M - i = N + 1 := ⟨M - i - 1, by omega⟩
    rw [sum_range_succ, ih (by omega), show M - (i + 1) = N by omega,
      show M - 1 - i = N by omega, hN]
    -- RHS(i+1) = Y + X, RHS(i) = X + Z, Y = C(i,t)C(N,s) + Z
    have hX : ∑ u ∈ range (s + 1), i.choose (t + 1 + u) * (N + 1).choose (s - u) =
        ∑ u ∈ range (s + 1), i.choose (t + 1 + u) * N.choose (s - u) +
          ∑ u ∈ range s, i.choose (t + 1 + u) * N.choose (s - u - 1) := by
      rw [sum_range_succ, sum_range_succ, Nat.sub_self, Nat.choose_zero_right, Nat.choose_zero_right]
      have : ∀ u ∈ range s, i.choose (t + 1 + u) * (N + 1).choose (s - u) =
          i.choose (t + 1 + u) * N.choose (s - u) + i.choose (t + 1 + u) * N.choose (s - u - 1) := by
        intro u hu
        rw [mem_range] at hu
        rw [show s - u = (s - u - 1) + 1 by omega, Nat.choose_succ_succ, show s - u - 1 + 1 - 1 = s - u - 1 by omega]
        ring
      rw [sum_congr rfl this, sum_add_distrib]
      ring
    have hY : ∑ u ∈ range (s + 1), i.choose (t + u) * N.choose (s - u) =
        i.choose t * N.choose s + ∑ u ∈ range s, i.choose (t + 1 + u) * N.choose (s - u - 1) := by
      rw [sum_range_succ', add_zero, Nat.sub_zero, add_comm]
      congr 1
      apply sum_congr rfl
      intro u _
      rw [show t + (u + 1) = t + 1 + u by ring, show s - (u + 1) = s - u - 1 by omega]
    have hS : ∑ u ∈ range (s + 1), (i + 1).choose (t + 1 + u) * N.choose (s - u) =
        ∑ u ∈ range (s + 1), i.choose (t + u) * N.choose (s - u) +
          ∑ u ∈ range (s + 1), i.choose (t + 1 + u) * N.choose (s - u) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro u _
      rw [show t + 1 + u = (t + u) + 1 by ring, Nat.choose_succ_succ']
      ring
    rw [hX, hS, hY]
    ring

theorem reidx (k r : ℕ) (hr : r ≤ k + 1) (g : ℕ → ℕ) :
    ∑ j ∈ Ico 1 (r + 1), g (k + 1 - j) = ∑ s ∈ Ico (k + 1 - r) (k + 1), g s := by
  apply sum_nbij' (fun j => k + 1 - j) (fun s => k + 1 - s)
  · intro j hj; simp only [mem_Ico] at hj ⊢; omega
  · intro s hs; simp only [mem_Ico] at hs ⊢; omega
  · intro j hj; simp only [mem_Ico] at hj; omega
  · intro s hs; simp only [mem_Ico] at hs; omega
  · intro j _; rfl

theorem P_closed (k : ℕ) : ∀ m i, k ≤ m → i ≤ m →
    P m k i = ∑ r ∈ range (k + 1), i.choose r * (m - i).choose (k - r) * P k k r := by
  induction k with
  | zero =>
    intro m i _ _
    simp [P_zero]
  | succ k ih =>
    intro m i hkm him
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [P_succ, show m + 1 - 1 = m from rfl]
    have h1 : ∀ j ∈ Ico 1 (i + 1), P m k (m + 1 - j) =
        ∑ r ∈ range (k + 1), (m + 1 - j).choose r * (j - 1).choose (k - r) * P k k r := by
      intro j hj
      rw [mem_Ico] at hj
      rw [ih m (m + 1 - j) (by omega) (by omega), show m - (m + 1 - j) = j - 1 by omega]
    rw [sum_congr rfl h1, sum_comm]
    -- right-hand side
    have h2 : ∀ r' ∈ range (k + 2), i.choose r' * (m + 1 - i).choose (k + 1 - r') * P (k + 1) (k + 1) r' =
        ∑ s ∈ Ico (k + 1 - r') (k + 1), i.choose r' * (m + 1 - i).choose (k + 1 - r') * P k k s := by
      intro r' hr'
      rw [mem_range] at hr'
      rw [P_succ, show k + 1 - 1 = k from rfl, reidx k r' (by omega) (fun s => P k k s), mul_sum]
    rw [sum_congr rfl h2]
    conv_rhs => rw [sum_comm' (t' := range (k + 1)) (s' := fun s => Ico (k + 1 - s) (k + 2)) (by
      intro r' s
      simp only [mem_range, mem_Ico]
      omega)]
    apply sum_congr rfl
    intro s hs
    rw [mem_range] at hs
    rw [← sum_mul, ← sum_mul]
    congr 1
    have hL : ∑ j ∈ Ico 1 (i + 1), (m + 1 - j).choose s * (j - 1).choose (k - s) =
        ∑ u ∈ range i, (m + 1 - 1 - u).choose s * u.choose (k - s) := by
      rw [sum_Ico_eq_sum_range, show i + 1 - 1 = i from rfl]
      apply sum_congr rfl
      intro u _
      rw [show m + 1 - (1 + u) = m + 1 - 1 - u by omega, show 1 + u - 1 = u by omega]
    have hR : ∑ r' ∈ Ico (k + 1 - s) (k + 2), i.choose r' * (m + 1 - i).choose (k + 1 - r') =
        ∑ u ∈ range (s + 1), i.choose (k - s + 1 + u) * (m + 1 - i).choose (s - u) := by
      rw [sum_Ico_eq_sum_range, show k + 2 - (k + 1 - s) = s + 1 by omega]
      apply sum_congr rfl
      intro u hu
      rw [mem_range] at hu
      rw [show k + 1 - s + u = k - s + 1 + u by omega, show k + 1 - (k - s + 1 + u) = s - u by omega]
    rw [hL, hR, B3 (m + 1) s (k - s) i him]

/-! ## 3. The Entringer triangle and the zigzag numbers -/

noncomputable def cc (j : ℕ) : ℚ := j.factorial * coeff j (cos ℚ)
noncomputable def ss (j : ℕ) : ℚ := j.factorial * coeff j (sin ℚ)

theorem cc_succ (j : ℕ) : cc (j + 1) = -ss j := by
  unfold cc ss; rw [coeff_succ_eq, dcos, map_neg]; ring

theorem ss_succ (j : ℕ) : ss (j + 1) = cc j := by
  unfold cc ss; rw [coeff_succ_eq, dsin]

theorem cc_zero : cc 0 = 1 := by
  unfold cc; rw [coeff_zero_eq_constantCoeff_apply, cos_const]; simp

theorem ss_zero : ss 0 = 0 := by
  unfold ss; rw [coeff_zero_eq_constantCoeff_apply, sin_const]; simp

theorem pascal_sum (a : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ range (a + 2), ((a + 1).choose j : ℚ) * f j =
      ∑ j ∈ range (a + 1), (a.choose j : ℚ) * (f j + f (j + 1)) := by
  rw [sum_range_succ', Nat.choose_zero_right]
  have : ∀ j ∈ range (a + 1), (((a + 1).choose (j + 1) : ℕ) : ℚ) * f (j + 1) =
      (a.choose j : ℚ) * f (j + 1) + (a.choose (j + 1) : ℚ) * f (j + 1) := by
    intro j _
    rw [Nat.choose_succ_succ]; push_cast; ring
  rw [sum_congr rfl this, sum_add_distrib]
  have h2 : ∑ j ∈ range (a + 1), (a.choose (j + 1) : ℚ) * f (j + 1) + ((1 : ℕ) : ℚ) * f 0 =
      ∑ j ∈ range (a + 1), (a.choose j : ℚ) * f j := by
    have := sum_range_succ' (fun j => (a.choose j : ℚ) * f j) (a + 1)
    rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero] at this
    rw [this, Nat.choose_zero_right]
  simp only [mul_add, sum_add_distrib]
  linarith

noncomputable def Psi (a b : ℕ) : ℚ :=
  ∑ j ∈ range (a + 1), (a.choose j : ℚ) * cc j * E (a + b - j) -
    ∑ j ∈ range (b + 1), (b.choose j : ℚ) * ss j * E (a + b - j)

theorem Psi_rec (a b : ℕ) : Psi (a + 1) b = Psi a (b + 1) + Psi b a := by
  have p1 := pascal_sum a (fun j => cc j * E (a + 1 + b - j))
  have p2 := pascal_sum b (fun j => ss j * E (a + (b + 1) - j))
  simp only [mul_add, sum_add_distrib] at p1 p2
  unfold Psi
  simp only [mul_assoc]
  rw [p1, p2]
  have e1 : ∑ j ∈ range (a + 1), (a.choose j : ℚ) * (cc (j + 1) * E (a + 1 + b - (j + 1))) =
      -∑ j ∈ range (a + 1), (a.choose j : ℚ) * (ss j * E (b + a - j)) := by
    rw [← sum_neg_distrib]; apply sum_congr rfl; intro j _
    rw [cc_succ, show a + 1 + b - (j + 1) = b + a - j by omega]; ring
  have e2 : ∑ j ∈ range (b + 1), (b.choose j : ℚ) * (ss (j + 1) * E (a + (b + 1) - (j + 1))) =
      ∑ j ∈ range (b + 1), (b.choose j : ℚ) * (cc j * E (b + a - j)) := by
    apply sum_congr rfl; intro j _
    rw [ss_succ, show a + (b + 1) - (j + 1) = b + a - j by omega]
  have e3 : ∑ j ∈ range (a + 1), (a.choose j : ℚ) * (cc j * E (a + 1 + b - j)) =
      ∑ j ∈ range (a + 1), (a.choose j : ℚ) * (cc j * E (a + (b + 1) - j)) := by
    apply sum_congr rfl; intro j _; rw [show a + 1 + b - j = a + (b + 1) - j by omega]
  have e4 : ∑ j ∈ range (b + 1), (b.choose j : ℚ) * (ss j * E (a + 1 + b - j)) =
      ∑ j ∈ range (b + 1), (b.choose j : ℚ) * (ss j * E (a + (b + 1) - j)) := by
    apply sum_congr rfl; intro j _; rw [show a + 1 + b - j = a + (b + 1) - j by omega]
  rw [e1, e2, e3, e4]
  ring

theorem one_sub_sin_mul : (1 - sin ℚ) * (S + T) = cos ℚ := by
  have h := cos_sq_add_sin_sq
  have h2 := S_mul_cos
  calc (1 - sin ℚ) * (S + T) = (1 - sin ℚ ^ 2) * S := by unfold T; ring
    _ = cos ℚ ^ 2 * S := by rw [← h]; ring
    _ = cos ℚ * (S * cos ℚ) := by ring
    _ = cos ℚ := by rw [h2, mul_one]

theorem Psi_zero (b : ℕ) : Psi 0 b = cc b := by
  have h := congrArg (fun f => (b.factorial : ℚ) * coeff b f) one_sub_sin_mul
  simp only [sub_mul, one_mul, map_sub, mul_sub] at h
  rw [egf_mul] at h
  unfold Psi
  rw [zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one, one_mul, cc_zero,
    one_mul, Nat.sub_zero, zero_add]
  have hE : E b = (b.factorial : ℚ) * coeff b (S + T) := rfl
  rw [hE]
  unfold cc
  rw [← h]
  congr 1

/-- Boundary values of Ψ: the coefficients of sin x + cos y. -/
noncomputable def Z (a b : ℕ) : ℚ := if a = 0 then cc b else if b = 0 then ss a else 0

theorem Psi_eq (a b : ℕ) : Psi a b = Z a b := by
  suffices h : ∀ N a b, a + b = N → Psi a b = Z a b from h _ a b rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a
  induction a with
  | zero => intro b _; rw [Psi_zero]; simp [Z]
  | succ a iha =>
    intro b hab
    rw [Psi_rec, iha (b + 1) (by omega), ih (a + b) (by omega) b a (by omega)]
    rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [Z, ss_succ, cc_succ, ss_zero, cc_zero]
    · simp [Z, cc_succ, show b ≠ 0 by omega]
    · simp [Z, ss_succ, show a ≠ 0 by omega]
    · simp [Z, show a ≠ 0 by omega, show b ≠ 0 by omega]

theorem Psi_vanish (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Psi a b = 0 := by
  rw [Psi_eq]; simp [Z, show a ≠ 0 by omega, show b ≠ 0 by omega]

theorem E_zero : E 0 = 1 := by rw [E_eq, sn_zero, tn_zero]; ring

theorem E_one : E 1 = 1 := by
  rw [E_eq, sn_succ, tn_succ]; simp [sn_zero, tn_zero]

theorem P_peel (k r : ℕ) : P (k + 1) (k + 1) (r + 1) = P (k + 1) (k + 1) r + P k k (k - r) := by
  rw [P_succ, P_succ, sum_Ico_succ_top (show 1 ≤ r + 1 by omega), show k + 1 - 1 = k from rfl,
    show k + 1 - (r + 1) = k - r by omega]

theorem P_diag_zero (k : ℕ) : P (k + 1) (k + 1) 0 = 0 := by
  rw [P_succ]; simp

/-- The Entringer triangle P(k,k,·): closed form and total E_k. -/
theorem ent (k : ℕ) : (∀ r < k, (P k k r : ℚ) = ∑ j ∈ range (r + 1), (r.choose j : ℚ) * ss j * E (k - j)) ∧
    (P k k k : ℚ) = E k := by
  induction k with
  | zero => exact ⟨fun r hr => absurd hr (Nat.not_lt_zero _), by rw [E_zero]; rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hrr : ∀ r ≤ k, (P (k + 1) (k + 1) r : ℚ) =
        ∑ j ∈ range (r + 1), (r.choose j : ℚ) * ss j * E (k + 1 - j) := by
      intro r
      induction r with
      | zero =>
        intro _
        rw [P_diag_zero]; simp [ss_zero]
      | succ r ihr =>
        intro hrk
        rw [P_peel, Nat.cast_add, ihr (by omega)]
        have hp := pascal_sum r (fun j => ss j * E (k + 1 - j))
        simp only [← mul_assoc] at hp
        rw [hp]
        simp only [mul_add, sum_add_distrib]
        have e1 : ∑ j ∈ range (r + 1), (r.choose j : ℚ) * (ss (j + 1) * E (k + 1 - (j + 1))) =
            ∑ j ∈ range (r + 1), (r.choose j : ℚ) * cc j * E (k - j) := by
          apply sum_congr rfl; intro j _; rw [ss_succ, show k + 1 - (j + 1) = k - j by omega]; ring
        have e0 : ∑ j ∈ range (r + 1), (r.choose j : ℚ) * ss j * E (k + 1 - j) =
            ∑ j ∈ range (r + 1), (r.choose j : ℚ) * (ss j * E (k + 1 - j)) := by
          apply sum_congr rfl; intro j _; ring
        rw [e1, e0]
        congr 1
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · rw [Nat.sub_zero, h2]; simp [cc_zero]
        · rw [h1 (k - r) (by omega)]
          have := Psi_vanish r (k - r) hr0 (by omega)
          unfold Psi at this
          rw [show r + (k - r) = k by omega] at this
          linarith
    refine ⟨fun r hr => hrr r (by omega), ?_⟩
    rw [P_peel, Nat.sub_self, Nat.cast_add, hrr k le_rfl]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [ss_zero, P_zero, E_one]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [P_diag_zero, Nat.cast_zero, add_zero]
      have hv := Psi_vanish 1 (k' + 1) le_rfl (by omega)
      unfold Psi at hv
      have hfirst : ∑ j ∈ range (1 + 1), ((1 : ℕ).choose j : ℚ) * cc j * E (1 + (k' + 1) - j) =
          E (k' + 1 + 1) := by
        rw [sum_range_succ, sum_range_one, cc_succ, ss_zero, cc_zero,
          show 1 + (k' + 1) - 0 = k' + 1 + 1 by omega]
        simp
      have hsecond : ∑ j ∈ range (k' + 1 + 1), ((k' + 1).choose j : ℚ) * ss j * E (1 + (k' + 1) - j) =
          ∑ j ∈ range (k' + 1 + 1), ((k' + 1).choose j : ℚ) * ss j * E (k' + 1 + 1 - j) :=
        sum_congr rfl (fun j _ => by rw [show 1 + (k' + 1) - j = k' + 1 + 1 - j by omega])
      rw [hfirst, hsecond] at hv
      linarith

theorem P_diag (m k : ℕ) (hk : k ≤ m) : (P m k m : ℚ) = (m.choose k : ℚ) * E k := by
  rw [P_closed k m m hk le_rfl, Nat.sub_self, Nat.cast_sum, sum_eq_single k]
  · rw [Nat.sub_self, Nat.choose_zero_right, mul_one, Nat.cast_mul, (ent k).2]
  · intro r hr hrk
    rw [mem_range] at hr
    rw [Nat.choose_eq_zero_of_lt (show 0 < k - r by omega)]; simp
  · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self k)) h

/-! ## 4. Luschny's convolution for the diagonal -/

theorem luschny (n : ℕ) : (A386381 (n + 2) : ℚ) =
    ∑ j ∈ range (n + 1), ((n.choose j : ℕ) : ℚ) ^ 2 * j.factorial * E j * A386381 (n + 1 - j) := by
  have h1 : A386381 (n + 2) = R (n + 2) (n + 1) := by
    unfold A386381
    rw [R_step (n + 2) (n + 2) (by omega) le_rfl, show n + 2 - 1 = n + 1 from rfl, Nat.sub_self,
      R_col0 (n + 1) (by omega), mul_zero, add_zero]
  rw [h1, unroll n n le_rfl, Nat.cast_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  push_cast
  rw [P_diag n k (by omega), Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

/-- The diagonal of A386363 coincides with Opus A's convolution definition of A386381. -/
theorem diag_eq_conv (n : ℕ) : A386381 n = A n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | _ | n
  · show R 0 0 = A 0; rw [A]; rfl
  · show R 1 1 = A 1; rw [A]; rfl
  · have h := luschny n
    have h2 : (A (n + 2) : ℚ) = ∑ j ∈ range (n + 1), ((n.choose j : ℕ) : ℚ) ^ 2 * j.factorial * E j *
        A (n + 1 - j) := by
      rw [A]; push_cast
      apply sum_congr rfl; intro j _; rw [zig_spec]
    have h3 : (A386381 (n + 2) : ℚ) = A (n + 2) := by
      rw [h, h2]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [ih (n + 1 - j) (by omega)]
    exact_mod_cast h3

/-! ## The final theorems for the primary definition -/

/-- **OEIS A402435** for the primary definition of A386381 (diagonal of A386363):
v₂(A386381(n)) = n + 1 − A402435(n) for n ≥ 1. -/
theorem oeis_A402435_primary (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℤ) ^ (n + 1 - a402435 n) ∣ (A386381 n : ℤ) ∧
      ¬ (2 : ℤ) ^ (n + 2 - a402435 n) ∣ (A386381 n : ℤ) := by
  rw [diag_eq_conv]; exact oeis_A402435 n hn

/-- Luschny's conjecture in A386381 for the primary definition: 2^(n − s₂(n)) divides 2·A386381(n). -/
theorem oeis_A386381_dvd_primary (n : ℕ) :
    (2 : ℤ) ^ (n - (Nat.digits 2 n).sum) ∣ 2 * (A386381 n : ℤ) := by
  rw [diag_eq_conv]; exact oeis_A386381_dvd n

end A402435

#print axioms A402435.hW
#print axioms A402435.hrec
#print axioms A402435.even_valuation
#print axioms A402435.odd_valuation
#print axioms A402435.oeis_A402435
#print axioms A402435.oeis_A386381_dvd
#print axioms A402435.diag_eq_conv
#print axioms A402435.oeis_A402435_primary
#print axioms A402435.oeis_A386381_dvd_primary
