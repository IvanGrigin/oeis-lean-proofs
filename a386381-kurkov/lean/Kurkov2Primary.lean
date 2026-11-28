/-
Kurkov's second conjecture in OEIS A386381, about the zigzag numbers E = A000111:
  if d > 2 divides E(k), then d divides E(m·φ(d) + k) for every m ≥ 0;
  in particular E(k) ∣ E(m·φ(E(k)) + k) for every k ≠ 3 (and k = 3 is a genuine exception).
Unconditional Lean formalization (Opus A) of Codex's proof (research/A386381/codex/PROOF.md §2–3),
reviewed by Fav 5.2 (research/A386381/fav-5.2/REVIEW.md).

Definition: E n = n!·[xⁿ](sec x + tan x) over ℚ, the e.g.f. definition of the entry A000111
(sec = cos⁻¹, tan = sin·sec), shown to be a natural number `zig n`. The conjecture involves only
A000111 (not A386381(n) itself), so the triangle A386363 is not needed here.

Proof structure:
* §3 (power of two): 2^r ∣ E(2r+1), E(2r) odd (`pow2`, `even_odd`, `two_part`), from the
  coefficient recurrences of tan′ = 1 + tan², sec′ = sec·tan.
* §2 (odd prime powers q = p^e): H_j = D^j(1/(1−z)) = Σ r^j z^r, G_j = H_j − p^j H_j(z^p).
  The rational functions are replaced by polynomials: Φ_j = ((1−z)(1−z^p))^{j+1}·G_j ∈ ℤ[z]
  (via the sequences `sy`, `Tu`). Euler's theorem gives q ∣ every coefficient of
  Φ_{k+h} − ((1−z)(1−z^p))^h·Φ_k, which is evaluated at ζ = −i in ℤ[i]/q; there
  E_j = 2·i^{j+1}·H_j(ζ) (`zig_gauss`) and H_j(ζ^p) = ±H_j(ζ) (`sy_one_sub`), with unit factors.
* CRT over prime powers (`oddPart`) and assembly with the power of two (`kurkov2_of_oddPart`).
Main theorem: `oeis_A386381_conj2`.
-/
import Mathlib

open PowerSeries Finset

namespace Kurkov2P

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


/-! ## A000111: recurrences in ℕ -/

theorem sum_range_double (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ r ∈ range n, (f (2 * r) + f (2 * r + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem sn_odd (n : ℕ) (hn : ¬ Even n) : sn n = 0 := by unfold sn; rw [S_odd n hn, mul_zero]
theorem tn_even (n : ℕ) (hn : Even n) : tn n = 0 := by unfold tn; rw [T_even n hn, mul_zero]

theorem zig_o (r : ℕ) : (zig (2 * r + 1) : ℚ) = tn (2 * r + 1) := by
  rw [zig_spec, E_eq, sn_odd _ (by rintro ⟨x, hx⟩; omega), zero_add]

theorem zig_e (r : ℕ) : (zig (2 * r) : ℚ) = sn (2 * r) := by
  rw [zig_spec, E_eq, tn_even _ ⟨r, by ring⟩, add_zero]

theorem zig_zero : zig 0 = 1 := by
  have : (zig 0 : ℚ) = 1 := by rw [zig_spec, E_eq, sn_zero, tn_zero]; ring
  exact_mod_cast this

theorem zig_one : zig 1 = 1 := by
  have : (zig 1 : ℚ) = 1 := by
    rw [zig_spec, E_eq, sn_odd 1 (by decide), tn_succ]; simp [tn_zero]
  exact_mod_cast this

theorem zig_odd_rec (r : ℕ) : zig (2 * r + 3) =
    ∑ j ∈ range (r + 1), (2 * r + 2).choose (2 * j + 1) * zig (2 * j + 1) *
      zig (2 * r + 2 - (2 * j + 1)) := by
  have h := tn_succ (2 * r + 2)
  rw [if_neg (by omega), zero_add, show 2 * r + 2 + 1 = 2 * (r + 1) + 1 by ring, sum_range_succ,
    sum_range_double] at h
  have hq : (zig (2 * r + 3) : ℚ) = ∑ j ∈ range (r + 1), ((2 * r + 2).choose (2 * j + 1) : ℚ) *
      zig (2 * j + 1) * zig (2 * r + 2 - (2 * j + 1)) := by
    rw [show 2 * r + 3 = 2 * (r + 1) + 1 by ring, zig_o, h, tn_even (2 * (r + 1)) ⟨r + 1, by ring⟩,
      mul_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    rw [tn_even (2 * j) ⟨j, by ring⟩, show 2 * r + 2 - (2 * j + 1) = 2 * (r - j) + 1 by omega,
      zig_o, zig_o]
    ring
  exact_mod_cast hq

theorem zig_even_rec (r : ℕ) : zig (2 * r + 2) =
    ∑ j ∈ range (r + 1), (2 * r + 1).choose (2 * j) * zig (2 * j) * zig (2 * r + 1 - 2 * j) := by
  have h := sn_succ (2 * r + 1)
  rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring, sum_range_double] at h
  have hq : (zig (2 * r + 2) : ℚ) = ∑ j ∈ range (r + 1), ((2 * r + 1).choose (2 * j) : ℚ) *
      zig (2 * j) * zig (2 * r + 1 - 2 * j) := by
    rw [show 2 * r + 2 = 2 * (r + 1) by ring, zig_e, h]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    rw [sn_odd (2 * j + 1) (by rintro ⟨x, hx⟩; omega),
      show 2 * r + 1 - 2 * j = 2 * (r - j) + 1 by omega, zig_e, zig_o]
    ring
  exact_mod_cast hq

/-- 2·d/dx(sec + tan) = 1 + (sec + tan)². -/
theorem dy : d⁄dX (S + T) + d⁄dX (S + T) = 1 + (S + T) * (S + T) := by
  rw [map_add, dS, dT]; linear_combination -S_sq

theorem E_rec (n : ℕ) : 2 * E (n + 1) = (if n = 0 then 1 else 0) +
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) * E k * E (n - k) := by
  have h : (n.factorial : ℚ) * coeff n (d⁄dX (S + T)) + n.factorial * coeff n (d⁄dX (S + T)) =
      n.factorial * coeff n (1 : ℚ⟦X⟧) + n.factorial * coeff n ((S + T) * (S + T)) := by
    rw [← mul_add, ← mul_add, ← LinearMap.map_add, ← LinearMap.map_add, dy]
  rw [egf_mul, coeff_one] at h
  unfold E
  rw [coeff_succ_eq, two_mul, h]
  congr 1
  split_ifs with h0
  · subst h0; simp
  · simp

/-- 2·E(n+1) = [n = 0] + Σ_k C(n,k)·E(k)·E(n−k). -/
theorem zig_rec (n : ℕ) : 2 * zig (n + 1) = (if n = 0 then 1 else 0) +
    ∑ k ∈ range (n + 1), n.choose k * zig k * zig (n - k) := by
  have h := E_rec n
  simp only [← zig_spec] at h
  have : ((2 * zig (n + 1) : ℕ) : ℚ) = (((if n = 0 then 1 else 0) +
      ∑ k ∈ range (n + 1), n.choose k * zig k * zig (n - k) : ℕ) : ℚ) := by
    push_cast; linarith [h]
  exact_mod_cast this

theorem zig_two : zig 2 = 1 := by
  have h := zig_rec 1; simp [sum_range_succ, zig_zero, zig_one] at h; omega
theorem zig_three : zig 3 = 2 := by
  have h := zig_rec 2; simp [sum_range_succ, zig_zero, zig_one, zig_two, Nat.choose] at h; omega
theorem zig_four : zig 4 = 5 := by
  have h := zig_rec 3
  simp [sum_range_succ, zig_zero, zig_one, zig_two, zig_three, Nat.choose] at h; omega

theorem zig_mono (n : ℕ) (hn : 1 ≤ n) : zig n ≤ zig (n + 1) := by
  have h := zig_rec n
  rw [if_neg (by omega), zero_add] at h
  have hsub : ({0, n} : Finset ℕ) ⊆ range (n + 1) := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; simp only [mem_range]; omega
  have hle := Finset.sum_le_sum_of_subset (f := fun k => n.choose k * zig k * zig (n - k)) hsub
  rw [sum_pair (by omega)] at hle
  simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self, Nat.sub_self, zig_zero,
    one_mul, mul_one] at hle
  omega

theorem zig_pos (n : ℕ) : 1 ≤ zig n := by
  rcases n with _ | n
  · rw [zig_zero]
  · induction n with
    | zero => rw [zig_one]
    | succ n ih => exact ih.trans (zig_mono (n + 1) (by omega))

theorem zig_ge (n : ℕ) (hn : 4 ≤ n) : 5 ≤ zig n := by
  induction n, hn using Nat.le_induction with
  | base => rw [zig_four]
  | succ n hn ih => exact ih.trans (zig_mono n (by omega))

/-! ## The power of two (Codex §3; from Opus A's earlier `Kurkov2.lean`) -/
theorem choose_even (r j : ℕ) : 2 ∣ (2 * r + 2).choose (2 * j + 1) := by
  have h : (2 * r + 2) * (2 * r + 1).choose (2 * j) = (2 * r + 2).choose (2 * j + 1) * (2 * j + 1) :=
    Nat.add_one_mul_choose_eq (2 * r + 1) (2 * j)
  have h2 : 2 ∣ (2 * r + 2).choose (2 * j + 1) * (2 * j + 1) :=
    h ▸ ⟨(r + 1) * (2 * r + 1).choose (2 * j), by ring⟩
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_two_left.mpr (odd_two_mul_add_one j)) h2

/-- Codex §3: 2^r divides zig(2r+1). -/
theorem pow2 (r : ℕ) : 2 ^ r ∣ zig (2 * r + 1) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases r with _ | r
  · simp
  · rw [show 2 * (r + 1) + 1 = 2 * r + 3 by ring, zig_odd_rec]
    apply Finset.dvd_sum
    intro j hj
    have hj' : j ≤ r := by simp at hj; omega
    have h1 := ih j (by omega)
    have h2 := ih (r - j) (by omega)
    rw [show 2 * r + 2 - (2 * j + 1) = 2 * (r - j) + 1 by omega]
    have := mul_dvd_mul (mul_dvd_mul (choose_even r j) h1) h2
    rw [show 2 ^ (r + 1) = 2 * 2 ^ j * 2 ^ (r - j) by
      rw [← pow_succ', ← pow_add]; congr 1; omega]
    exact this

/-- Codex §3: zig(2r) is odd. -/
theorem even_odd (r : ℕ) : Odd (zig (2 * r)) := by
  induction r with
  | zero => simp [zig_zero]
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by ring, zig_even_rec, sum_range_succ]
    have hrest : 2 ∣ ∑ j ∈ range r, (2 * r + 1).choose (2 * j) * zig (2 * j) * zig (2 * r + 1 - 2 * j) := by
      apply Finset.dvd_sum
      intro j hj
      have : j < r := mem_range.mp hj
      rw [show 2 * r + 1 - 2 * j = 2 * (r - j) + 1 by omega]
      apply Dvd.dvd.mul_left
      exact (dvd_pow_self 2 (by omega : r - j ≠ 0)).trans (pow2 (r - j))
    have hlast : (2 * r + 1).choose (2 * r) * zig (2 * r) * zig (2 * r + 1 - 2 * r) = (2 * r + 1) * zig (2 * r) := by
      rw [Nat.choose_succ_self_right, show 2 * r + 1 - 2 * r = 1 by omega, zig_one, mul_one]
    rw [hlast]
    exact (even_iff_two_dvd.mpr hrest).add_odd ((odd_two_mul_add_one r).mul ih)

/-- Codex §3, assembly for the power of two (unconditional). -/
theorem two_part (d k m e : ℕ) (hd : 2 < d) (he : 2 ^ e ∣ d) (hk : 2 ^ e ∣ zig k) :
    2 ^ e ∣ zig (k + m * Nat.totient d) := by
  rcases Nat.eq_zero_or_pos e with rfl | hepos
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simpa using hk
  have h2E : 2 ∣ zig k := (dvd_pow_self 2 (by omega)).trans hk
  obtain ⟨r, hr⟩ : ∃ r, k = 2 * r + 1 := by
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exfalso
      have h3 := Nat.odd_iff.mp (even_odd t)
      rw [ht, ← two_mul] at h2E
      omega
    · exact ⟨t, ht⟩
  have hr1 : 1 ≤ r := by
    rcases r with _ | r
    · rw [hr, zig_one] at h2E; omega
    · omega
  obtain ⟨u, hu⟩ := Nat.totient_even hd
  have hφ : 2 ^ (e - 1) ≤ Nat.totient d := by
    have h1 : Nat.totient (2 ^ e) ∣ Nat.totient d := Nat.totient_dvd_of_dvd he
    rw [Nat.totient_prime_pow Nat.prime_two hepos] at h1
    simp only [Nat.add_one_sub_one, mul_one] at h1
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) h1
  have hk' : k + m * Nat.totient d = 2 * (r + m * u) + 1 := by rw [hr, hu]; ring
  rw [hk']
  refine (pow_dvd_pow 2 ?_).trans (pow2 _)
  have hmu : u ≤ m * u := Nat.le_mul_of_pos_left u hmpos
  rcases (show e = 1 ∨ 2 ≤ e by omega) with rfl | he2
  · omega
  · have hpow : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by rw [← pow_succ']; congr 1; omega
    have hlt2 : e - 2 < 2 ^ (e - 2) := Nat.lt_two_pow_self
    omega

/-- Codex §2 for odd moduli; proved below as `oddPart`. -/
def OddPart : Prop :=
  ∀ q k h : ℕ, Odd q → 1 ≤ k → q ∣ zig k → Nat.totient q ∣ h → q ∣ zig (k + h)

/-- The assembly (Codex §3): `OddPart` and the power of two give the conjecture. -/
theorem kurkov2_of_oddPart (H : OddPart) (d k m : ℕ) (hd : 2 < d) (hdk : d ∣ zig k) :
    d ∣ zig (k + m * Nat.totient d) := by
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · rw [zig_zero] at hdk; have := Nat.le_of_dvd one_pos hdk; omega
    · omega
  obtain ⟨e, d', hodd, hdd⟩ := Nat.exists_eq_two_pow_mul_odd (show d ≠ 0 by omega)
  rw [hdd] at hdk ⊢
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
  · exact Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hodd)
  · rw [← hdd]
    exact two_part d k m e hd (hdd ▸ dvd_mul_right _ _) ((dvd_mul_right _ _).trans hdk)
  · exact H d' k _ hodd hk1 ((dvd_mul_left _ _).trans hdk)
      (Dvd.dvd.mul_left (Nat.totient_dvd_of_dvd (dvd_mul_left _ _)) m)

/-! ## The sequences s(y) and T(u) in a commutative ring

s(y) is the sequence of e.g.f. coefficients of R(z·eˣ) at R(z) = y, where R = 1/(1−z) and
D = z·d/dz acts by D R = R² − R; T(u)_n = u^{n+1}·s(1/u)_n is its polynomial form. -/

section Seq
variable {B : Type*} [CommRing B]

def sy (y : B) : ℕ → B
  | 0 => y
  | n + 1 => ∑ k : Fin (n + 1), (n.choose k : B) * sy y k * sy y (n - k) - sy y n
decreasing_by all_goals omega

def Tu (u : B) : ℕ → B
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), (n.choose k : B) * Tu u k * Tu u (n - k) - u * Tu u n
decreasing_by all_goals omega

theorem sy_zero (y : B) : sy y 0 = y := by rw [sy]

theorem sy_succ (y : B) (n : ℕ) : sy y (n + 1) =
    ∑ k ∈ range (n + 1), (n.choose k : B) * sy y k * sy y (n - k) - sy y n := by
  rw [sy, Fin.sum_univ_eq_sum_range (fun k => (n.choose k : B) * sy y k * sy y (n - k)) (n + 1)]

theorem Tu_zero (u : B) : Tu u 0 = 1 := by rw [Tu]

theorem Tu_succ (u : B) (n : ℕ) : Tu u (n + 1) =
    ∑ k ∈ range (n + 1), (n.choose k : B) * Tu u k * Tu u (n - k) - u * Tu u n := by
  rw [Tu, Fin.sum_univ_eq_sum_range (fun k => (n.choose k : B) * Tu u k * Tu u (n - k)) (n + 1)]

theorem map_sy {B' : Type*} [CommRing B'] (f : B →+* B') (y : B) (n : ℕ) :
    f (sy y n) = sy (f y) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [sy_zero, sy_zero]
    · rw [sy_succ, sy_succ, map_sub, map_sum, ih n (by omega)]
      congr 1
      apply sum_congr rfl
      intro k hk
      simp only [mem_range] at hk
      rw [map_mul, map_mul, map_natCast, ih k (by omega), ih (n - k) (by omega)]

theorem map_Tu {B' : Type*} [CommRing B'] (f : B →+* B') (u : B) (n : ℕ) :
    f (Tu u n) = Tu (f u) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [Tu_zero, Tu_zero, map_one]
    · rw [Tu_succ, Tu_succ, map_sub, map_sum, map_mul, ih n (by omega)]
      congr 1
      apply sum_congr rfl
      intro k hk
      simp only [mem_range] at hk
      rw [map_mul, map_mul, map_natCast, ih k (by omega), ih (n - k) (by omega)]

/-- T(u)_n = u^{n+1}·s(y)_n when y·u = 1. -/
theorem Tu_eq (y u : B) (h : y * u = 1) (n : ℕ) : Tu u n = u ^ (n + 1) * sy y n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [Tu_zero, sy_zero, zero_add, pow_one, mul_comm, h]
    · rw [Tu_succ, sy_succ, mul_sub, mul_sum, ih n (by omega)]
      congr 1
      · apply sum_congr rfl
        intro k hk
        simp only [mem_range] at hk
        rw [ih k (by omega), ih (n - k) (by omega),
          show n + 1 + 1 = (k + 1) + (n - k + 1) by omega, pow_add]
        ring
      · ring

/-- H_j(1/z) = (−1)^{j+1} H_j(z): s(1 − y)_{m+1} = (−1)^m·s(y)_{m+1}. -/
theorem sy_one_sub (y : B) (m : ℕ) : sy (1 - y) (m + 1) = (-1) ^ m * sy y (m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [sy_succ, sy_succ]
      simp only [zero_add, sum_range_one, Nat.choose_self, Nat.sub_self, sy_zero, Nat.cast_one,
        pow_zero, one_mul]
      ring
    · rw [sy_succ (1 - y) (m + 1), sy_succ y (m + 1),
        sum_range_succ (fun k => ((m + 1).choose k : B) * sy (1 - y) k * sy (1 - y) (m + 1 - k)) (m + 1),
        sum_range_succ' (fun k => ((m + 1).choose k : B) * sy (1 - y) k * sy (1 - y) (m + 1 - k)) m,
        sum_range_succ (fun k => ((m + 1).choose k : B) * sy y k * sy y (m + 1 - k)) (m + 1),
        sum_range_succ' (fun k => ((m + 1).choose k : B) * sy y k * sy y (m + 1 - k)) m]
      have hmid : ∑ k ∈ range m, ((m + 1).choose (k + 1) : B) * sy (1 - y) (k + 1) *
          sy (1 - y) (m + 1 - (k + 1)) = (-1) ^ (m + 1) * ∑ k ∈ range m,
            ((m + 1).choose (k + 1) : B) * sy y (k + 1) * sy y (m + 1 - (k + 1)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        simp only [mem_range] at hk
        rw [show m + 1 - (k + 1) = (m - k - 1) + 1 by omega, ih k (by omega),
          ih (m - k - 1) (by omega),
          show (-1 : B) ^ (m + 1) = (-1) ^ k * (-1) ^ (m - k - 1) * (-1) ^ 2 by
            rw [← pow_add, ← pow_add]; congr 1; omega]
        ring
      rw [hmid]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, sy_zero,
        Nat.cast_one, one_mul]
      rw [ih m (by omega)]
      ring

end Seq

/-- In a ring with i² = −1 and 2·half = 1: E(n+1) = 2·i^{n+2}·s(ρ)_{n+1}, ρ = (1 − i)/2 = 1/(1 + i).
(Codex: sec x + tan x = i(2R(−i·e^{ix}) − 1).) -/
theorem zig_gauss {B : Type*} [CommRing B] (i half : B) (hi : i * i = -1) (hh : 2 * half = 1)
    (n : ℕ) : (zig (n + 1) : B) = 2 * i ^ (n + 2) * sy ((1 - i) * half) (n + 1) := by
  have hc : i * (2 * ((1 - i) * half) - 1) = 1 := by
    linear_combination (i + 1) * hh - 2 * half * hi
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [sy_succ, sum_range_one]
      simp only [zero_add, zig_one, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul, sy_zero]
      linear_combination (-2 * half * (half * i ^ 2 - 2 * half * i + i - 1)) * hi +
        (-2 * half * i - 1) * hh
    · have hrec : ((2 * zig (n + 1 + 1) : ℕ) : B) =
          ((∑ k ∈ range (n + 1 + 1), (n + 1).choose k * zig k * zig (n + 1 - k) : ℕ) : B) := by
        have := zig_rec (n + 1)
        rw [if_neg (by omega), zero_add] at this
        rw [this]
      push_cast at hrec
      rw [sum_range_succ (fun k => ((n + 1).choose k : B) * (zig k : B) * (zig (n + 1 - k) : B)) (n + 1),
        sum_range_succ' (fun k => ((n + 1).choose k : B) * (zig k : B) * (zig (n + 1 - k) : B)) n]
        at hrec
      rw [sy_succ,
        sum_range_succ (fun k => ((n + 1).choose k : B) * sy ((1 - i) * half) k *
          sy ((1 - i) * half) (n + 1 - k)) (n + 1),
        sum_range_succ' (fun k => ((n + 1).choose k : B) * sy ((1 - i) * half) k *
          sy ((1 - i) * half) (n + 1 - k)) n]
      have hmid : ∑ k ∈ range n, ((n + 1).choose (k + 1) : B) * (zig (k + 1) : B) *
          (zig (n + 1 - (k + 1)) : B) = 4 * i ^ (n + 3) * ∑ k ∈ range n,
            ((n + 1).choose (k + 1) : B) * sy ((1 - i) * half) (k + 1) *
              sy ((1 - i) * half) (n + 1 - (k + 1)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        simp only [mem_range] at hk
        rw [show n + 1 - (k + 1) = (n - k - 1) + 1 by omega, ih k (by omega),
          ih (n - k - 1) (by omega),
          show i ^ (n + 3) = i ^ (k + 2) * i ^ (n - k - 1 + 2) by rw [← pow_add]; congr 1; omega]
        ring
      rw [hmid] at hrec
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
        one_mul, mul_one, zig_zero, sy_zero, ih n (by omega)] at hrec ⊢
      generalize hM : ∑ k ∈ range n, ((n + 1).choose (k + 1) : B) * sy ((1 - i) * half) (k + 1) *
        sy ((1 - i) * half) (n + 1 - (k + 1)) = M at hrec ⊢
      linear_combination half * hrec + (2 * i ^ (n + 2) * sy ((1 - i) * half) (n + 1) -
        ((zig (n + 1 + 1) : B) - 2 * i ^ (n + 3) * M)) * hh -
          2 * i ^ (n + 2) * sy ((1 - i) * half) (n + 1) * hc

/-! ## Power series: H_j = D^j R, its expansion by p, and G = R(z) − R(z^p) -/

/-- H_j = Σ r^j z^r = D^j (1/(1−z)). -/
noncomputable def H (n : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun r => ((r : ℤ)) ^ n

theorem coeff_natCast_mul' (c : ℕ) (f : ℤ⟦X⟧) (r : ℕ) :
    coeff r ((c : ℤ⟦X⟧) * f) = c * coeff r f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem H_rec (n : ℕ) :
    H (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℤ⟦X⟧) * H k * H (n - k) - H n := by
  ext r
  rw [map_sub, map_sum]
  simp only [mul_assoc]
  simp only [coeff_natCast_mul']
  simp only [coeff_mul, H, coeff_mk]
  rw [show ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) * ∑ x ∈ antidiagonal r,
      (x.1 : ℤ) ^ k * (x.2 : ℤ) ^ (n - k) = ∑ x ∈ antidiagonal r, ((x.1 : ℤ) + x.2) ^ n by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [add_pow]
    apply sum_congr rfl
    intro k _
    ring]
  rw [sum_congr rfl (fun x hx => by
      rw [show ((x.1 : ℤ) + x.2) = r by rw [← (mem_antidiagonal.mp hx)]; push_cast; rfl]),
    sum_const, Nat.card_antidiagonal]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem H0_mul : H 0 * (1 - X) = 1 := by
  rw [show H 0 = PowerSeries.mk 1 by ext r; simp [H]]
  exact mk_one_mul_one_sub_eq_one ℤ

theorem sy_H (n : ℕ) : sy (H 0) n = H n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [sy_zero]
    · rw [sy_succ, H_rec, ih n (by omega)]
      congr 1
      apply sum_congr rfl
      intro k hk
      simp only [mem_range] at hk
      rw [ih k (by omega), ih (n - k) (by omega)]

theorem Tu_X (n : ℕ) : Tu (1 - X : ℤ⟦X⟧) n = (1 - X) ^ (n + 1) * H n := by
  rw [Tu_eq (H 0) _ H0_mul, sy_H]

theorem Tu_Xp (p : ℕ) (hp : p ≠ 0) (n : ℕ) :
    Tu (1 - X ^ p : ℤ⟦X⟧) n = (1 - X ^ p) ^ (n + 1) * expand p hp (H n) := by
  have h := congrArg (expand p hp) (Tu_X n)
  rw [map_mul, map_pow, map_sub, map_one, expand_X] at h
  rw [← h]
  have := map_Tu ((expand p hp : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧).toRingHom) (1 - X : ℤ⟦X⟧) n
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_one, expand_X] at this
  exact this.symm

/-- G_j = D^j (R(z) − R(z^p)) = Σ_{p ∤ r} r^j z^r. -/
noncomputable def G (p n : ℕ) (hp : p ≠ 0) : ℤ⟦X⟧ := H n - (p : ℤ⟦X⟧) ^ n * expand p hp (H n)

theorem coeff_G (p n : ℕ) (hp : p ≠ 0) (r : ℕ) :
    coeff r (G p n hp) = if p ∣ r then 0 else (r : ℤ) ^ n := by
  unfold G
  rw [map_sub, ← Nat.cast_pow, coeff_natCast_mul', coeff_expand]
  simp only [H, coeff_mk]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
    push_cast
    ring
  · simp

/-! ## The polynomials Φ_j = ((1−z)(1−z^p))^{j+1}·G_j and the congruence -/

noncomputable def Φ (p j : ℕ) : Polynomial ℤ :=
  (1 - Polynomial.X ^ p) ^ (j + 1) * Tu (1 - Polynomial.X) j -
    (p : Polynomial ℤ) ^ j * (1 - Polynomial.X) ^ (j + 1) * Tu (1 - Polynomial.X ^ p) j

noncomputable def Ψ (p k h : ℕ) : Polynomial ℤ :=
  Φ p (k + h) - (1 - Polynomial.X) ^ h * (1 - Polynomial.X ^ p) ^ h * Φ p k

theorem coe_Φ (p j : ℕ) (hp : p ≠ 0) :
    (Polynomial.coeToPowerSeries.ringHom (Φ p j) : ℤ⟦X⟧) =
      (1 - X) ^ (j + 1) * (1 - X ^ p) ^ (j + 1) * G p j hp := by
  unfold Φ G
  simp only [map_sub, map_mul, map_pow, map_one, map_natCast, map_Tu]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [Tu_X, Tu_Xp p hp]
  ring

/-- **Euler**: every coefficient of Ψ is divisible by p^e when φ(p^e) ∣ h. -/
theorem Ψ_dvd (p e k h : ℕ) (hp : p.Prime) (hφ : Nat.totient (p ^ e) ∣ h) (i : ℕ) :
    ((p ^ e : ℕ) : ℤ) ∣ (Ψ p k h).coeff i := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hc : (Polynomial.coeToPowerSeries.ringHom (Ψ p k h) : ℤ⟦X⟧) =
      (1 - X) ^ (k + h + 1) * (1 - X ^ p) ^ (k + h + 1) * (G p (k + h) hp0 - G p k hp0) := by
    unfold Ψ
    rw [map_sub, map_mul, map_mul, coe_Φ p _ hp0, coe_Φ p _ hp0]
    simp only [map_sub, map_mul, map_pow, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X]
    ring
  have key : ∀ r, ((p ^ e : ℕ) : ℤ) ∣ coeff r (G p (k + h) hp0 - G p k hp0) := by
    intro r
    rw [map_sub, coeff_G, coeff_G]
    split_ifs with hr
    · simp
    · have hcop : Nat.Coprime r (p ^ e) :=
        Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hr))
      obtain ⟨t, ht⟩ := hφ
      have h2 : r ^ h ≡ 1 [MOD p ^ e] := by
        rw [ht, pow_mul]
        simpa using (Nat.ModEq.pow_totient hcop).pow t
      have h3 := h2.symm.dvd
      push_cast at h3
      rw [pow_add, show (r : ℤ) ^ k * (r : ℤ) ^ h - (r : ℤ) ^ k = (r : ℤ) ^ k * ((r : ℤ) ^ h - 1) by
        ring]
      exact dvd_mul_of_dvd_right h3 _
  have hall : ∀ r, ((p ^ e : ℕ) : ℤ) ∣
      coeff r (Polynomial.coeToPowerSeries.ringHom (Ψ p k h) : ℤ⟦X⟧) := by
    intro r
    rw [hc, coeff_mul]
    exact dvd_sum fun x _ => dvd_mul_of_dvd_right (key _) _
  have := hall i
  rwa [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] at this

theorem ev_zero_of_dvd {B : Type*} [CommRing B] (q : ℤ) (hq : (q : B) = 0) (P : Polynomial ℤ)
    (hP : ∀ i, q ∣ P.coeff i) (ζ : B) : P.eval₂ (Int.castRingHom B) ζ = 0 := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨c, hc⟩ := hP i
  rw [hc, map_mul, eq_intCast, hq, zero_mul, zero_mul]

theorem ev_Φ {B : Type*} [CommRing B] (ζ : B) (p j : ℕ) :
    (Φ p j).eval₂ (Int.castRingHom B) ζ =
      (1 - ζ ^ p) ^ (j + 1) * Tu (1 - ζ) j - (p : B) ^ j * (1 - ζ) ^ (j + 1) * Tu (1 - ζ ^ p) j := by
  have hT : ∀ (u : Polynomial ℤ) (n : ℕ),
      (Tu u n).eval₂ (Int.castRingHom B) ζ = Tu (u.eval₂ (Int.castRingHom B) ζ) n :=
    fun u n => map_Tu (Polynomial.eval₂RingHom (Int.castRingHom B) ζ) u n
  unfold Φ
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_one,
    Polynomial.eval₂_X, hT, Polynomial.eval₂_natCast]

theorem ev_Ψ {B : Type*} [CommRing B] (ζ : B) (p k h : ℕ) :
    (Ψ p k h).eval₂ (Int.castRingHom B) ζ = (Φ p (k + h)).eval₂ (Int.castRingHom B) ζ -
      (1 - ζ) ^ h * (1 - ζ ^ p) ^ h * (Φ p k).eval₂ (Int.castRingHom B) ζ := by
  unfold Ψ
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_one,
    Polynomial.eval₂_X]

/-! ## Evaluation at ζ = −i in ℤ[i]/q (Codex §2) -/

section Gauss
variable (q : ℕ)

abbrev K := GaussianInt ⧸ Ideal.span {((q : ℤ) : GaussianInt)}

noncomputable def iK : K q := Ideal.Quotient.mk _ ⟨0, 1⟩
noncomputable def halfK : K q := (((q + 1) / 2 : ℕ) : K q)

theorem iK_mul : iK q * iK q = -1 := by
  unfold iK
  rw [← map_mul, show ((⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩) = -1 by decide, map_neg, map_one]

theorem castK (n : ℤ) : (n : K q) = 0 ↔ (q : ℤ) ∣ n := by
  rw [← map_intCast (Ideal.Quotient.mk (Ideal.span {((q : ℤ) : GaussianInt)})),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Zsqrtd.intCast_dvd_intCast]

theorem natK (n : ℕ) : (n : K q) = 0 ↔ q ∣ n := by
  have := castK q (n : ℤ)
  rw [Int.cast_natCast] at this
  rw [this]
  exact Int.natCast_dvd_natCast

theorem hhK (hq : Odd q) : 2 * halfK q = 1 := by
  have h : 2 * ((q + 1) / 2) = q + 1 := by obtain ⟨t, rfl⟩ := hq; omega
  have h1 := congrArg (fun n : ℕ => (n : K q)) h
  have h2 : (q : K q) = 0 := (natK q q).mpr dvd_rfl
  push_cast at h1
  unfold halfK
  rw [h1, h2, zero_add]

end Gauss

/-- The common core of both cases p ≡ 1, 3 (mod 4). -/
theorem core (p e k h : ℕ) (he : 1 ≤ e) (hodd : Odd (p ^ e)) (hk : 1 ≤ k)
    (hΨ : ∀ i, ((p ^ e : ℕ) : ℤ) ∣ (Ψ p k h).coeff i)
    (ρp : K (p ^ e)) (c : ℕ → K (p ^ e)) (hρp : ρp * (1 - (-iK (p ^ e)) ^ p) = 1)
    (hc : ∀ j, 1 ≤ j → sy ρp j = c j * sy ((1 - iK (p ^ e)) * halfK (p ^ e)) j)
    (hdiv : p ^ e ∣ zig k) : p ^ e ∣ zig (k + h) := by
  have hi := iK_mul (p ^ e)
  have hh := hhK (p ^ e) hodd
  have hρ : (1 - iK (p ^ e)) * halfK (p ^ e) * (1 - -iK (p ^ e)) = 1 := by
    linear_combination hh - halfK (p ^ e) * hi
  have link : ∀ j, 1 ≤ j → ((zig j : ℕ) : K (p ^ e)) =
      2 * iK (p ^ e) ^ (j + 1) * sy ((1 - iK (p ^ e)) * halfK (p ^ e)) j := by
    intro j hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact zig_gauss _ _ hi hh n
  have u2 : IsUnit (2 : K (p ^ e)) := IsUnit.of_mul_eq_one _ hh
  have ui : IsUnit (iK (p ^ e)) :=
    IsUnit.of_mul_eq_one (-iK (p ^ e)) (by rw [mul_neg, hi, neg_neg])
  have u1 : IsUnit (1 - -iK (p ^ e)) :=
    IsUnit.of_mul_eq_one ((1 - iK (p ^ e)) * halfK (p ^ e)) (by rw [mul_comm]; exact hρ)
  have up : IsUnit (1 - (-iK (p ^ e)) ^ p) :=
    IsUnit.of_mul_eq_one ρp (by rw [mul_comm]; exact hρp)
  have hnil : ∀ j, 1 ≤ j → IsUnit (1 - (p : K (p ^ e)) ^ j * c j) := by
    intro j hj
    apply IsNilpotent.isUnit_one_sub
    refine ⟨e, ?_⟩
    have hz : ((p : K (p ^ e))) ^ (j * e) = 0 := by
      have := (natK (p ^ e) (p ^ (j * e))).mpr (pow_dvd_pow p (Nat.le_mul_of_pos_left e (by omega)))
      exact_mod_cast this
    rw [mul_pow, ← pow_mul, hz, zero_mul]
  have hev : ∀ j, 1 ≤ j → (Φ p j).eval₂ (Int.castRingHom (K (p ^ e))) (-iK (p ^ e)) =
      (1 - -iK (p ^ e)) ^ (j + 1) * (1 - (-iK (p ^ e)) ^ p) ^ (j + 1) *
        ((1 - (p : K (p ^ e)) ^ j * c j) * sy ((1 - iK (p ^ e)) * halfK (p ^ e)) j) := by
    intro j hj
    rw [ev_Φ, Tu_eq _ _ hρ, Tu_eq ρp _ hρp, hc j hj]
    ring
  have hΨ0 := ev_zero_of_dvd ((p ^ e : ℕ) : ℤ)
    (by rw [Int.cast_natCast]; exact (natK _ _).mpr dvd_rfl) (Ψ p k h) hΨ (-iK (p ^ e))
  rw [ev_Ψ, hev (k + h) (by omega), hev k hk] at hΨ0
  have hsk : sy ((1 - iK (p ^ e)) * halfK (p ^ e)) k = 0 := by
    have := (natK _ _).mpr hdiv
    rw [link k hk] at this
    exact ((u2.mul (ui.pow _)).mul_right_eq_zero).mp this
  simp only [hsk, mul_zero, sub_zero] at hΨ0
  have hs : sy ((1 - iK (p ^ e)) * halfK (p ^ e)) (k + h) = 0 := by
    have := ((u1.pow _).mul (up.pow _)).mul_right_eq_zero.mp hΨ0
    exact ((hnil _ (by omega)).mul_right_eq_zero).mp this
  rw [← natK, link (k + h) (by omega), hs, mul_zero]

/-- **Codex §2**: odd prime powers. -/
theorem prime_pow_part (p e k h : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hφ : Nat.totient (p ^ e) ∣ h) (hdiv : p ^ e ∣ zig k) : p ^ e ∣ zig (k + h) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hodd : Odd (p ^ e) := hpo.pow
  have hΨ := Ψ_dvd p e k h hp hφ
  have hi := iK_mul (p ^ e)
  have hh := hhK (p ^ e) hodd
  have h4 : (-iK (p ^ e)) ^ 4 = 1 := by
    linear_combination (iK (p ^ e) * iK (p ^ e) - 1) * hi
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hpo) with h1 | h3
  · obtain ⟨t, ht⟩ : ∃ t, p = 4 * t + 1 := ⟨p / 4, by omega⟩
    have hz : (-iK (p ^ e)) ^ p = -iK (p ^ e) := by
      have : (-iK (p ^ e)) ^ p = (-iK (p ^ e)) ^ (4 * t + 1) := by rw [← ht]
      rw [this, pow_add, pow_mul, h4, one_pow, one_mul, pow_one]
    refine core p e k h he hodd hk hΨ ((1 - iK (p ^ e)) * halfK (p ^ e)) (fun _ => 1) ?_
      (fun j _ => by rw [one_mul]) hdiv
    rw [hz]
    linear_combination hh - halfK (p ^ e) * hi
  · obtain ⟨t, ht⟩ : ∃ t, p = 4 * t + 3 := ⟨p / 4, by omega⟩
    have hz : (-iK (p ^ e)) ^ p = iK (p ^ e) := by
      have : (-iK (p ^ e)) ^ p = (-iK (p ^ e)) ^ (4 * t + 3) := by rw [← ht]
      rw [this, pow_add, pow_mul, h4, one_pow, one_mul]
      linear_combination (-iK (p ^ e)) * hi
    refine core p e k h he hodd hk hΨ (1 - (1 - iK (p ^ e)) * halfK (p ^ e))
      (fun j => (-1) ^ (j + 1)) ?_ ?_ hdiv
    · rw [hz]
      linear_combination iK (p ^ e) * hh - halfK (p ^ e) * hi
    · intro j hj
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [sy_one_sub]
      ring

/-- Codex §2 for every odd modulus (Chinese remainder theorem over the prime powers). -/
theorem oddPart : OddPart := by
  intro q
  induction q using Nat.recOnPrimeCoprime with
  | zero =>
    intro k h hodd
    simp [Nat.odd_iff] at hodd
  | prime_pow p n hp =>
    intro k h hodd hk hd hφ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_pow.mpr ⟨⟨1, rfl⟩, by omega⟩)
    exact prime_pow_part p n k h hp hp2 hk hφ hd
  | coprime a b _ _ hab iha ihb =>
    intro k h hodd hk hd hφ
    obtain ⟨hoa, hob⟩ := Nat.odd_mul.mp hodd
    rw [Nat.totient_mul hab] at hφ
    exact hab.mul_dvd_of_dvd_of_dvd
      (iha k h hoa hk ((dvd_mul_right a b).trans hd) ((dvd_mul_right _ _).trans hφ))
      (ihb k h hob hk ((dvd_mul_left b a).trans hd) ((dvd_mul_left _ _).trans hφ))

/-- **Kurkov's second conjecture in A386381**, in the entry's words: with E = A000111, if d > 2 is a
divisor of E(k), then d is also a divisor of E(m·φ(d) + k) for every natural m; in particular
E(k) divides E(m·φ(E(k)) + k) for every k ≥ 0 except k = 3, where it fails (E(3) = 2, E(4) = 5). -/
theorem oeis_A386381_conj2 :
    (∀ d k m : ℕ, 2 < d → d ∣ zig k → d ∣ zig (m * Nat.totient d + k)) ∧
    (∀ k m : ℕ, k ≠ 3 → zig k ∣ zig (m * Nat.totient (zig k) + k)) ∧
    ¬ zig 3 ∣ zig (1 * Nat.totient (zig 3) + 3) := by
  have main : ∀ d k m : ℕ, 2 < d → d ∣ zig k → d ∣ zig (m * Nat.totient d + k) := by
    intro d k m hd hdk
    rw [add_comm]
    exact kurkov2_of_oddPart oddPart d k m hd hdk
  refine ⟨main, fun k m hk => ?_, ?_⟩
  · by_cases h2 : 2 < zig k
    · exact main _ k m h2 dvd_rfl
    · have h1 := zig_pos k
      rcases (show zig k = 1 ∨ zig k = 2 by omega) with h | h
      · rw [h]; exact one_dvd _
      · exfalso
        have hk3 : k ≤ 3 := by
          by_contra hc
          have := zig_ge k (by omega)
          omega
        interval_cases k <;> simp_all [zig_zero, zig_one, zig_two]
  · rw [zig_three, Nat.totient_two]
    norm_num [zig_four]

end Kurkov2P

#print axioms Kurkov2P.zig_gauss
#print axioms Kurkov2P.prime_pow_part
#print axioms Kurkov2P.oddPart
#print axioms Kurkov2P.oeis_A386381_conj2
