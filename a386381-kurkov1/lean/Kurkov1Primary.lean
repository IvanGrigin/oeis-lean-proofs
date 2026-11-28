/-
Kurkov1Primary (Opus C, 28.11.2026). OEIS A386381, Conjecture 1 (M. Kurkov), for the primary
definition of A386381 (main diagonal of the triangle A386363), with E = A000111:
  "if d is a divisor of a(k), then d is also a divisor of a(m*d + k) where m is any natural
   number. In particular, a(k) is a divisor of a(m*a(k) + k) for any k >= 0."
Contents: (1) Codex's file research/A386381/codex/lean/Kurkov1.lean (block law for the
convolution with arbitrary integer weights), copied verbatim except that its imports are replaced
by `import Mathlib`; (2) the definition bridge research/A386381/opus-c/lean/A386381Def.lean
(triangle, diagonal, Luschny's convolution `luschny`, `diag_eq_conv`), copied verbatim;
(3) the final theorems `kurkov1`, `kurkov1_particular`.
-/
import Mathlib

/-! The convolution in §1 of PROOF.md, with arbitrary integer weights. -/
namespace Kurkov

def coeff (n j : ℕ) : ℤ := (j.factorial : ℤ) * (n.choose j : ℤ)^2

def Convolution (E b : ℕ → ℤ) : Prop :=
  ∀ n, b (n+1) = ∑ j ∈ Finset.range (n+1), coeff n j * E j * b (n-j)

/-- The falling factorial is polynomial even across the boundary j > n. -/
private theorem coeff_period (d n j : ℕ) :
    coeff (d+n) j ≡ coeff n j [ZMOD (d : ℤ)] := by
  have h : ((d+n).descFactorial j : ZMod d) = (n.descFactorial j : ZMod d) := by
    simp [← descPochhammer_eval_eq_descFactorial (ZMod d)]
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  simp only [coeff, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
  -- Multiply the difference of the two falling factorials by the sum
  -- of the binomial coefficients. No cancellation in ZMod is required.
  linear_combination (↑((d+n).choose j) + ↑(n.choose j) : ZMod d) * h

theorem block (E b : ℕ → ℤ) (h0 : b 0 = 1) (rec : Convolution E b)
    (d : ℕ) (_hd : 1 ≤ d) (n : ℕ) : b (d+n) ≡ b d * b n [ZMOD (d : ℤ)] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [h0]
    | succ n =>
      rw [← Nat.add_assoc, rec (d+n), rec n, Finset.mul_sum]
      let term := fun j => b d * (coeff n j * E j * b (n-j))
      have extend : (∑ j ∈ Finset.range (n+1), term j) =
          ∑ j ∈ Finset.range (d+n+1), term j := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj
        have lt : n < j := by simpa using hj
        simp [term, coeff, Nat.choose_eq_zero_of_lt lt]
      change _ ≡ ∑ j ∈ Finset.range (n+1), term j [ZMOD (d : ℤ)]
      rw [extend]
      apply Int.ModEq.sum
      intro j _
      have hc := (coeff_period d n j).mul_right (E j)
      by_cases hj : j ≤ n
      · have hs := ih (n-j) (by omega)
        rw [show d+n-j = d+(n-j) by omega]
        simpa [term, mul_left_comm, mul_comm, mul_assoc] using hc.mul hs
      · have hz := hc.mul_right (b (d+n-j))
        simpa [term, coeff, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)] using hz

theorem dvd_shift (E b : ℕ → ℤ) (h0 : b 0 = 1) (rec : Convolution E b)
    (d : ℕ) (hd : 1 ≤ d) (k m : ℕ) (hk : (d : ℤ) ∣ b k) :
    (d : ℤ) ∣ b (k+m*d) := by
  induction m with
  | zero => simpa using hk
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm (k+m*d)]
    apply Int.modEq_zero_iff_dvd.mp
    apply (block E b h0 rec d hd (k+m*d)).trans
    exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ih _)

end Kurkov

#print axioms Kurkov.block
#print axioms Kurkov.dvd_shift

/-! ## The bridge (from A386381Def.lean) -/

open PowerSeries Finset

namespace A386381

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

/-- Opus A's definition of A386381 by Luschny's convolution (copied verbatim). -/
noncomputable def A : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => ∑ j ∈ range (n + 1), (n.choose j) ^ 2 * j.factorial * zig j * A (n + 1 - j)
decreasing_by omega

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

/-! ## Kurkov's Conjecture 1 for the diagonal of A386363 -/

theorem conv_int (n : ℕ) : (A386381 (n + 1 + 1) : ℤ) =
    ∑ j ∈ range (n + 1), Kurkov.coeff n j * (zig j : ℤ) * (A386381 (n - j + 1) : ℤ) := by
  rw [diag_eq_conv, A]
  push_cast
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [diag_eq_conv (n - j + 1), show n + 1 - j = n - j + 1 by omega, Kurkov.coeff]
  ring

/-- **OEIS A386381, Conjecture 1** (M. Kurkov): if d divides a(k), then d divides a(m·d + k)
for every natural m; here a(n) = A386381(n) = R n n, the main diagonal of A386363. -/
theorem kurkov1 (d k m : ℕ) (h : d ∣ A386381 k) : d ∣ A386381 (m * d + k) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using h
  rcases k with _ | k
  · have h1 : A386381 0 = 1 := rfl
    rw [h1, Nat.dvd_one] at h
    subst h
    exact one_dvd _
  · have h0 : (fun n => (A386381 (n + 1) : ℤ)) 0 = 1 := rfl
    have hrec : Kurkov.Convolution (fun j => (zig j : ℤ)) (fun n => (A386381 (n + 1) : ℤ)) := by
      intro n
      exact conv_int n
    have hk : (d : ℤ) ∣ (fun n => (A386381 (n + 1) : ℤ)) k := Int.natCast_dvd_natCast.2 h
    have := Kurkov.dvd_shift _ _ h0 hrec d hd k m hk
    rw [show k + m * d + 1 = m * d + (k + 1) by ring] at this
    exact Int.natCast_dvd_natCast.1 this

/-- The particular case of the entry: a(k) divides a(m·a(k) + k). -/
theorem kurkov1_particular (k m : ℕ) : A386381 k ∣ A386381 (m * A386381 k + k) :=
  kurkov1 _ k m dvd_rfl

end A386381

#print axioms Kurkov.block
#print axioms Kurkov.dvd_shift
#print axioms A386381.diag_eq_conv
#print axioms A386381.kurkov1
#print axioms A386381.kurkov1_particular
