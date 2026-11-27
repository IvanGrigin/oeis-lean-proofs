import Mathlib

/-!
# OEIS A395009: the zeros

`a(n)` is the greatest `k < n` with `{Φ k} < {Φ n}`; it is `0` exactly when no `k` with
`0 < k < n` has `{Φ k} < {Φ n}`.  We prove that this happens if and only if `n` is a
Fibonacci number with odd index.
-/

open Real Nat

namespace A395009

local notation "Φ" => goldenRatio
local notation "Ψ" => goldenConj

theorem abs_psi : |Ψ| = -Ψ := abs_of_neg goldenConj_neg

theorem abs_psi_pos : 0 < |Ψ| := abs_pos.mpr goldenConj_ne_zero

theorem abs_psi_lt_one : |Ψ| < 1 := by
  rw [abs_psi]
  linarith [neg_one_lt_goldenConj]

/-- The determinant of two consecutive Fibonacci vectors. -/
def D (m : ℕ) : ℤ := (fib m : ℤ) * fib (m + 2) - (fib (m + 1) : ℤ) ^ 2

theorem D_succ (m : ℕ) : D (m + 1) = -D m := by
  have h1 : (fib (m + 2) : ℤ) = fib m + fib (m + 1) := by exact_mod_cast fib_add_two
  have h2 : (fib (m + 1 + 2) : ℤ) = fib (m + 1) + fib (m + 1 + 1) := by
    exact_mod_cast fib_add_two
  have h3 : (fib (m + 1 + 1) : ℤ) = fib (m + 2) := rfl
  simp only [D]
  rw [h2, h3, h1]
  ring

theorem D_abs (m : ℕ) : |D m| = 1 := by
  induction m with
  | zero => simp [D]
  | succ m ih => rw [D_succ, abs_neg, ih]

/-- Best approximation: `|k Φ - j| ≥ |Ψ| ^ m` for `0 < k < F_{m+1}`. -/
theorem best (m : ℕ) (k j : ℤ) (hk : 0 < k) (hk' : k < fib (m + 1)) :
    |Ψ| ^ m ≤ |(k : ℝ) * Φ - j| := by
  have e1 : (fib (m + 1) : ℝ) - Φ * fib m = Ψ ^ m := fib_succ_sub_goldenRatio_mul_fib m
  have e2 : (fib (m + 2) : ℝ) - Φ * fib (m + 1) = Ψ ^ (m + 1) :=
    fib_succ_sub_goldenRatio_mul_fib (m + 1)
  have e3 : Ψ ^ (m + 1) = Ψ ^ m * Ψ := pow_succ Ψ m
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = k * fib (m + 2) - j * fib (m + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = j * fib m - k * fib (m + 1) := ⟨_, rfl⟩
  have hid : ((k : ℝ) * Φ - j) * (D m : ℝ) = -(Ψ ^ m * ((A : ℝ) + B * Ψ)) := by
    rw [hA, hB]
    simp only [D]
    push_cast
    linear_combination (-((k : ℝ) * fib (m + 2) - j * fib (m + 1))) * e1
      - ((j : ℝ) * fib m - k * fib (m + 1)) * e2 - ((j : ℝ) * fib m - k * fib (m + 1)) * e3
  have hkD : A * fib m + B * fib (m + 1) = k * D m := by
    rw [hA, hB]
    simp only [D]
    ring
  have hFm : (0 : ℤ) ≤ fib m := Int.natCast_nonneg _
  have hFm1 : (0 : ℤ) ≤ fib (m + 1) := Int.natCast_nonneg _
  have hDk : -k ≤ k * D m ∧ k * D m ≤ k ∧ k * D m ≠ 0 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (D_abs m) with h | h <;> rw [h] <;>
      refine ⟨by omega, by omega, by omega⟩
  have hpsi : Ψ < 0 := goldenConj_neg
  have hX : 1 ≤ |(A : ℝ) + B * Ψ| := by
    rcases lt_trichotomy B 0 with hB0 | hB0 | hB0
    · have hA1 : 1 ≤ A := by
        by_contra hA0
        rw [not_le] at hA0
        have h1 : A * fib m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hFm
        have h2 : (B + 1) * fib (m + 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by omega) hFm1
        have h3 : (B + 1) * (fib (m + 1) : ℤ) = B * fib (m + 1) + fib (m + 1) := by ring
        omega
      have hA1' : (1 : ℝ) ≤ A := by exact_mod_cast hA1
      have hB0' : (B : ℝ) ≤ 0 := by exact_mod_cast hB0.le
      have : 0 ≤ (B : ℝ) * Ψ := mul_nonneg_of_nonpos_of_nonpos hB0' hpsi.le
      exact le_trans (by linarith) (le_abs_self _)
    · have hA0 : A ≠ 0 := by
        rintro rfl
        rw [hB0] at hkD
        simp only [zero_mul, add_zero] at hkD
        exact hDk.2.2 hkD.symm
      have : (1 : ℤ) ≤ |A| := Int.one_le_abs hA0
      have h' : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast this
      rw [hB0]
      simpa using h'
    · have hA1 : A ≤ -1 := by
        by_contra hA0
        rw [not_le] at hA0
        have h1 : 0 ≤ A * fib m := mul_nonneg (by omega) hFm
        have h2 : 0 ≤ (B - 1) * fib (m + 1) := mul_nonneg (by omega) hFm1
        have h3 : (B - 1) * (fib (m + 1) : ℤ) = B * fib (m + 1) - fib (m + 1) := by ring
        omega
      have hA1' : (A : ℝ) ≤ -1 := by exact_mod_cast hA1
      have hB0' : (0 : ℝ) ≤ B := by exact_mod_cast hB0.le
      have : (B : ℝ) * Ψ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB0' hpsi.le
      exact le_trans (by linarith) (neg_le_abs _)
  have hDabs : |(D m : ℝ)| = 1 := by
    rw [← Int.cast_abs, D_abs]
    simp
  have habs := congrArg abs hid
  rw [abs_mul, abs_neg, abs_mul, abs_pow, hDabs, mul_one] at habs
  rw [habs]
  exact le_mul_of_one_le_right (pow_nonneg (abs_nonneg _) _) hX

theorem fract_ge (m k : ℕ) (hk : 0 < k) (hk' : k < fib (m + 1)) :
    |Ψ| ^ m ≤ Int.fract (Φ * k) := by
  have h := best m k ⌊Φ * (k : ℝ)⌋ (by exact_mod_cast hk) (by exact_mod_cast hk')
  have e : ((k : ℤ) : ℝ) * Φ - ⌊Φ * (k : ℝ)⌋ = Int.fract (Φ * k) := by
    rw [← Int.self_sub_floor]
    push_cast
    ring
  rw [e, abs_of_nonneg (Int.fract_nonneg (Φ * (k : ℝ)))] at h
  exact h

theorem lt_fib (n : ℕ) : n < fib (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 < fib (n + 1) := fib_pos.mpr (by omega)
    have h2 : fib (n + 1 + 2) = fib (n + 1) + fib (n + 1 + 1) := fib_add_two
    have h3 : fib (n + 1 + 1) = fib (n + 2) := rfl
    omega

theorem fract_pos (n : ℕ) (hn : 0 < n) : 0 < Int.fract (Φ * n) :=
  lt_of_lt_of_le (pow_pos abs_psi_pos _) (fract_ge (n + 1) n hn (lt_fib n))

theorem abs_psi_pow_odd (i : ℕ) : |Ψ| ^ (2 * i + 1) = -Ψ ^ (2 * i + 1) := by
  rw [abs_psi, Odd.neg_pow ⟨i, rfl⟩]

/-- `{Φ F_m} = |Ψ| ^ m` for odd `m`. -/
theorem fract_fib (i : ℕ) : Int.fract (Φ * fib (2 * i + 1)) = |Ψ| ^ (2 * i + 1) := by
  have e1 : (fib (2 * i + 1 + 1) : ℝ) - Φ * fib (2 * i + 1) = Ψ ^ (2 * i + 1) :=
    fib_succ_sub_goldenRatio_mul_fib (2 * i + 1)
  have e : Φ * fib (2 * i + 1) = (fib (2 * i + 1 + 1) : ℝ) + |Ψ| ^ (2 * i + 1) := by
    rw [abs_psi_pow_odd]
    linarith
  rw [e, Int.fract_natCast_add, Int.fract_eq_self]
  exact ⟨by positivity, pow_lt_one₀ (abs_nonneg _) abs_psi_lt_one (by omega)⟩

theorem bracket (n : ℕ) (hn : 0 < n) : ∃ i, fib (2 * i + 1) ≤ n ∧ n < fib (2 * i + 3) := by
  have hex : ∃ i, n < fib (2 * i + 3) :=
    ⟨n, lt_of_lt_of_le (lt_fib n) (fib_mono (by omega))⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · have h1 : fib (2 * 0 + 1) = 1 := by norm_num
    rw [h0, h1]
    exact hn
  · have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    rw [not_lt] at hmin
    have e : 2 * (Nat.find hex - 1) + 3 = 2 * Nat.find hex + 1 := by omega
    rwa [e] at hmin

/-- **A395009.** For `n ≥ 1`: no `k` with `0 < k < n` has `{Φ k} < {Φ n}` if and only if `n`
is a Fibonacci number with odd index. -/
theorem zeros (n : ℕ) (hn : 0 < n) :
    (∀ k : ℕ, 0 < k → k < n → ¬ Int.fract (Φ * k) < Int.fract (Φ * n)) ↔
      ∃ i, n = fib (2 * i + 1) := by
  constructor
  · intro hZ
    obtain ⟨i, hlo, hhi⟩ := bracket n hn
    refine ⟨i, ?_⟩
    by_contra hne
    have hlt : fib (2 * i + 1) < n := lt_of_le_of_ne hlo (Ne.symm hne)
    have hF0 : 0 < fib (2 * i + 1) := fib_pos.mpr (by omega)
    have h1 := hZ _ hF0 hlt
    rw [fract_fib, not_lt] at h1
    have hsplit : fib (2 * i + 1 + 2) = fib (2 * i + 1) + fib (2 * i + 1 + 1) := fib_add_two
    have hhi' : n < fib (2 * i + 1 + 2) := hhi
    have hd0 : (0 : ℤ) < (n : ℤ) - fib (2 * i + 1) := by omega
    have hd1 : (n : ℤ) - fib (2 * i + 1) < fib (2 * i + 1 + 1) := by omega
    have hb := best (2 * i + 1) ((n : ℤ) - fib (2 * i + 1))
      (⌊Φ * (n : ℝ)⌋ - fib (2 * i + 1 + 1)) hd0 hd1
    have e1 : (fib (2 * i + 1 + 1) : ℝ) - Φ * fib (2 * i + 1) = Ψ ^ (2 * i + 1) :=
      fib_succ_sub_goldenRatio_mul_fib (2 * i + 1)
    have e : (((n : ℤ) - fib (2 * i + 1) : ℤ) : ℝ) * Φ
        - ((⌊Φ * (n : ℝ)⌋ - fib (2 * i + 1 + 1) : ℤ) : ℝ)
        = Int.fract (Φ * n) - |Ψ| ^ (2 * i + 1) := by
      rw [abs_psi_pow_odd, ← Int.self_sub_floor]
      push_cast
      linear_combination e1
    rw [e, abs_of_nonpos (show Int.fract (Φ * (n : ℝ)) - |Ψ| ^ (2 * i + 1) ≤ 0 by linarith)] at hb
    have hpos : 0 < Int.fract (Φ * n) := fract_pos n hn
    linarith
  · rintro ⟨i, rfl⟩ k hk hkn
    rw [fract_fib, not_lt]
    have h := fract_ge (2 * i) k hk hkn
    have h2 : |Ψ| ^ (2 * i + 1) ≤ |Ψ| ^ (2 * i) :=
      pow_le_pow_of_le_one (abs_nonneg _) abs_psi_lt_one.le (by omega)
    linarith

/-- One-sided best approximation: `{Φ d} ≥ |Ψ| ^ (2 i + 1)` for `0 < d < F_{2 i + 3}`. -/
theorem fract_ge_odd (i d : ℕ) (hd : 0 < d) (hd' : d < fib (2 * i + 3)) :
    |Ψ| ^ (2 * i + 1) ≤ Int.fract (Φ * d) := by
  rcases lt_trichotomy d (fib (2 * i + 1)) with h | h | h
  · exact fract_ge (2 * i + 1) d hd (lt_of_lt_of_le h (fib_mono (by omega)))
  · exact le_of_eq (by rw [h, fract_fib])
  · by_contra hcon
    rw [not_le] at hcon
    have hsplit : fib (2 * i + 1 + 2) = fib (2 * i + 1) + fib (2 * i + 1 + 1) := fib_add_two
    have hd'' : d < fib (2 * i + 1 + 2) := hd'
    have hd0 : (0 : ℤ) < (d : ℤ) - fib (2 * i + 1) := by omega
    have hd1 : (d : ℤ) - fib (2 * i + 1) < fib (2 * i + 1 + 1) := by omega
    have hb := best (2 * i + 1) ((d : ℤ) - fib (2 * i + 1))
      (⌊Φ * (d : ℝ)⌋ - fib (2 * i + 1 + 1)) hd0 hd1
    have e1 : (fib (2 * i + 1 + 1) : ℝ) - Φ * fib (2 * i + 1) = Ψ ^ (2 * i + 1) :=
      fib_succ_sub_goldenRatio_mul_fib (2 * i + 1)
    have e : (((d : ℤ) - fib (2 * i + 1) : ℤ) : ℝ) * Φ
        - ((⌊Φ * (d : ℝ)⌋ - fib (2 * i + 1 + 1) : ℤ) : ℝ)
        = Int.fract (Φ * d) - |Ψ| ^ (2 * i + 1) := by
      rw [abs_psi_pow_odd, ← Int.self_sub_floor]
      push_cast
      linear_combination e1
    rw [e, abs_of_nonpos
      (show Int.fract (Φ * (d : ℝ)) - |Ψ| ^ (2 * i + 1) ≤ 0 by linarith)] at hb
    have hpos : 0 < Int.fract (Φ * d) := fract_pos d hd
    linarith

/-- **A395009, the closed form.** Let `n ≥ 1` and let `m = 2 i + 1` be the least odd index
with `|Ψ| ^ m ≤ {Φ n}` (recall `|Ψ| = 1/Φ`).  Then `F_m ≤ n`, the number `k = n - F_m`
satisfies `{Φ k} < {Φ n}`, and no `k` with `n - F_m < k < n` does.  So `a(n) = n - F_m`. -/
theorem formula (n : ℕ) (hn : 0 < n) (i : ℕ)
    (hi : |Ψ| ^ (2 * i + 1) ≤ Int.fract (Φ * n))
    (hmin : ∀ i' < i, Int.fract (Φ * n) < |Ψ| ^ (2 * i' + 1)) :
    fib (2 * i + 1) ≤ n ∧
    Int.fract (Φ * ((n - fib (2 * i + 1) : ℕ) : ℝ)) < Int.fract (Φ * n) ∧
    ∀ k : ℕ, n - fib (2 * i + 1) < k → k < n →
      ¬ Int.fract (Φ * k) < Int.fract (Φ * n) := by
  have hle : fib (2 * i + 1) ≤ n := by
    by_contra hlt
    rw [not_le] at hlt
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have h1 : fib (2 * 0 + 1) = 1 := by norm_num
      rw [h1] at hlt
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hlt' : n < fib (2 * j + 3) := hlt
      have h1 := fract_ge_odd j n hn hlt'
      have h2 := hmin j (by omega)
      linarith
  refine ⟨hle, ?_, ?_⟩
  · have e1 : (fib (2 * i + 1 + 1) : ℝ) - Φ * fib (2 * i + 1) = Ψ ^ (2 * i + 1) :=
      fib_succ_sub_goldenRatio_mul_fib (2 * i + 1)
    have hfr : Int.fract (Φ * ((n - fib (2 * i + 1) : ℕ) : ℝ))
        = Int.fract (Φ * n) - |Ψ| ^ (2 * i + 1) := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, ?_, ⟨⌊Φ * (n : ℝ)⌋ - fib (2 * i + 1 + 1), ?_⟩⟩
      · linarith [Int.fract_lt_one (Φ * (n : ℝ)), pow_pos abs_psi_pos (2 * i + 1)]
      · rw [Nat.cast_sub hle, abs_psi_pow_odd, ← Int.self_sub_floor]
        push_cast
        linear_combination e1
    rw [hfr]
    linarith [pow_pos abs_psi_pos (2 * i + 1)]
  · intro k hk1 hk2 hlt
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have h1 : fib (2 * 0 + 1) = 1 := by norm_num
      rw [h1] at hk1
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hk1' : n - fib (2 * j + 3) < k := hk1
      have hle' : fib (2 * j + 3) ≤ n := hle
      have hd0 : 0 < n - k := by omega
      have hd1 : n - k < fib (2 * j + 3) := by omega
      have h1 := fract_ge_odd j (n - k) hd0 hd1
      have h2 := hmin j (by omega)
      have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk2.le
      rw [hcast] at h1
      have hfr : Int.fract (Φ * (k : ℝ))
          = Int.fract (Φ * n) - Int.fract (Φ * ((n : ℝ) - k)) + 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith [Int.fract_lt_one (Φ * ((n : ℝ) - k)),
            Int.fract_nonneg (Φ * (n : ℝ))], by linarith,
          ⟨⌊Φ * (n : ℝ)⌋ - ⌊Φ * ((n : ℝ) - k)⌋ - 1, ?_⟩⟩
        rw [← Int.self_sub_floor, ← Int.self_sub_floor]
        push_cast
        ring
      rw [hfr] at hlt
      linarith [Int.fract_lt_one (Φ * ((n : ℝ) - k))]

end A395009

#print axioms A395009.zeros
#print axioms A395009.formula
