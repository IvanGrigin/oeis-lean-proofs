/-
OEIS A399155: subtracting the smallest or the largest prime factor until 0 is reached.
`stepsS n` and `stepsL n` count the steps; the conjecture of the entry is `stepsL n ≤ stepsS n`.
-/
import Mathlib

namespace A399155

/-- The largest prime factor of `n` (and `0` for `n ≤ 1`). -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

theorem gpf_spec {n : ℕ} (hn : 2 ≤ n) : (gpf n).Prime ∧ gpf n ∣ n := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne id
  have h := Nat.mem_primeFactors.mp hp
  unfold gpf
  rw [hpe]
  exact ⟨h.1, h.2.1⟩

theorem minFac_le_gpf {n : ℕ} (hn : 2 ≤ n) : n.minFac ≤ gpf n := by
  have hmem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
  exact Finset.le_sup (f := id) hmem

/-- Number of steps to reach `0` from `n ≥ 2` when the largest prime factor is subtracted. -/
def stepsL (n : ℕ) : ℕ :=
  if h : 2 ≤ n then 1 + stepsL (n - gpf n) else 0
termination_by n
decreasing_by
  have := (gpf_spec h).1.pos
  omega

/-- Number of steps to reach `0` from `n ≥ 2` when the smallest prime factor is subtracted. -/
def stepsS (n : ℕ) : ℕ :=
  if h : 2 ≤ n then 1 + stepsS (n - n.minFac) else 0
termination_by n
decreasing_by
  have := Nat.minFac_pos n
  omega

/-- The value `1` is never reached, so both processes really end at `0`. -/
theorem sub_ne_one {n p : ℕ} (hp : 2 ≤ p) (hd : p ∣ n) : n - p ≠ 1 := by
  intro h
  obtain ⟨c, rfl⟩ := hd
  have h1 : p ∣ p * c - p := Nat.dvd_sub (Dvd.intro c rfl) (dvd_refl p)
  rw [h] at h1
  have := Nat.le_of_dvd Nat.one_pos h1
  omega

/-- Every step of the second process subtracts at least `2`. -/
theorem stepsL_le (n : ℕ) : 2 * stepsL n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [stepsL]
    split_ifs with h
    · obtain ⟨hp, hd⟩ := gpf_spec h
      have h2 := hp.two_le
      have hle := Nat.le_of_dvd (by omega) hd
      have := ih (n - gpf n) (by omega)
      omega
    · omega

theorem stepsL_bound {n : ℕ} (h : 2 ≤ n) : 2 * stepsL n ≤ n - gpf n + 2 := by
  rw [stepsL]
  simp only [h, ↓reduceDIte]
  have := stepsL_le (n - gpf n)
  omega

theorem stepsS_zero : stepsS 0 = 0 := by
  rw [stepsS]; simp

/-- `f(n) = n/2` for even `n` and `f(n) = 1 + (n - p)/2` for odd `n`, in one formula. -/
theorem stepsS_eq (n : ℕ) (h : 2 ≤ n) : 2 * stepsS n = n - n.minFac + 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [stepsS]
    simp only [h, ↓reduceDIte]
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.minFac_dvd n
    have hle := Nat.le_of_dvd (by omega) hd
    have h2 := hp.two_le
    have heven : 2 ∣ n - n.minFac := by
      rcases Nat.even_or_odd n with he | ho
      · have hm : n.minFac = 2 := (Nat.minFac_eq_two_iff n).mpr he.two_dvd
        rw [hm]
        obtain ⟨c, hc⟩ := he
        exact ⟨c - 1, by omega⟩
      · have hodd : Odd n.minFac := Odd.of_dvd_nat ho hd
        obtain ⟨a, ha⟩ := ho
        obtain ⟨b, hb⟩ := hodd
        exact ⟨a - b, by omega⟩
    rcases Nat.eq_zero_or_pos (n - n.minFac) with h0 | hpos
    · rw [h0, stepsS_zero]
    · have hr2 : 2 ≤ n - n.minFac := by
        obtain ⟨c, hc⟩ := heven
        omega
      have ihr := ih (n - n.minFac) (by omega) hr2
      have hmf : (n - n.minFac).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr heven
      rw [hmf] at ihr
      omega

/-- **A399155, the conjecture of the entry**: `a(n) = f(n) - g(n) ≥ 0`. -/
theorem nonneg (n : ℕ) (h : 2 ≤ n) : stepsL n ≤ stepsS n := by
  have h1 := stepsL_bound h
  have h2 := stepsS_eq n h
  have h3 := minFac_le_gpf h
  have h4 := Nat.le_of_dvd (by omega) (gpf_spec h).2
  omega

end A399155

#print axioms A399155.nonneg
