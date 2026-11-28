/-
OEIS A399155: subtracting the smallest or the largest prime factor until 0 is reached
(research/OEIS-B2/fav-5.2/PROOFS.md, Theorem 3). `stepsS n` = f(n), `stepsL n` = g(n),
a(n) = f(n) − g(n). Main results:
  `nonneg`       : g(n) ≤ f(n) for n ≥ 2 (the conjecture of the entry; Fav 5.2);
  `zeros`        : g(n) = f(n) ↔ n prime or n = 4;
  `bound`        : 5g(n) ≤ 2n + 2;
  `a_lower`, `even_bound` : n + 6 ≤ 10a(n) + 5·minFac(n), and n ≤ 10a(n) + 4 for even n;
  `level_bound`  : a(n) = k ≥ 1 forces n ≤ 60k + 25;
  `finite_level` : each positive value is attained only finitely often.
NOT formalized: the explicit list of n with a(n) = k for k ≤ 10 (a finite computation).
Contains Fav 5.2's A399155.lean.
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


/-! ## Theorem 3 (1)–(3): the zeros, the bound 5g ≤ 2n + 2, finiteness of the levels -/

theorem stepsL_zero : stepsL 0 = 0 := by
  rw [stepsL]; simp

theorem stepsL_succ {n : ℕ} (h : 2 ≤ n) : stepsL n = 1 + stepsL (n - gpf n) := by
  rw [stepsL]; simp [h]

theorem le_gpf {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hd : q ∣ n) : q ≤ gpf n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hq, hd, hn⟩)

theorem odd_factor {q : ℕ} (hq : ¬ 2 ∣ q) (h3 : 3 ≤ q) : ∃ p, p.Prime ∧ p ∣ q ∧ 3 ≤ p := by
  refine ⟨q.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd q, ?_⟩
  have hp := (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
  by_contra hc
  have h2 : q.minFac = 2 := by omega
  exact hq (h2 ▸ Nat.minFac_dvd q)

theorem gpf_prime {n : ℕ} (hn : n.Prime) : gpf n = n := by
  obtain ⟨hp, hd⟩ := gpf_spec hn.two_le
  rcases hn.eq_one_or_self_of_dvd _ hd with h | h
  · exact absurd h hp.one_lt.ne'
  · exact h

/-- If 2 is the largest prime factor of n ≥ 3, then 4 ∣ n (n is a power of 2). -/
theorem four_dvd {n : ℕ} (hn : 3 ≤ n) (hg : gpf n = 2) : 4 ∣ n := by
  have h2 : 2 ∣ n := hg ▸ (gpf_spec (by omega)).2
  obtain ⟨m, rfl⟩ := h2
  by_cases hm : 2 ∣ m
  · obtain ⟨c, rfl⟩ := hm; exact ⟨c, by ring⟩
  · obtain ⟨p, hp, hpd, hp3⟩ := odd_factor hm (by omega)
    have := le_gpf (by omega) hp (Dvd.dvd.mul_left hpd 2)
    omega

/-- One step of a tight run (every step subtracts exactly 2). -/
theorem tight_step {m : ℕ} (hm : 2 ≤ m) (h : 2 * stepsL m = m) :
    gpf m = 2 ∧ 2 * stepsL (m - 2) = m - 2 := by
  have hs := stepsL_succ hm
  have hle := stepsL_le (m - gpf m)
  have hr2 := (gpf_spec hm).1.two_le
  have hrle := Nat.le_of_dvd (by omega) (gpf_spec hm).2
  have hr : gpf m = 2 := by omega
  refine ⟨hr, ?_⟩
  rw [hr] at hs
  omega

theorem tight {m : ℕ} (h : 2 * stepsL m = m) : m = 0 ∨ m = 2 ∨ m = 4 := by
  by_contra hc
  push_neg at hc
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hr, h1⟩ := tight_step hm2 h
  have h2m : 2 ∣ m := hr ▸ (gpf_spec hm2).2
  have hm6 : 6 ≤ m := by omega
  obtain ⟨hr', -⟩ := tight_step (show 2 ≤ m - 2 by omega) h1
  have d1 := four_dvd (by omega) hr
  have d2 := four_dvd (show 3 ≤ m - 2 by omega) hr'
  omega

/-- **Theorem 3 (1)**: a(n) = 0 exactly for n prime and n = 4. -/
theorem zeros (n : ℕ) (h : 2 ≤ n) : stepsL n = stepsS n ↔ n.Prime ∨ n = 4 := by
  constructor
  · intro he
    have h1 := stepsS_eq n h
    have hL := stepsL_succ h
    have hle := stepsL_le (n - gpf n)
    have hp := minFac_le_gpf h
    have hr := Nat.le_of_dvd (by omega) (gpf_spec h).2
    have hrp : gpf n = n.minFac := by omega
    have ht : 2 * stepsL (n - gpf n) = n - gpf n := by omega
    have hpd := Nat.minFac_dvd n
    have hpp := Nat.minFac_prime (show n ≠ 1 by omega)
    rcases tight ht with h0 | h0 | h0
    · left
      have : n = gpf n := by omega
      rw [this]
      exact (gpf_spec h).1
    · right
      have hd2 : n.minFac ∣ 2 := by
        have h' := Nat.dvd_sub hpd (dvd_refl n.minFac)
        rwa [show n - n.minFac = 2 by omega] at h'
      have := Nat.le_of_dvd (by norm_num) hd2
      have := hpp.two_le
      omega
    · exfalso
      have hd4 : n.minFac ∣ 4 := by
        have h' := Nat.dvd_sub hpd (dvd_refl n.minFac)
        rwa [show n - n.minFac = 4 by omega] at h'
      have hle4 := Nat.le_of_dvd (by norm_num) hd4
      have h2le := hpp.two_le
      have hp2 : n.minFac = 2 := by
        interval_cases hq : n.minFac
        · rfl
        · norm_num at hd4
        · exact absurd hpp (by norm_num)
      have hn6 : n = 6 := by omega
      have h3 := le_gpf (by omega) Nat.prime_three (show 3 ∣ n by rw [hn6]; norm_num)
      omega
  · rintro (hpr | rfl)
    · have e1 : stepsL n = 1 := by
        rw [stepsL_succ h, gpf_prime hpr, Nat.sub_self, stepsL_zero]
      have e2 : stepsS n = 1 := by
        have := stepsS_eq n h
        rw [hpr.minFac_eq, Nat.sub_self] at this
        omega
      rw [e1, e2]
    · have g4 : gpf 4 = 2 := by
        obtain ⟨hp, hd⟩ := gpf_spec (show 2 ≤ 4 by norm_num)
        have hle := Nat.le_of_dvd (by norm_num) hd
        have h2 := hp.two_le
        interval_cases hq : gpf 4
        · rfl
        · norm_num at hd
        · exact absurd hp (by norm_num)
      have e1 : stepsL 4 = 2 := by
        rw [stepsL_succ (by norm_num), g4, show 4 - 2 = 2 from rfl,
          stepsL_succ (by norm_num), gpf_prime Nat.prime_two, Nat.sub_self, stepsL_zero]
      have e2 : stepsS 4 = 2 := by
        have := stepsS_eq 4 (by norm_num)
        rw [(Nat.minFac_eq_two_iff 4).mpr (by norm_num)] at this
        omega
      rw [e1, e2]

/-- **Theorem 3 (2)**: 5g(n) ≤ 2n + 2. -/
theorem bound (n : ℕ) : 5 * stepsL n ≤ 2 * n + 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases h : 2 ≤ n
  · have hs := stepsL_succ h
    have hr2 := (gpf_spec h).1.two_le
    have hrle := Nat.le_of_dvd (by omega) (gpf_spec h).2
    by_cases h3 : 3 ≤ gpf n
    · have := ih (n - gpf n) (by omega)
      omega
    · have hr : gpf n = 2 := by omega
      rw [hr] at hs
      by_cases hn4 : n ≤ 4
      · have h2d : 2 ∣ n := hr ▸ (gpf_spec h).2
        have hcase : n = 2 ∨ n = 4 := by omega
        rcases hcase with rfl | rfl
        · rw [hs, show 2 - 2 = 0 from rfl, stepsL_zero]; norm_num
        · rw [hs, show 4 - 2 = 2 from rfl, stepsL_succ (by norm_num), gpf_prime Nat.prime_two,
            Nat.sub_self, stepsL_zero]
      · have d4 := four_dvd (by omega) hr
        set m := n - 2 with hm
        have hm2 : ¬ 2 ∣ m / 2 := by omega
        obtain ⟨q, hq, hqd, hq3⟩ := odd_factor hm2 (by omega)
        have hqm : q ∣ m := hqd.trans (Nat.div_dvd_of_dvd (by omega))
        have hg3 := le_gpf (by omega) hq hqm
        have hsm := stepsL_succ (show 2 ≤ m by omega)
        have hrm := Nat.le_of_dvd (by omega) (gpf_spec (show 2 ≤ m by omega)).2
        have := ih (m - gpf m) (by omega)
        omega
  · have : stepsL n = 0 := by rw [stepsL]; simp [h]
    omega

/-- a(n) ≥ (n − 5p + 6)/10 with p the smallest prime factor; for even n, a(n) ≥ (n − 4)/10. -/
theorem a_lower (n : ℕ) (h : 2 ≤ n) : n + 6 ≤ 10 * (stepsS n - stepsL n) + 5 * n.minFac := by
  have h1 := stepsS_eq n h
  have h2 := bound n
  have h3 := nonneg n h
  have h4 := Nat.minFac_le (show 0 < n by omega)
  omega

theorem even_bound (n : ℕ) (h : 2 ≤ n) (he : 2 ∣ n) : n ≤ 10 * (stepsS n - stepsL n) + 4 := by
  have := a_lower n h
  rw [(Nat.minFac_eq_two_iff n).mpr he] at this
  omega

/-- a(n) = k ≥ 1 forces n ≤ 60k + 25. -/
theorem level_bound (n k : ℕ) (h : 2 ≤ n) (hk : 1 ≤ k) (ha : stepsS n = stepsL n + k) :
    n ≤ 60 * k + 25 := by
  have hlow := a_lower n h
  rw [ha, Nat.add_sub_cancel_left] at hlow
  have hnp : ¬ n.Prime := by
    intro hp
    have := (zeros n h).mpr (Or.inl hp)
    omega
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
  rw [pow_two] at hsq
  by_contra hc
  push_neg at hc
  have hp14 : 14 ≤ n.minFac := by omega
  have hm := Nat.mul_le_mul_right n.minFac hp14
  omega

/-- **Theorem 3 (3)**: every positive value of a(n) is attained only finitely often. -/
theorem finite_level (k : ℕ) (hk : 1 ≤ k) :
    {n : ℕ | 2 ≤ n ∧ stepsS n = stepsL n + k}.Finite :=
  (Set.finite_Iic (60 * k + 25)).subset fun n hn => level_bound n k hn.1 hk hn.2

end A399155

#print axioms A399155.nonneg
#print axioms A399155.zeros
#print axioms A399155.bound
#print axioms A399155.level_bound
#print axioms A399155.finite_level
