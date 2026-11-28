import Mathlib

/-!
# OEIS A400974 in the width model: a(n) = A001511(n) · A384230(n)

Main theorem `A400974W.main`: for every `n ≥ 1`,

  `a400974 n = (n.factorization 2 + 1) * a384230 n`,

and `n.factorization 2 + 1` is A001511(n) (exponent of 2 in `n`, plus 1).  This is the full
argument of `../PROOF.md` (Lemmas 1–5) in Lean.

## Definitions (and what was chosen)

* **2-dense sublists / A400974.**  A *cut* (`Cut n e e'`) is a pair of consecutive divisors
  `e < e'` of `n` with `e' > 2 e`; this is exactly where `Split[Divisors[n], #2 <= 2 # &]`
  starts a new sublist.  For a divisor `d`, `below n d` / `above n d` are the cuts ending at or
  before `d` / starting at or after `d`; every cut is one of the two.  The sublist of `d` is
  preceded by `#below` sublists and followed by `#above` sublists, so the *central* sublist
  (equally many before and after) is `central n = {d ∣ n : #below n d = #above n d}`, which is
  empty exactly when the number of sublists is even.  `a400974 n = #(central n)`.
  (Chosen: the central sublist is defined through cuts, not as an explicit list.)
* **Definition W / A384230.**  `rr n` = largest `r` with `r(r+1) ≤ 2n` (A003056);
  `T n k` = A237048 (`k` odd and `k ∣ n`, or `k` even and `k ∣ n - k/2`);
  `w n k = Σ_{j ≤ k} (-1)^(j+1) T n j` (A249223); `ucell n p` = row `n` of A262045
  (`w p` for `p ≤ r`, `w (2r+1-p)` for `r < p ≤ 2r`).  The central part exists iff
  `w r > 0`; it occupies positions `[a, 2r+1-a]` with `a = astart n` the least `k ≥ 1` such that
  all widths on `[k, r]` are positive.  `a384230 n` = sum over layers `j ≥ 1` (up to the
  largest width) of the number of maximal runs of positions `p` of the central part with
  `ucell n p ≥ j`; **each run is counted by its first position** (`p = a` or
  `ucell n (p-1) < j`).  (Chosen: runs counted by their first elements; this is the standard
  bijection run ↦ first element, not proved separately in the file.)

## Not formalized here
* The geometric bridge of `PROOF.md` (cells between Dyck paths, G(i)–G(iii)): A384230 is used
  in Hoft's width model only, as in `PROOF.md`.
-/

namespace A400974W

open Finset

/-! ## A003056 and the widths -/

/-- `rr n` is the largest `r` with `r (r+1)/2 ≤ n` (A003056). -/
def rr (n : ℕ) : ℕ := Nat.findGreatest (fun r => r * (r + 1) ≤ 2 * n) n

theorem rr_spec (n : ℕ) : rr n * (rr n + 1) ≤ 2 * n :=
  Nat.findGreatest_spec (P := fun r => r * (r + 1) ≤ 2 * n) (Nat.zero_le n) (by simp)

theorem rr_lt (n : ℕ) : 2 * n < (rr n + 1) * (rr n + 2) := by
  by_contra h
  push_neg at h
  by_cases hn : rr n + 1 ≤ n
  · apply Nat.findGreatest_is_greatest (P := fun r => r * (r + 1) ≤ 2 * n) (Nat.lt_succ_self _) hn
    show (rr n + 1) * (rr n + 1 + 1) ≤ 2 * n
    calc (rr n + 1) * (rr n + 1 + 1) = (rr n + 1) * (rr n + 2) := by ring
      _ ≤ 2 * n := h
  · have : rr n = n := le_antisymm (Nat.findGreatest_le n) (by omega)
    rw [this] at h; nlinarith

theorem rr_le (n : ℕ) : rr n ≤ n := Nat.findGreatest_le n

/-- A237048: `T n k = 1` iff (`k` odd and `k ∣ n`) or (`k` even and `k ∣ n - k/2`). -/
def T (n k : ℕ) : ℕ :=
  if k % 2 = 1 then (if k ∣ n then 1 else 0) else (if k ∣ n - k / 2 then 1 else 0)

/-- A249223: `w n k = Σ_{j ≤ k} (-1)^(j+1) T n j`. -/
def w (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => w n k + (if (k + 1) % 2 = 1 then (T n (k + 1) : ℤ) else -(T n (k + 1) : ℤ))

/-- Number of divisors of `n` in `(k/2, k]`. -/
def f (n k : ℕ) : ℕ := (n.divisors.filter (fun d => k < 2 * d ∧ d ≤ k)).card

theorem f_succ (n k : ℕ) (hn : n ≠ 0) :
    (f n (k + 1) : ℤ) = f n k + (if k + 1 ∣ n then 1 else 0)
      - (if (k + 1) % 2 = 0 ∧ (k + 1) / 2 ∣ n then 1 else 0) := by
  simp only [f, card_filter]
  push_cast
  have h1 : ∀ d ∈ n.divisors, (if k + 1 < 2 * d ∧ d ≤ k + 1 then (1 : ℤ) else 0)
      = (if k < 2 * d ∧ d ≤ k then 1 else 0) + (if d = k + 1 then 1 else 0)
        - (if d = (k + 1) / 2 then (if (k + 1) % 2 = 0 then 1 else 0) else 0) := by
    intro d _
    split_ifs <;> omega
  rw [sum_congr rfl h1, sum_sub_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp only [Nat.mem_divisors, hn, and_true, ne_eq, not_false_eq_true]
  split_ifs <;> omega

/-- `k` even, `k/2 ≤ n`: `T n k = 1` iff `k/2 ∣ n` and `¬ k ∣ n`. -/
theorem T_even (n k : ℕ) (hk : k % 2 = 0) (hk0 : 0 < k) (hkn : k / 2 ≤ n) :
    (T n k = 1) ↔ (k / 2 ∣ n ∧ ¬ k ∣ n) := by
  obtain ⟨h, rfl⟩ : ∃ h, k = 2 * h := ⟨k / 2, by omega⟩
  have hh : 0 < h := by omega
  have h2 : 2 * h / 2 = h := by omega
  rw [h2] at hkn ⊢
  have hT : T n (2 * h) = if 2 * h ∣ n - h then 1 else 0 := by
    simp only [T]; rw [if_neg (by omega), h2]
  rw [hT]
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 2 * h ∧ n = 2 * h * q + s :=
    ⟨n / (2 * h), n % (2 * h), Nat.mod_lt _ (by omega), (Nat.div_add_mod n (2 * h)).symm⟩
  have dk : 2 * h ∣ 2 * h * q + s ↔ s = 0 := by
    rw [Nat.dvd_add_right (dvd_mul_right _ _)]
    constructor
    · intro hd; exact Nat.eq_zero_of_dvd_of_lt hd hs
    · rintro rfl; exact dvd_zero _
  have dh : h ∣ 2 * h * q + s ↔ (s = 0 ∨ s = h) := by
    rw [Nat.dvd_add_right (Dvd.intro (2 * q) (by ring))]
    constructor
    · rintro ⟨c, rfl⟩
      have : c < 2 := by nlinarith
      interval_cases c <;> simp
    · rintro (rfl | rfl)
      · exact dvd_zero _
      · exact dvd_refl _
  have dm : 2 * h ∣ 2 * h * q + s - h ↔ s = h := by
    by_cases hsh : h ≤ s
    · have : 2 * h * q + s - h = 2 * h * q + (s - h) := by omega
      rw [this, Nat.dvd_add_right (dvd_mul_right _ _)]
      constructor
      · intro hd; have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
      · intro e; rw [show s - h = 0 by omega]; exact dvd_zero _
    · have hq : 1 ≤ q := by
        by_contra hq; push_neg at hq; interval_cases q; omega
      have : 2 * h * q + s - h = 2 * h * (q - 1) + (h + s) := by
        have : 2 * h * q = 2 * h * (q - 1) + 2 * h := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      rw [this, Nat.dvd_add_right (dvd_mul_right _ _)]
      constructor
      · intro hd; have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
      · intro e; omega
  rw [dk, dh]
  by_cases hc : 2 * h ∣ 2 * h * q + s - h
  · rw [if_pos hc]
    have := dm.mp hc
    exact ⟨fun _ => ⟨Or.inr this, by omega⟩, fun _ => rfl⟩
  · rw [if_neg hc]
    refine ⟨fun h0 => absurd h0 (by norm_num), fun ⟨h1, h2⟩ => absurd (dm.mpr (by omega)) hc⟩

/-- **Lemma 2(c).** `w n k = #{d ∣ n : k/2 < d ≤ k}` for `k ≤ n`. -/
theorem w_eq_f (n : ℕ) (hn : n ≠ 0) : ∀ k, k ≤ n → w n k = f n k := by
  intro k
  induction k with
  | zero =>
    intro _
    show (0 : ℤ) = ((n.divisors.filter (fun d => 0 < 2 * d ∧ d ≤ 0)).card : ℤ)
    rw [filter_false_of_mem (by intro d _ h; omega)]
    simp
  | succ k ih =>
    intro hk
    rw [w, ih (by omega), f_succ n k hn]
    by_cases hodd : (k + 1) % 2 = 1
    · rw [if_pos hodd]
      simp only [T, if_pos hodd]
      split_ifs <;> push_cast <;> omega
    · rw [if_neg hodd]
      have hTe := T_even n (k + 1) (by omega) (by omega) (by omega)
      have hdvd : k + 1 ∣ n → (k + 1) / 2 ∣ n := fun h =>
        Nat.dvd_trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ k + 1)) h
      have hT01 : T n (k + 1) = 0 ∨ T n (k + 1) = 1 := by
        simp only [T]; split_ifs <;> simp
      by_cases h1 : k + 1 ∣ n <;> by_cases h2 : (k + 1) / 2 ∣ n <;>
        simp only [h1, h2, if_true, if_false, and_true, and_false] <;>
        rcases hT01 with h0 | h0 <;> rw [h0] at hTe ⊢ <;> simp at hTe <;> push_cast <;> omega

/-! ## Cuts of the divisor list -/

/-- `e < e'` are consecutive divisors of `n` with `e' > 2 e` (`Split` starts a new sublist). -/
def Cut (n e e' : ℕ) : Prop :=
  e ∣ n ∧ e' ∣ n ∧ e < e' ∧ (∀ g, g ∣ n → ¬ (e < g ∧ g < e')) ∧ 2 * e < e'

/-- **Gaps.** For `1 ≤ k`, `f n k = 0` iff `k` lies in `[2e, e')` for a cut `(e, e')`. -/
theorem f_eq_zero_iff (n k : ℕ) (hn : n ≠ 0) (hk : 1 ≤ k) (hkn' : k ≤ n) :
    f n k = 0 ↔ ∃ e e', Cut n e e' ∧ 2 * e ≤ k ∧ k < e' := by
  constructor
  · intro hf
    have hf' : ∀ d, d ∣ n → ¬ (k < 2 * d ∧ d ≤ k) := by
      intro d hd hdk
      have : d ∈ n.divisors.filter (fun d => k < 2 * d ∧ d ≤ k) := by
        simp [Nat.mem_divisors, hd, hn, hdk]
      rw [f, card_eq_zero] at hf; rw [hf] at this; simp at this
    have hkn : k < n := by
      by_contra h; push_neg at h
      exact hf' n (dvd_refl n) ⟨by omega, h⟩
    classical
    set e := Nat.findGreatest (fun d => d ∣ n) k
    have he : e ∣ n := Nat.findGreatest_spec (P := fun d => d ∣ n) hk (one_dvd n)
    have hek : e ≤ k := Nat.findGreatest_le k
    have hex : ∃ d, k < d ∧ d ∣ n := ⟨n, hkn, dvd_refl n⟩
    set e' := Nat.find hex
    have he' : k < e' ∧ e' ∣ n := Nat.find_spec hex
    have h2e : 2 * e ≤ k := by
      by_contra h; push_neg at h; exact hf' e he ⟨h, hek⟩
    refine ⟨e, e', ⟨he, he'.2, by omega, ?_, by omega⟩, h2e, he'.1⟩
    rintro g hg ⟨hg1, hg2⟩
    by_cases hgk : g ≤ k
    · exact Nat.findGreatest_is_greatest (P := fun d => d ∣ n) hg1 hgk hg
    · exact Nat.find_min hex hg2 ⟨by omega, hg⟩
  · rintro ⟨e, e', ⟨_, _, _, hcons, hcut⟩, h1, h2⟩
    rw [f, card_eq_zero, filter_eq_empty_iff]
    intro d hd hdk
    rw [Nat.mem_divisors] at hd
    exact hcons d hd.1 ⟨by omega, by omega⟩

/-- **Mirror.** `(e, e') ↦ (n/e', n/e)` maps cuts to cuts. -/
theorem cut_mirror (n e e' : ℕ) (hn : n ≠ 0) (h : Cut n e e') : Cut n (n / e') (n / e) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hlt, hcons, hcut⟩ := h
  have he0 : 0 < e := by rcases Nat.eq_zero_or_pos e with h | h; · subst h; simp at hx; omega
                         · exact h
  have he'0 : 0 < e' := by omega
  have hxv : n / e = x := by rw [hx]; exact Nat.mul_div_cancel_left x he0
  have hyv : n / e' = y := by rw [hy]; exact Nat.mul_div_cancel_left y he'0
  rw [hxv, hyv]
  have hx0 : 0 < x := by rcases Nat.eq_zero_or_pos x with h | h; · subst h; simp at hx; omega
                         · exact h
  have hyx : y < x := by nlinarith
  refine ⟨⟨e', by rw [hy]; ring⟩, ⟨e, by rw [hx]; ring⟩, hyx, ?_, by nlinarith⟩
  rintro g ⟨h', hg⟩ ⟨hg1, hg2⟩
  have hg0 : 0 < g := by omega
  have hh0 : 0 < h' := by rcases Nat.eq_zero_or_pos h' with h | h; · subst h; simp at hg; omega
                          · exact h
  apply hcons h' ⟨g, by rw [hg]; ring⟩
  constructor <;> nlinarith

/-! ## The central sublist -/

open Classical in
/-- All cuts of the divisor list of `n`. -/
noncomputable def cuts (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter (fun c => Cut n c.1 c.2)

open Classical in
/-- Cuts lying below the divisor `d` (they end at or before `d`). -/
noncomputable def below (n d : ℕ) : Finset (ℕ × ℕ) := (cuts n).filter (fun c => c.2 ≤ d)

open Classical in
/-- Cuts lying above the divisor `d`. -/
noncomputable def above (n d : ℕ) : Finset (ℕ × ℕ) := (cuts n).filter (fun c => d ≤ c.1)

open Classical in
/-- The central 2-dense sublist: the divisors with as many cuts below as above, i.e. the
sublist with as many sublists before it as after it.  It is empty iff the number of
sublists is even. -/
noncomputable def central (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => (below n d).card = (above n d).card)

/-- **A400974(n)**: number of terms of the central 2-dense sublist (0 if there is none). -/
noncomputable def a400974 (n : ℕ) : ℕ := (central n).card

theorem mem_cuts {n : ℕ} (hn : n ≠ 0) (c : ℕ × ℕ) : c ∈ cuts n ↔ Cut n c.1 c.2 := by
  unfold cuts
  simp only [mem_filter, mem_product, Nat.mem_divisors]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨⟨h.1, hn⟩, ⟨h.2.1, hn⟩⟩, h⟩

theorem pos_of_dvd {n x : ℕ} (hn : n ≠ 0) (h : x ∣ n) : 0 < x :=
  Nat.pos_of_ne_zero (by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd h))

theorem div_le_div_iff' {n x y : ℕ} (hn : n ≠ 0) (hx : x ∣ n) (hy : y ∣ n) :
    x ≤ y ↔ n / y ≤ n / x := by
  obtain ⟨X, hX⟩ := hx; obtain ⟨Y, hY⟩ := hy
  have hx0 : 0 < x := pos_of_dvd hn ⟨X, hX⟩
  have hy0 : 0 < y := pos_of_dvd hn ⟨Y, hY⟩
  have e1 : n / x = X := by rw [hX]; exact Nat.mul_div_cancel_left X hx0
  have e2 : n / y = Y := by rw [hY]; exact Nat.mul_div_cancel_left Y hy0
  rw [e1, e2]
  have hX0 : 0 < X := pos_of_dvd hn ⟨x, by rw [hX]; ring⟩
  have hY0 : 0 < Y := pos_of_dvd hn ⟨y, by rw [hY]; ring⟩
  constructor
  · intro h; by_contra h'; push_neg at h'; nlinarith
  · intro h; by_contra h'; push_neg at h'; nlinarith

theorem card_below_eq {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    (below n d).card = (above n (n / d)).card := by
  apply card_nbij' (fun c => (n / c.2, n / c.1)) (fun c => (n / c.2, n / c.1))
  · rintro ⟨e, e'⟩ hc
    simp only [below, above, coe_filter, mem_coe, mem_filter, Set.mem_setOf_eq, mem_cuts hn] at hc ⊢
    refine ⟨cut_mirror n e e' hn hc.1, ?_⟩
    exact (div_le_div_iff' hn hc.1.2.1 hd).mp hc.2
  · rintro ⟨e, e'⟩ hc
    simp only [below, above, coe_filter, mem_coe, mem_filter, Set.mem_setOf_eq, mem_cuts hn] at hc ⊢
    refine ⟨cut_mirror n e e' hn hc.1, ?_⟩
    have hdd : n / d ∣ n := Nat.div_dvd_of_dvd hd
    have := (div_le_div_iff' hn hdd hc.1.1).mp hc.2
    rwa [Nat.div_div_self hd hn] at this
  · rintro ⟨e, e'⟩ hc
    simp only [below, coe_filter, mem_coe, mem_filter, Set.mem_setOf_eq, mem_cuts hn] at hc
    simp only [Prod.mk.injEq]
    exact ⟨Nat.div_div_self hc.1.1 hn, Nat.div_div_self hc.1.2.1 hn⟩
  · rintro ⟨e, e'⟩ hc
    simp only [above, coe_filter, mem_coe, mem_filter, Set.mem_setOf_eq, mem_cuts hn] at hc
    simp only [Prod.mk.injEq]
    exact ⟨Nat.div_div_self hc.1.1 hn, Nat.div_div_self hc.1.2.1 hn⟩

theorem card_above_eq {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    (above n d).card = (below n (n / d)).card := by
  have := card_below_eq hn (Nat.div_dvd_of_dvd hd)
  rw [Nat.div_div_self hd hn] at this
  exact this.symm

theorem central_mirror {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    d ∈ central n ↔ n / d ∈ central n := by
  simp only [central, mem_filter, Nat.mem_divisors]
  rw [card_below_eq hn hd, card_above_eq hn hd]
  constructor
  · rintro ⟨_, h⟩; exact ⟨⟨Nat.div_dvd_of_dvd hd, hn⟩, h.symm⟩
  · rintro ⟨_, h⟩; exact ⟨⟨hd, hn⟩, h.symm⟩

/-- No cut separates `x` from `2 x`. -/
theorem central_double {n x : ℕ} (hn : n ≠ 0) (h2 : 2 * x ∣ n) :
    x ∈ central n ↔ 2 * x ∈ central n := by
  have hx : x ∣ n := Nat.dvd_trans (Dvd.intro_left 2 rfl) h2
  have hb : below n x = below n (2 * x) := by
    apply filter_congr
    rintro ⟨e, e'⟩ hc
    rw [mem_cuts hn] at hc
    obtain ⟨he, he', hlt, hcons, hcut⟩ := hc
    constructor
    · intro h; dsimp only at h ⊢; omega
    · intro h; dsimp only at h ⊢
      by_contra h'
      have hex : x ≤ e := by
        by_contra h''; exact hcons x hx ⟨by omega, by omega⟩
      omega
  have ha : above n x = above n (2 * x) := by
    apply filter_congr
    rintro ⟨e, e'⟩ hc
    rw [mem_cuts hn] at hc
    obtain ⟨he, he', hlt, hcons, hcut⟩ := hc
    constructor
    · intro h; dsimp only at h ⊢
      by_contra h'
      have : e' ≤ 2 * x := by
        by_contra h''; exact hcons (2 * x) h2 ⟨by omega, by omega⟩
      omega
    · intro h; dsimp only at h ⊢; omega
  simp only [central, mem_filter, Nat.mem_divisors, hb, ha]
  exact ⟨fun h => ⟨⟨h2, hn⟩, h.2⟩, fun h => ⟨⟨hx, hn⟩, h.2⟩⟩

theorem odd_inj {i j o o' : ℕ} (ho : Odd o) (ho' : Odd o') (h : 2 ^ i * o = 2 ^ j * o') :
    i = j ∧ o = o' := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have : o = 2 ^ (d + 1) * o' := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i)
      rw [h, pow_add, pow_add]; ring
    rw [this, pow_succ] at ho
    exact (Nat.not_even_iff_odd.mpr ho) ⟨2 ^ d * o', by ring⟩
  · subst hij; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have : o' = 2 ^ (d + 1) * o := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ j)
      rw [← h, pow_add, pow_add]; ring
    rw [this, pow_succ] at ho'
    exact (Nat.not_even_iff_odd.mpr ho') ⟨2 ^ d * o, by ring⟩

open Classical in
/-- A set of divisors closed under doubling and halving has `(v₂(n)+1) · #odd` elements. -/
theorem card_closed (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : S ⊆ n.divisors)
    (hcl : ∀ x, 2 * x ∣ n → (x ∈ S ↔ 2 * x ∈ S)) :
    S.card = (n.factorization 2 + 1) * (S.filter Odd).card := by
  set m := n.factorization 2
  set A := S.filter Odd
  have up : ∀ o i, o ∈ S → 2 ^ i * o ∣ n → 2 ^ i * o ∈ S := by
    intro o i ho
    induction i with
    | zero => intro _; simpa using ho
    | succ i ih =>
      intro hdv
      have h1 : 2 ^ i * o ∣ n := Nat.dvd_trans ⟨2, by ring⟩ hdv
      have := (hcl (2 ^ i * o) (by rw [pow_succ] at hdv; convert hdv using 1; ring)).mp (ih h1)
      convert this using 1; ring
  have down : ∀ o k, 2 ^ k * o ∈ S → o ∈ S := by
    intro o k
    induction k with
    | zero => simp
    | succ k ih =>
      intro h
      have hdv : 2 * (2 ^ k * o) ∣ n := by
        have := Nat.dvd_of_mem_divisors (hS h); convert this using 1; ring
      exact ih ((hcl _ hdv).mpr (by convert h using 1; ring))
  have himage : (A ×ˢ Finset.range (m + 1)).image (fun p => 2 ^ p.2 * p.1) = S := by
    ext x
    simp only [mem_image, mem_product, mem_range, Prod.exists]
    constructor
    · rintro ⟨o, i, ⟨hoA, hi⟩, rfl⟩
      have hoS : o ∈ S := (mem_filter.mp hoA).1
      have hoodd : Odd o := (mem_filter.mp hoA).2
      have hon : o ∣ n := Nat.dvd_of_mem_divisors (hS hoS)
      have hpow : 2 ^ i ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.ordProj_dvd n 2)
      have hcop : Nat.Coprime (2 ^ i) o :=
        Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hoodd)
      exact up o i hoS (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpow hon)
    · intro hx
      have hxn : x ∣ n := Nat.dvd_of_mem_divisors (hS hx)
      have hx0 : x ≠ 0 := (pos_of_dvd hn hxn).ne'
      obtain ⟨k, o, hoodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx0
      have hk : k ≤ m :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp (Nat.dvd_trans ⟨o, rfl⟩ hxn)
      exact ⟨o, k, ⟨mem_filter.mpr ⟨down o k hx, hoodd⟩, by omega⟩, rfl⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => 2 ^ p.2 * p.1) (A ×ˢ Finset.range (m + 1) : Finset _) := by
    rintro ⟨o, i⟩ hp ⟨o', j⟩ hq heq
    simp only [coe_product, Set.mem_prod, mem_coe] at hp hq
    obtain ⟨h1, h2⟩ := odd_inj (mem_filter.mp hp.1).2 (mem_filter.mp hq.1).2 heq
    simp only at h1; rw [h1, h2]
  rw [← himage, card_image_of_injOn hinj, card_product, card_range, mul_comm]

theorem central_sub (n : ℕ) : central n ⊆ n.divisors := filter_subset _ _

/-- **Corollary 1.** `a400974 n = A001511(n) · #(odd terms of the central sublist)`. -/
theorem a400974_eq (n : ℕ) (hn : n ≠ 0) :
    a400974 n = (n.factorization 2 + 1) * ((central n).filter Odd).card :=
  card_closed n hn _ (central_sub n) (fun x h2 => central_double hn h2)

/-! ## No central part: the middle cut -/

theorem one_le_rr (n : ℕ) (hn : n ≠ 0) : 1 ≤ rr n :=
  Nat.le_findGreatest (P := fun r => r * (r + 1) ≤ 2 * n) (by omega) (by omega)

theorem f_le (n k : ℕ) : (0 : ℤ) ≤ f n k := Nat.cast_nonneg _

theorem central_empty (n : ℕ) (hn : n ≠ 0) (h0 : f n (rr n) = 0) : central n = ∅ := by
  have hr := rr_spec n; have hr2 := rr_lt n
  obtain ⟨e, e', hc, h1, h2⟩ := (f_eq_zero_iff n (rr n) hn (one_le_rr n hn) (rr_le n)).mp h0
  have hc' := cut_mirror n e e' hn hc
  obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩, hlt, hcons, hcut⟩ := hc
  have he0 : 0 < e := pos_of_dvd hn ⟨X, hX⟩
  have he'0 : 0 < e' := by omega
  have eX : n / e = X := by rw [hX]; exact Nat.mul_div_cancel_left X he0
  have eY : n / e' = Y := by rw [hY]; exact Nat.mul_div_cancel_left Y he'0
  rw [eX, eY] at hc'
  obtain ⟨_, _, _, hcons', _⟩ := hc'
  have hXe : e < X := by nlinarith
  have hYe' : Y < e' := by nlinarith
  have heY : e ≤ Y := by
    by_contra h; push_neg at h; exact hcons' e ⟨X, hX⟩ ⟨h, hXe⟩
  have hXe' : X ≤ e' := by
    by_contra h; push_neg at h; exact hcons' e' ⟨Y, hY⟩ ⟨hYe', h⟩
  have hmid : n = e * e' := by nlinarith
  have hcut0 : Cut n e e' := ⟨⟨X, hX⟩, ⟨Y, hY⟩, hlt, hcons, hcut⟩
  have hne : n / e' = e := by rw [hmid]; exact Nat.mul_div_cancel _ he'0
  -- divisors up to `e` are not central
  have small : ∀ d, d ∣ n → d ≤ e → d ∉ central n := by
    intro d hd hde hdc
    simp only [central, mem_filter] at hdc
    have hb : below n d ⊆ below n e := by
      intro c hcm; simp only [below, mem_filter] at hcm ⊢; exact ⟨hcm.1, by omega⟩
    have hsub : insert (e, e') (above n e') ⊆ above n d := by
      intro c hcm
      rw [mem_insert] at hcm
      rcases hcm with rfl | hcm
      · simp only [above, mem_filter, mem_cuts hn]; exact ⟨hcut0, hde⟩
      · simp only [above, mem_filter] at hcm ⊢; exact ⟨hcm.1, by omega⟩
    have hnot : (e, e') ∉ above n e' := by
      simp only [above, mem_filter, not_and, not_le]; intro _; exact hlt
    have c1 := card_le_card hb
    have c2 := card_le_card hsub
    rw [card_insert_of_notMem hnot, card_above_eq hn ⟨Y, hY⟩, hne] at c2
    omega
  ext d
  simp only [notMem_empty, iff_false]
  intro hdc
  have hd : d ∣ n := Nat.dvd_of_mem_divisors (central_sub n hdc)
  by_cases hde : d ≤ e
  · exact small d hd hde hdc
  · have hd' : e' ≤ d := by
      by_contra h; push_neg at h; exact hcons d hd ⟨by omega, h⟩
    have : n / d ≤ e := by rw [← hne]; exact (div_le_div_iff' hn ⟨Y, hY⟩ hd).mp hd'
    exact small (n / d) (Nat.div_dvd_of_dvd hd) this ((central_mirror hn hd).mp hdc)

/-! ## Definition W (width model of A384230) -/

/-- Row `n` of A262045: `u p = w p` for `p ≤ r`, `u p = w (2r+1-p)` for `r < p ≤ 2r`. -/
def ucell (n p : ℕ) : ℤ := if p ≤ rr n then w n p else w n (2 * rr n + 1 - p)

open Classical in
/-- Start of the central part: the least `k ≥ 1` with all widths on `[k, r]` positive. -/
noncomputable def astart (n : ℕ) : ℕ :=
  if h : ∃ k, 1 ≤ k ∧ ∀ i, k ≤ i → i ≤ rr n → 0 < w n i then Nat.find h else 0

/-- The largest width in row `n` (bound for the layers). -/
noncomputable def layerMax (n : ℕ) : ℕ := (Icc 1 (2 * rr n)).sup (fun p => (ucell n p).toNat)

open Classical in
/-- **A384230 (Definition W).**  If the central part `[a, 2r+1-a]` exists (`w r > 0`), the
number of its subparts: for each layer `j ≥ 1`, the maximal runs of positions `p` of the
central part with `u p ≥ j`, each run counted by its first position. -/
noncomputable def a384230 (n : ℕ) : ℕ :=
  if 0 < w n (rr n) then
    ∑ j ∈ Icc 1 (layerMax n), ((Icc (astart n) (2 * rr n + 1 - astart n)).filter
      (fun p => (j : ℤ) ≤ ucell n p ∧ (p = astart n ∨ ucell n (p - 1) < j))).card
  else 0

/-! ## The central part when `w r > 0` -/

section Pos

variable (n : ℕ) (hn : n ≠ 0) (hpos : 0 < f n (rr n))
include hn hpos

theorem w_pos : 0 < w n (rr n) := by
  rw [w_eq_f n hn _ (rr_le n)]; exact_mod_cast hpos

theorem astart_spec : 1 ≤ astart n ∧ astart n ≤ rr n ∧
    (∀ i, astart n ≤ i → i ≤ rr n → 0 < f n i) ∧ (1 < astart n → f n (astart n - 1) = 0) := by
  have hex : ∃ k, 1 ≤ k ∧ ∀ i, k ≤ i → i ≤ rr n → 0 < w n i :=
    ⟨rr n, one_le_rr n hn, fun i h1 h2 => by
      rw [show i = rr n by omega]; exact w_pos n hn hpos⟩
  have hA : astart n = Nat.find hex := by simp only [astart, dif_pos hex]
  have hs := Nat.find_spec hex
  have hle : Nat.find hex ≤ rr n := Nat.find_min' hex ⟨one_le_rr n hn, fun i h1 h2 => by
      rw [show i = rr n by omega]; exact w_pos n hn hpos⟩
  rw [hA]
  refine ⟨hs.1, hle, fun i h1 h2 => ?_, fun h1 => ?_⟩
  · have := hs.2 i h1 h2
    rw [w_eq_f n hn i (by have := rr_le n; omega)] at this
    exact_mod_cast this
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push_neg at hmin
    obtain ⟨i, hi1, hi2, hi3⟩ := hmin (by omega)
    have hi : i = Nat.find hex - 1 := by
      by_contra h
      have := hs.2 i (by omega) hi2
      omega
    subst hi
    rw [w_eq_f n hn _ (by have := rr_le n; omega)] at hi3
    have := f_le n (Nat.find hex - 1)
    omega

theorem astart_cut : astart n ∣ n ∧ (astart n = 1 ∨ ∃ e, Cut n e (astart n)) := by
  obtain ⟨h1, h2, h3, h4⟩ := astart_spec n hn hpos
  by_cases hA : astart n = 1
  · exact ⟨by rw [hA]; exact one_dvd n, Or.inl hA⟩
  · have hf := h4 (by omega)
    obtain ⟨e, e', hc, he1, he2⟩ := (f_eq_zero_iff n (astart n - 1) hn (by omega)
      (by have := rr_le n; omega)).mp hf
    have he' : e' = astart n := by
      by_contra h
      have : f n (astart n) = 0 :=
        (f_eq_zero_iff n (astart n) hn (by omega) (by have := rr_le n; omega)).mpr
          ⟨e, e', hc, by omega, by omega⟩
      have := h3 (astart n) le_rfl h2
      omega
    subst he'
    exact ⟨hc.2.1, Or.inr ⟨e, hc⟩⟩

/-- No cut lies inside `[a, n/a]`. -/
theorem no_inner (e e' : ℕ) (hc : Cut n e e') (h1 : astart n ≤ e) (h2 : e' ≤ n / astart n) :
    False := by
  obtain ⟨hA1, hAr, hApos, _⟩ := astart_spec n hn hpos
  have hr := rr_spec n; have hr2 := rr_lt n
  have H : ∀ x x', Cut n x x' → astart n ≤ x → 2 * x ≤ rr n → False := by
    intro x x' hx hAx h2x
    by_cases hx' : x' ≤ rr n
    · have : f n (2 * x) = 0 := (f_eq_zero_iff n (2 * x) hn (by omega)
          (by have := rr_le n; omega)).mpr ⟨x, x', hx, le_rfl, by have := hx.2.2.2.2; omega⟩
      have := hApos (2 * x) (by omega) h2x; omega
    · have : f n (rr n) = 0 := (f_eq_zero_iff n (rr n) hn (one_le_rr n hn) (rr_le n)).mpr
          ⟨x, x', hx, h2x, by omega⟩
      omega
  have h2e : rr n < 2 * e := by
    by_contra h; push_neg at h; exact H e e' hc h1 h
  have hAd : astart n ∣ n := (astart_cut n hn hpos).1
  have hm := cut_mirror n e e' hn hc
  have hy : astart n ≤ n / e' := by
    have := (div_le_div_iff' hn hc.2.1 (Nat.div_dvd_of_dvd hAd)).mp h2
    rwa [Nat.div_div_self hAd hn] at this
  have h2y : rr n < 2 * (n / e') := by
    by_contra h; push_neg at h; exact H _ _ hm hy h
  obtain ⟨Y, hY⟩ := hc.2.1
  have he'0 : 0 < e' := by have := hc.2.2.1; omega
  have eY : n / e' = Y := by rw [hY]; exact Nat.mul_div_cancel_left Y he'0
  rw [eY] at h2y
  have := hc.2.2.2.2
  nlinarith

theorem astart_le_div : astart n ≤ n / astart n := by
  obtain ⟨hA1, hAr, _, _⟩ := astart_spec n hn hpos
  obtain ⟨hAd, hAc⟩ := astart_cut n hn hpos
  rcases hAc with h | ⟨e, he⟩
  · rw [h, Nat.div_one]; omega
  · by_contra hlt; push_neg at hlt
    have hm := cut_mirror n e (astart n) hn he
    obtain ⟨⟨X, hX⟩, _, hlt', _, hcut⟩ := he
    have he0 : 0 < e := pos_of_dvd hn ⟨X, hX⟩
    have eX : n / e = X := by rw [hX]; exact Nat.mul_div_cancel_left X he0
    rw [eX] at hm
    have hr := rr_spec n
    have hAA : astart n * (astart n + 1) ≤ 2 * n := by nlinarith
    have hXA : astart n < X := by nlinarith
    exact hm.2.2.2.1 (astart n) hAd ⟨hlt, hXA⟩

theorem rr_lt_two_div : rr n < 2 * (n / astart n) := by
  have hAd := (astart_cut n hn hpos).1
  have hle := astart_le_div n hn hpos
  have hA0 : 0 < astart n := (astart_spec n hn hpos).1
  obtain ⟨M, hM⟩ := hAd
  have eM : n / astart n = M :=
    Nat.div_eq_of_eq_mul_left hA0 (by rw [mul_comm]; exact hM)
  rw [eM] at hle ⊢
  have hr := rr_spec n
  nlinarith

theorem gap_after (D : ℕ) (hD : D ∣ n) (h : n / astart n < D) : 2 * (n / astart n) < D := by
  obtain ⟨hAd, hAc⟩ := astart_cut n hn hpos
  rcases hAc with hA | ⟨e, he⟩
  · rw [hA, Nat.div_one] at h ⊢; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hD; omega
  · have hm := cut_mirror n e (astart n) hn he
    obtain ⟨_, hd2, _, hcons, hcut⟩ := hm
    have : n / e ≤ D := by
      by_contra h'; push_neg at h'; exact hcons D hD ⟨h, h'⟩
    omega

theorem same_inside (d : ℕ) (hd : d ∣ n) (h1 : astart n ≤ d) (h2 : d ≤ n / astart n) :
    below n d = below n (astart n) ∧ above n d = above n (n / astart n) := by
  have hAd := (astart_cut n hn hpos).1
  have hMd : n / astart n ∣ n := Nat.div_dvd_of_dvd hAd
  constructor
  · apply filter_congr
    rintro ⟨e, e'⟩ hc
    rw [mem_cuts hn] at hc
    dsimp only
    constructor
    · intro h
      by_contra h'; push_neg at h'
      have hAe : astart n ≤ e := by
        by_contra h''; push_neg at h''; exact hc.2.2.2.1 (astart n) hAd ⟨h'', h'⟩
      exact no_inner n hn hpos e e' hc hAe (by omega)
    · intro h; omega
  · apply filter_congr
    rintro ⟨e, e'⟩ hc
    rw [mem_cuts hn] at hc
    dsimp only
    constructor
    · intro h
      by_contra h'; push_neg at h'
      have he'M : e' ≤ n / astart n := by
        by_contra h''; push_neg at h''; exact hc.2.2.2.1 _ hMd ⟨h', h''⟩
      exact no_inner n hn hpos e e' hc (by omega) he'M
    · intro h; omega

theorem central_eq : central n = n.divisors.filter (fun d => astart n ≤ d ∧ d ≤ n / astart n) := by
  have hAd := (astart_cut n hn hpos).1
  have hA1 := (astart_spec n hn hpos).1
  have hle := astart_le_div n hn hpos
  have notsmall : ∀ d, d ∣ n → d < astart n → d ∉ central n := by
    intro d hd hdA hdc
    simp only [central, mem_filter] at hdc
    rcases (astart_cut n hn hpos).2 with hA | ⟨e, he⟩
    · have := pos_of_dvd hn hd; omega
    · have hde : d ≤ e := by
        by_contra h; push_neg at h; exact he.2.2.2.1 d hd ⟨h, hdA⟩
      have hsame := same_inside n hn hpos (astart n) hAd le_rfl hle
      have hb : insert (e, astart n) (below n d) ⊆ below n (astart n) := by
        intro c hcm; rw [mem_insert] at hcm
        rcases hcm with rfl | hcm
        · simp only [below, mem_filter, mem_cuts hn]; exact ⟨he, le_rfl⟩
        · simp only [below, mem_filter] at hcm ⊢; exact ⟨hcm.1, by omega⟩
      have hnb : (e, astart n) ∉ below n d := by
        simp only [below, mem_filter, not_and, not_le]; intro _; exact hdA
      have ha : insert (e, astart n) (above n (astart n)) ⊆ above n d := by
        intro c hcm; rw [mem_insert] at hcm
        rcases hcm with rfl | hcm
        · simp only [above, mem_filter, mem_cuts hn]; exact ⟨he, hde⟩
        · simp only [above, mem_filter] at hcm ⊢; exact ⟨hcm.1, by omega⟩
      have hna : (e, astart n) ∉ above n (astart n) := by
        simp only [above, mem_filter, not_and, not_le]; intro _; exact he.2.2.1
      have c1 := card_le_card hb; have c2 := card_le_card ha
      rw [card_insert_of_notMem hnb] at c1
      rw [card_insert_of_notMem hna, hsame.2, ← card_below_eq hn hAd] at c2
      omega
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · intro hdc
    have hd : d ∣ n := Nat.dvd_of_mem_divisors (central_sub n hdc)
    refine ⟨⟨hd, hn⟩, ?_, ?_⟩
    · by_contra h; push_neg at h; exact notsmall d hd h hdc
    · by_contra h; push_neg at h
      have : n / d < astart n := by
        by_contra h2; push_neg at h2
        have := (div_le_div_iff' hn hAd (Nat.div_dvd_of_dvd hd)).mp h2
        rw [Nat.div_div_self hd hn] at this; omega
      exact notsmall (n / d) (Nat.div_dvd_of_dvd hd) this ((central_mirror hn hd).mp hdc)
  · rintro ⟨⟨hd, _⟩, h1, h2⟩
    have hs := same_inside n hn hpos d hd h1 h2
    simp only [central, mem_filter, Nat.mem_divisors]
    refine ⟨⟨hd, hn⟩, ?_⟩
    rw [hs.1, hs.2, card_below_eq hn hAd]

end Pos

/-! ## Lemma 5: steps on `[a, r]` ↔ odd terms of the central sublist -/

theorem T_odd_iff (n k : ℕ) (hk : k % 2 = 1) : T n k = 1 ↔ k ∣ n := by
  simp only [T, if_pos hk]; split_ifs with h <;> simp [h]

theorem T_le_one (n k : ℕ) : T n k = 0 ∨ T n k = 1 := by
  simp only [T]; split_ifs <;> simp

theorem odd_exclusive (n d X : ℕ) (hd : Odd d) (hX : n = d * X) :
    (d ≤ rr n ∨ 2 * X ≤ rr n) ∧ ¬ (d ≤ rr n ∧ 2 * X ≤ rr n) := by
  have hr := rr_spec n; have hr2 := rr_lt n
  obtain ⟨c, rfl⟩ := hd
  constructor
  · by_contra h; push_neg at h
    have hne : 2 * c + 1 ≠ 2 * X := by omega
    rcases lt_or_gt_of_ne hne with h' | h' <;> nlinarith
  · rintro ⟨h1, h2⟩; nlinarith

theorem T_two (n d X : ℕ) (hd : Odd d) (hX : n = d * X) (hX0 : 0 < X) : T n (2 * X) = 1 := by
  have hn : X ≤ n := by rw [hX]; obtain ⟨c, rfl⟩ := hd; nlinarith
  rw [T_even n (2 * X) (by omega) (by omega) (by omega)]
  rw [show 2 * X / 2 = X by omega]
  refine ⟨⟨d, by rw [hX]; ring⟩, ?_⟩
  rintro ⟨c, hc⟩
  have : d = 2 * c := by
    apply Nat.eq_of_mul_eq_mul_left hX0; rw [mul_comm X d, ← hX, hc]; ring
  obtain ⟨e, rfl⟩ := hd; omega

theorem T_even_inv (n k : ℕ) (hk : k % 2 = 0) (hk0 : 0 < k) (hkn : k / 2 ≤ n) (hT : T n k = 1) :
    ∃ d, Odd d ∧ n = d * (k / 2) := by
  obtain ⟨h, rfl⟩ : ∃ h, k = 2 * h := ⟨k / 2, by omega⟩
  have hh : 2 * h / 2 = h := by omega
  have := (T_even n (2 * h) hk hk0 hkn).mp hT
  rw [hh] at this
  obtain ⟨⟨d, hd⟩, hnk⟩ := this
  rw [hh]
  refine ⟨d, ?_, by rw [hd]; ring⟩
  rcases Nat.even_or_odd d with ⟨c, rfl⟩ | hodd
  · exact absurd ⟨c, by rw [hd]; ring⟩ hnk
  · exact hodd

theorem w_step (n k : ℕ) (hk : 1 ≤ k) :
    w n k = w n (k - 1) + (if k % 2 = 1 then (T n k : ℤ) else -(T n k : ℤ)) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; rfl

theorem ucell_nonneg (n : ℕ) (hn : n ≠ 0) (p : ℕ) : 0 ≤ ucell n p := by
  unfold ucell
  have hr := rr_le n
  split_ifs
  · rw [w_eq_f n hn p (by omega)]; exact f_le n p
  · rw [w_eq_f n hn _ (by omega)]; exact f_le n _

theorem count_Ioc (M L H : ℕ) (hH : H ≤ M) :
    ((Icc 1 M).filter (fun j => L < j ∧ j ≤ H)).card = H - L := by
  have : (Icc 1 M).filter (fun j => L < j ∧ j ≤ H) = Ioc L H := by
    ext j; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
  rw [this, Nat.card_Ioc]

section Pos2

variable (n : ℕ) (hn : n ≠ 0) (hpos : 0 < f n (rr n))
include hn hpos

open Classical in
theorem card_steps :
    ((Icc (astart n) (rr n)).filter (fun k => T n k = 1)).card = ((central n).filter Odd).card := by
  obtain ⟨hA1, hAr, _, _⟩ := astart_spec n hn hpos
  have hAd := (astart_cut n hn hpos).1
  have hle := astart_le_div n hn hpos
  have hlt2 := rr_lt_two_div n hn hpos
  have hgap := gap_after n hn hpos
  have hrn := rr_le n
  rw [central_eq n hn hpos]
  obtain ⟨Mx, hMx⟩ : ∃ Mx, n / astart n = Mx := ⟨_, rfl⟩
  have hAM : n = astart n * Mx := by rw [← hMx]; exact (Nat.mul_div_cancel' hAd).symm
  rw [hMx] at hle hlt2 hgap ⊢
  apply card_nbij' (fun k => if k % 2 = 1 then k else n / (k / 2))
    (fun d => if d ≤ rr n then d else 2 * (n / d))
  · intro k hk
    simp only [coe_filter, mem_coe, mem_filter, mem_Icc, Set.mem_setOf_eq] at hk ⊢
    obtain ⟨⟨hk1, hk2⟩, hT⟩ := hk
    split_ifs with hodd
    · have hkd := (T_odd_iff n k hodd).mp hT
      refine ⟨⟨Nat.mem_divisors.mpr ⟨hkd, hn⟩, hk1, ?_⟩, Nat.odd_iff.mpr hodd⟩
      by_contra h; push_neg at h; have := hgap k hkd h; omega
    · obtain ⟨d, hdo, hdX⟩ := T_even_inv n k (by omega) (by omega) (by omega) hT
      have hX0 : 0 < k / 2 := by omega
      have hdv : n / (k / 2) = d := Nat.div_eq_of_eq_mul_left hX0 hdX
      rw [hdv]
      have hex := odd_exclusive n d (k / 2) hdo hdX
      have hdr : rr n < d := by
        by_contra h; push_neg at h; exact hex.2 ⟨h, by omega⟩
      refine ⟨⟨Nat.mem_divisors.mpr ⟨⟨k / 2, hdX⟩, hn⟩, by omega, ?_⟩, hdo⟩
      by_contra h; push_neg at h
      have h3 := hgap d ⟨k / 2, hdX⟩ h
      have hk2 : k = 2 * (k / 2) := by omega
      have e1 : d * astart n ≤ d * k := Nat.mul_le_mul_left d hk1
      have e3 : astart n * (2 * Mx) < astart n * d := Nat.mul_lt_mul_of_pos_left h3 (by omega)
      have e4 : d * k = 2 * n := by rw [hdX]; nth_rewrite 1 [hk2]; ring
      nlinarith
  · intro d hd
    simp only [coe_filter, mem_coe, mem_filter, mem_Icc, Set.mem_setOf_eq,
      Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨⟨hdn, _⟩, hd1, hd2⟩, hdo⟩ := hd
    obtain ⟨X, hX⟩ := hdn
    have hd0 : 0 < d := by obtain ⟨c, rfl⟩ := hdo; omega
    have hdX : n / d = X := Nat.div_eq_of_eq_mul_left hd0 (by rw [hX]; ring)
    have hex := odd_exclusive n d X hdo (by rw [hX])
    split_ifs with hdr
    · exact ⟨⟨hd1, hdr⟩, (T_odd_iff n d (Nat.odd_iff.mp hdo)).mpr ⟨X, hX⟩⟩
    · rw [hdX]
      have hX0 : 0 < X := by
        rcases Nat.eq_zero_or_pos X with h | h
        · rw [h] at hX; omega
        · exact h
      have hAX : astart n ≤ X := by
        have := (div_le_div_iff' hn ⟨X, hX⟩ (Nat.div_dvd_of_dvd hAd)).mp (by rw [hMx]; exact hd2)
        rwa [Nat.div_div_self hAd hn, hdX] at this
      refine ⟨⟨by omega, by omega⟩, T_two n d X hdo (by rw [hX]) hX0⟩
  · intro k hk
    simp only [coe_filter, mem_coe, mem_filter, mem_Icc] at hk
    obtain ⟨⟨hk1, hk2⟩, hT⟩ := hk
    dsimp only
    by_cases hodd : k % 2 = 1
    · rw [if_pos hodd, if_pos hk2]
    · rw [if_neg hodd]
      obtain ⟨d, hdo, hdX⟩ := T_even_inv n k (by omega) (by omega) (by omega) hT
      have hX0 : 0 < k / 2 := by omega
      have hdv : n / (k / 2) = d := Nat.div_eq_of_eq_mul_left hX0 hdX
      have hex := odd_exclusive n d (k / 2) hdo hdX
      have hdr : ¬ d ≤ rr n := fun h => hex.2 ⟨h, by omega⟩
      rw [hdv, if_neg hdr]
      have hd0 : 0 < d := by obtain ⟨c, rfl⟩ := hdo; omega
      have hnd : n / d = k / 2 := Nat.div_eq_of_eq_mul_left hd0 (by rw [hdX]; ring)
      rw [hnd]
      omega
  · intro d hd
    simp only [coe_filter, mem_coe, mem_filter, mem_Icc, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨hdn, _⟩, hd1, hd2⟩, hdo⟩ := hd
    dsimp only
    by_cases hdr : d ≤ rr n
    · rw [if_pos hdr, if_pos (Nat.odd_iff.mp hdo)]
    · rw [if_neg hdr]
      obtain ⟨X, hX⟩ := hdn
      have hd0 : 0 < d := by obtain ⟨c, rfl⟩ := hdo; omega
      have hdX : n / d = X := Nat.div_eq_of_eq_mul_left hd0 (by rw [hX]; ring)
      rw [hdX, if_neg (by omega), show 2 * X / 2 = X by omega]
      have hX0 : 0 < X := by
        rcases Nat.eq_zero_or_pos X with h | h
        · rw [h] at hX; omega
        · exact h
      exact Nat.div_eq_of_eq_mul_left hX0 hX

/-! ## Lemma 4: subparts of the central part = steps on `[a, r]` -/

open Classical in
theorem a384230_eq_steps :
    (a384230 n : ℤ) = ∑ k ∈ Icc (astart n) (rr n), (T n k : ℤ) := by
  obtain ⟨hA1, hAr, hApos, hAzero⟩ := astart_spec n hn hpos
  have hwr := w_pos n hn hpos
  have hrn := rr_le n
  rw [a384230, if_pos hwr]
  push_cast
  set A := astart n with hAdef
  set r := rr n with hrdef
  set M := layerMax n
  set u := ucell n
  have hun : ∀ p, 0 ≤ u p := ucell_nonneg n hn
  have hu1 : ∀ p, p ≤ r → u p = w n p := by
    intro p hp; simp only [u, ucell]; rw [if_pos (by omega)]
  have hu2 : ∀ p, r < p → u p = w n (2 * r + 1 - p) := by
    intro p hp; simp only [u, ucell]; rw [if_neg (by omega), ← hrdef]
  have huM : ∀ p ∈ Icc 1 (2 * r), (u p).toNat ≤ M := fun p hp =>
    le_sup (f := fun p => (ucell n p).toNat) hp
  -- swap the two sums and count layers position by position
  have hdef : (∑ j ∈ Icc 1 M, (((Icc A (2 * r + 1 - A)).filter
      (fun p => (j : ℤ) ≤ u p ∧ (p = A ∨ u (p - 1) < j))).card : ℤ)) = ∑ p ∈ Icc A (2 * r + 1 - A),
      (((Icc 1 M).filter (fun j => (if p = A then 0 else (u (p - 1)).toNat) < j ∧
        j ≤ (u p).toNat)).card : ℤ) := by
    simp only [card_filter]
    push_cast
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro j hj
    rw [mem_Icc] at hp hj
    have h1 := Int.toNat_of_nonneg (hun p)
    have h2 := Int.toNat_of_nonneg (hun (p - 1))
    apply if_congr _ rfl rfl
    split_ifs with hpA
    · simp only [hpA, true_or, and_true]; omega
    · simp only [hpA, false_or]; omega
  rw [hdef]
  have hterm : ∀ p ∈ Icc A (2 * r + 1 - A),
      (((Icc 1 M).filter (fun j => (if p = A then 0 else (u (p - 1)).toNat) < j ∧
        j ≤ (u p).toNat)).card : ℤ) = if p = A then u p else max (u p - u (p - 1)) 0 := by
    intro p hp
    rw [mem_Icc] at hp
    rw [count_Ioc M _ _ (huM p (by rw [mem_Icc]; omega))]
    have h1 := Int.toNat_of_nonneg (hun p)
    have h2 := Int.toNat_of_nonneg (hun (p - 1))
    split_ifs with hpA
    · omega
    · omega
  rw [sum_congr rfl hterm]
  -- split [A, 2r+1-A] = [A, r] ∪ {r+1} ∪ [r+2, 2r+1-A]
  have hsplit : Icc A (2 * r + 1 - A) = Icc A r ∪ (insert (r + 1) (Icc (r + 2) (2 * r + 1 - A))) := by
    ext p; simp only [mem_Icc, mem_union, mem_insert]; omega
  rw [hsplit, sum_union (by rw [disjoint_left]; intro p h1 h2; simp only [mem_Icc, mem_insert] at h1 h2; omega),
    sum_insert (by simp only [mem_Icc]; omega)]
  have hmid : (if r + 1 = A then u (r + 1) else max (u (r + 1) - u (r + 1 - 1)) 0) = 0 := by
    rw [if_neg (by omega), Nat.add_sub_cancel, hu2 (r + 1) (by omega), hu1 r le_rfl,
      show 2 * r + 1 - (r + 1) = r by omega]
    simp
  rw [hmid, zero_add]
  -- reindex the right half: p = 2r + 2 - k, k ∈ [A+1, r]
  have hre : ∑ p ∈ Icc (r + 2) (2 * r + 1 - A), (if p = A then u p else max (u p - u (p - 1)) 0)
      = ∑ k ∈ Icc (A + 1) r, max (w n (k - 1) - w n k) 0 := by
    apply sum_nbij' (fun p => 2 * r + 2 - p) (fun k => 2 * r + 2 - k)
    · intro p hp; simp only [mem_Icc] at hp ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro p hp; simp only [mem_Icc] at hp; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro p hp
      simp only [mem_Icc] at hp
      rw [if_neg (by omega), hu2 p (by omega), hu2 (p - 1) (by omega),
        show 2 * r + 1 - p = 2 * r + 2 - p - 1 by omega,
        show 2 * r + 1 - (p - 1) = 2 * r + 2 - p by omega]
  rw [hre]
  -- left half
  have hleft : ∑ p ∈ Icc A r, (if p = A then u p else max (u p - u (p - 1)) 0)
      = u A + ∑ k ∈ Icc (A + 1) r, max (w n k - w n (k - 1)) 0 := by
    have : Icc A r = insert A (Icc (A + 1) r) := by ext p; simp only [mem_Icc, mem_insert]; omega
    rw [this, sum_insert (by simp only [mem_Icc]; omega), if_pos rfl]
    congr 1
    apply sum_congr rfl
    intro k hk; rw [mem_Icc] at hk
    rw [if_neg (by omega), hu1 k (by omega), hu1 (k - 1) (by omega)]
  rw [hleft]
  have hTsplit : ∑ k ∈ Icc A r, (T n k : ℤ) = T n A + ∑ k ∈ Icc (A + 1) r, (T n k : ℤ) := by
    have : Icc A r = insert A (Icc (A + 1) r) := by ext p; simp only [mem_Icc, mem_insert]; omega
    rw [this, sum_insert (by simp only [mem_Icc]; omega)]
  rw [hTsplit]
  -- the value at A
  have hwA : u A = T n A := by
    have hs := w_step n A hA1
    have hprev : w n (A - 1) = 0 := by
      rcases (show A = 1 ∨ 1 < A by omega) with h | h
      · rw [h]; rfl
      · rw [w_eq_f n hn _ (by omega), hAzero h]; rfl
    have hpA : 0 < w n A := by
      rw [w_eq_f n hn A (by omega)]; exact_mod_cast hApos A le_rfl hAr
    rw [hu1 A hAr]
    rcases T_le_one n A with h0 | h0 <;> rw [hprev, h0] at hs <;> split_ifs at hs <;> push_cast at hs ⊢ <;>
      omega
  rw [hwA, add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k hk; rw [mem_Icc] at hk
  have hs := w_step n k (by omega)
  rcases T_le_one n k with h0 | h0 <;> rw [h0] at hs ⊢ <;> split_ifs at hs <;> push_cast at hs ⊢ <;>
    omega

end Pos2

/-! ## Main theorem -/

/-- **A400974 = A001511 · A384230** (width model).  `n.factorization 2 + 1 = A001511(n)`. -/
theorem main (n : ℕ) (hn : n ≠ 0) : a400974 n = (n.factorization 2 + 1) * a384230 n := by
  rw [a400974_eq n hn]
  congr 1
  rcases Nat.eq_zero_or_pos (f n (rr n)) with h0 | hpos
  · rw [central_empty n hn h0]
    have : ¬ 0 < w n (rr n) := by rw [w_eq_f n hn _ (rr_le n), h0]; simp
    simp [a384230, this]
  · rw [← card_steps n hn hpos]
    have h := a384230_eq_steps n hn hpos
    have hc : (((Icc (astart n) (rr n)).filter (fun k => T n k = 1)).card : ℤ)
        = ∑ k ∈ Icc (astart n) (rr n), (T n k : ℤ) := by
      rw [card_filter]; push_cast
      apply sum_congr rfl; intro k _
      rcases T_le_one n k with h0 | h0 <;> simp [h0]
    exact_mod_cast hc.trans h.symm

end A400974W

#print axioms A400974W.main

/-! ##########################################################################################
# A400974 with A384230 defined by the entry's program (Opus C, 28.11.2026)

Above: Opus B's `A400974W.lean`, verbatim (the theorem in the width model, `A400974W.main`).

**What is taken as the definition, and why.**
* A400974(n) is the length of the central 2-dense sublist of the divisors of `n` (the
  Mathematica `Split[Divisors[n], #2 <= 2 # &]` of the entry); in Lean `A400974W.a400974`.
* A384230(n) is "the number of subparts in the central part of the symmetric representation of
  σ(n)".  The OEIS gives no definition of subparts ("layers of width 1") at the level of grid
  cells; the only formal definition in the entries is Hoft's program in A279387, which works on
  the widths (rows of A249223 / A262045).  So A384230 is defined here by that program:
  `A400974H.a384230P`.  The geometric reading (cells between Dyck paths, `PROOF.md` G(ii),
  G(iii)) is an interpretation and not part of the formal statement.
* The program, as used here: take the part of row `n` of A262045 that contains the centre (the
  maximal run of positive widths around the middle, `crun`), delete the doubled centre (the entry
  at index `length / 2`), delete repeated consecutive widths (`dedupe`), and count subparts with
  Hoft's recursion (`hoft`: a list is one subpart at the level `ft` of its first entry, plus the
  subparts of the nonempty pieces between the entries equal to `ft`).

**Checked against.**  oeis.org did not respond (28.11.2026), so the program is taken from the
transcription `subparts_of` / `dedupe` / `a384230` in `research/A400974/opus-b/verify.py` and
the description in `research/A400974/opus-b/PROOF.md` ("Agreement with the OEIS programs").
That transcription reproduces the OEIS data of A384230 (87 terms), A279387 (97 terms) and
A280940 (62 terms) (`opus-b/run.log`).  The Mathematica text of A279387 itself was not
compared.

**Results.**
* `A400974H.prog_eq`: for `n ≥ 1`, the program's count equals Opus B's width-model value
  `A400974W.a384230 n`.  The key step is `hoft_dedupe`: on a list whose consecutive entries
  differ by at most one and whose first entry is its minimum, the program finds
  `1 + (number of up-steps)` subparts.
* `A400974H.main`: for `n ≥ 1`, `a400974 n = (v₂(n) + 1) · a384230P n`, i.e.
  A400974(n) = A001511(n) · A384230(n) with A384230 given by the entry's program.
########################################################################################## -/


namespace A400974H

/-! ## Hoft's program (A279387), as transcribed in `../opus-b/verify.py` -/

/-- One pass of the loop `for v in top + [ft]` of `subparts_of`: `acc` is the current piece
(reversed); an entry equal to the level `s` closes the piece, a nonempty piece is kept. -/
def cut (s : ℤ) : List ℤ → List ℤ → List (List ℤ)
  | acc, [] => if acc = [] then [] else [acc.reverse]
  | acc, v :: vs => if v = s then (if acc = [] then [] else [acc.reverse]) ++ cut s [] vs
      else cut s (v :: acc) vs

/-- `subparts_of`: a list counts one subpart at the level of its first entry `ft`, plus the
subparts of the pieces between the entries equal to `ft` (`fuel` only bounds the recursion). -/
def hoftF : ℕ → List ℤ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | f + 1, ft :: rest => 1 + ((cut ft [] (ft :: rest)).map (hoftF f)).sum

/-- Total number of subparts found by Hoft's program in the list `l`. -/
def hoft (l : List ℤ) : ℕ := hoftF l.length l

/-- `dedupe`: delete consecutive repeated entries. -/
def dedupe (l : List ℤ) : List ℤ := l.destutter (· ≠ ·)

/-! ## Up-steps -/

/-- Number of up-steps `x → x + 1` between consecutive entries. -/
def ups : List ℤ → ℕ
  | x :: y :: t => (if y = x + 1 then 1 else 0) + ups (y :: t)
  | _ => 0

/-- Consecutive entries differ by at most one. -/
def St (x y : ℤ) : Prop := y ≤ x + 1 ∧ x ≤ y + 1

theorem ups_append (l m : List ℤ) (x : ℤ) : ups (l ++ x :: m) = ups (l ++ [x]) + ups (x :: m) := by
  induction l with
  | nil => simp [ups]
  | cons a l ih =>
    cases l with
    | nil => simp [ups]; try ring
    | cons b l =>
      simp only [List.cons_append, ups] at ih ⊢
      rw [ih]; ring

/-! ## The cut: pieces and up-steps -/

section Cut
variable (s : ℤ)

/-- The scanned segment: the current piece, or the separator `s` if there is none. -/
def seg (acc vs : List ℤ) : List ℤ := if acc = [] then s :: vs else acc.reverse ++ vs

theorem cut_ups (vs : List ℤ) : ∀ acc : List ℤ,
    (∀ x ∈ seg s acc vs, s ≤ x) → List.IsChain St (seg s acc vs) → (∀ x ∈ acc, x ≠ s) →
    ((cut s acc vs).map (fun P => 1 + ups P)).sum = (if acc = [] then 0 else 1) + ups (seg s acc vs) := by
  induction vs with
  | nil =>
    intro acc _ _ _
    by_cases h : acc = []
    · subst h; simp [cut, seg, ups]
    · simp [cut, seg, h]; try ring
  | cons v vs ih =>
    intro acc hge hch hne
    by_cases hv : v = s
    · subst hv
      have h1 := ih []
      simp only [seg, if_true] at h1
      by_cases h : acc = []
      · subst h
        simp only [cut, if_true, List.nil_append]
        simp only [seg, if_true] at hge hch
        rw [h1 (fun x hx => hge x (by simp at hx ⊢; tauto)) (List.isChain_cons.1 hch).2
          (by simp)]
        simp [seg, ups]
      · simp only [cut, if_true, if_neg h, List.singleton_append, List.map_cons, List.sum_cons]
        simp only [seg, if_neg h] at hge hch ⊢
        have hge' : ∀ x ∈ v :: vs, v ≤ x := fun x hx => hge x (by simp at hx ⊢; tauto)
        have hch' : List.IsChain St (v :: vs) := (List.isChain_append.1 hch).2.1
        rw [h1 hge' hch' (by simp), ups_append]
        -- the step from the last entry of the piece to `v` is not an up-step
        obtain ⟨a, l', rfl⟩ : ∃ a l', acc = a :: l' := List.exists_cons_of_ne_nil h
        have ha : v ≤ a := hge a (by simp)
        have ha' : a ≠ v := hne a (by simp)
        have hl : ups ((a :: l').reverse ++ [v]) = ups (a :: l').reverse := by
          rw [List.reverse_cons, List.append_assoc, List.singleton_append, ups_append]
          simp [ups]; omega
        rw [hl]; ring
    · have hvs : ∀ x ∈ v :: acc, x ≠ s := by
        intro x hx; simp at hx; rcases hx with rfl | hx; exact hv; exact hne x hx
      simp only [cut, if_neg hv]
      by_cases h : acc = []
      · subst h
        have hseg : seg s [v] vs = v :: vs := by simp [seg]
        simp only [seg, if_true] at hge hch ⊢
        have hge' : ∀ x ∈ seg s [v] vs, s ≤ x := by
          rw [hseg]; intro x hx; exact hge x (List.mem_cons_of_mem _ hx)
        have hch' : List.IsChain St (seg s [v] vs) := by
          rw [hseg]; exact (List.isChain_cons.1 hch).2
        rw [ih [v] hge' hch' hvs, hseg]
        have hv1 : v = s + 1 := by
          have := (List.isChain_cons_cons.1 hch).1
          have := hge v (by simp)
          simp only [St] at *; omega
        simp [ups, hv1]; try ring
      · have hseg : seg s (v :: acc) vs = seg s acc (v :: vs) := by simp [seg, h]
        rw [ih (v :: acc) (hseg ▸ hge) (hseg ▸ hch) hvs, if_neg (List.cons_ne_nil _ _), hseg,
          if_neg h]

/-- Pieces of the cut are nonempty, start at `s + 1`, lie above `s`, and keep the steps. -/
theorem cut_mem (vs : List ℤ) : ∀ acc : List ℤ,
    (∀ x ∈ seg s acc vs, s ≤ x) → List.IsChain St (seg s acc vs) → (∀ x ∈ acc, x ≠ s) →
    (acc = [] ∨ acc.getLast? = some (s + 1)) →
    ∀ P ∈ cut s acc vs, P.head? = some (s + 1) ∧ (∀ x ∈ P, s + 1 ≤ x) ∧ List.IsChain St P ∧
      P.length ≤ acc.length + vs.length := by
  induction vs with
  | nil =>
    intro acc hge hch hne hhd P hP
    by_cases h : acc = []
    · subst h; simp [cut] at hP
    · simp only [cut, if_neg h, List.mem_singleton] at hP
      subst hP
      simp only [seg, if_neg h, List.append_nil] at hge hch
      refine ⟨?_, ?_, hch, by simp⟩
      · rcases hhd with h' | h'
        · exact absurd h' h
        · rw [List.head?_reverse]; exact h'
      · intro x hx
        have := hge x hx
        have := hne x (List.mem_reverse.1 hx)
        omega
  | cons v vs ih =>
    intro acc hge hch hne hhd P hP
    by_cases hv : v = s
    · subst hv
      simp only [cut, if_true, List.mem_append] at hP
      rcases hP with hP | hP
      · by_cases h : acc = []
        · subst h; simp at hP
        · simp only [if_neg h, List.mem_singleton] at hP
          subst hP
          simp only [seg, if_neg h] at hge hch
          refine ⟨?_, ?_, (List.isChain_append.1 hch).1, by simp⟩
          · rcases hhd with h' | h'
            · exact absurd h' h
            · rw [List.head?_reverse]; exact h'
          · intro x hx
            have := hge x (List.mem_append_left _ hx)
            have := hne x (List.mem_reverse.1 hx)
            omega
      · have hseg : seg v [] vs = v :: vs := by simp [seg]
        have hge' : ∀ x ∈ seg v [] vs, v ≤ x := by
          rw [hseg]; intro x hx
          by_cases h : acc = []
          · subst h; simp only [seg, if_true] at hge; exact hge x (by simp at hx ⊢; tauto)
          · simp only [seg, if_neg h] at hge; exact hge x (by simp at hx ⊢; tauto)
        have hch' : List.IsChain St (seg v [] vs) := by
          rw [hseg]
          by_cases h : acc = []
          · subst h; simp only [seg, if_true] at hch; exact (List.isChain_cons.1 hch).2
          · simp only [seg, if_neg h] at hch; exact (List.isChain_append.1 hch).2.1
        obtain ⟨a1, a2, a3, a4⟩ := ih [] hge' hch' (by simp) (Or.inl rfl) P hP
        exact ⟨a1, a2, a3, by simp at a4 ⊢; omega⟩
    · have hvs : ∀ x ∈ v :: acc, x ≠ s := by
        intro x hx; simp at hx; rcases hx with rfl | hx; exact hv; exact hne x hx
      simp only [cut, if_neg hv] at hP
      by_cases h : acc = []
      · subst h
        have hseg : seg s [v] vs = v :: vs := by simp [seg]
        simp only [seg, if_true] at hge hch
        have hge' : ∀ x ∈ seg s [v] vs, s ≤ x := by
          rw [hseg]; intro x hx; exact hge x (List.mem_cons_of_mem _ hx)
        have hch' : List.IsChain St (seg s [v] vs) := by
          rw [hseg]; exact (List.isChain_cons.1 hch).2
        have hv1 : v = s + 1 := by
          have := (List.isChain_cons_cons.1 hch).1
          have := hge v (by simp)
          simp only [St] at *; omega
        obtain ⟨a1, a2, a3, a4⟩ := ih [v] hge' hch' hvs (Or.inr (by simp [hv1])) P hP
        exact ⟨a1, a2, a3, by simp at a4 ⊢; omega⟩
      · have hseg : seg s (v :: acc) vs = seg s acc (v :: vs) := by simp [seg, h]
        have hhd' : (v :: acc) = [] ∨ (v :: acc).getLast? = some (s + 1) := by
          right
          rcases hhd with h' | h'
          · exact absurd h' h
          · rw [List.getLast?_cons, h']; rfl
        obtain ⟨a1, a2, a3, a4⟩ := ih (v :: acc) (hseg ▸ hge) (hseg ▸ hch) hvs hhd' P hP
        exact ⟨a1, a2, a3, by simp at a4 ⊢; omega⟩

end Cut

/-- **Hoft's count:** for a list whose consecutive entries differ by at most one and whose
first entry is its minimum, the program finds `1 + (number of up-steps)` subparts. -/
theorem hoftF_eq : ∀ f : ℕ, ∀ L : List ℤ, L ≠ [] → L.length ≤ f →
    (∀ x ∈ L, L.head? ≤ some x) → List.IsChain St L → hoftF f L = 1 + ups L := by
  intro f
  induction f with
  | zero => intro L hL hlen; exact absurd (List.length_eq_zero_iff.1 (by omega)) hL
  | succ f ih =>
    intro L hL hlen hmin hch
    obtain ⟨s, rest, rfl⟩ := List.exists_cons_of_ne_nil hL
    have hge : ∀ x ∈ s :: rest, s ≤ x := by
      intro x hx; have := hmin x hx; simpa using this
    simp only [hoftF]
    have hcut : cut s [] (s :: rest) = cut s [] rest := by simp [cut]
    have hseg : seg s [] rest = s :: rest := by simp [seg]
    rw [hcut]
    have hmem := cut_mem s rest [] (hseg ▸ hge) (hseg ▸ hch) (by simp) (Or.inl rfl)
    have hmap : (cut s [] rest).map (hoftF f) = (cut s [] rest).map (fun P => 1 + ups P) := by
      apply List.map_congr_left
      intro P hP
      obtain ⟨h1, h2, h3, h4⟩ := hmem P hP
      apply ih P (by rintro rfl; simp at h1) (by simp at hlen h4 ⊢; omega) _ h3
      intro x hx; rw [h1]; simpa using h2 x hx
    rw [hmap, cut_ups s rest [] (hseg ▸ hge) (hseg ▸ hch) (by simp), hseg]
    simp

/-! ## Deleting repeats keeps the up-steps -/

theorem destutter_props (m : ℤ) : ∀ (l : List ℤ) (a : ℤ), List.IsChain St (a :: l) →
    (∀ x ∈ a :: l, m ≤ x) →
    (l.destutter' (· ≠ ·) a).head? = some a ∧ List.IsChain St (l.destutter' (· ≠ ·) a) ∧
      (∀ x ∈ l.destutter' (· ≠ ·) a, m ≤ x) ∧ ups (l.destutter' (· ≠ ·) a) = ups (a :: l) := by
  intro l
  induction l with
  | nil => intro a _ hm; simp [List.destutter', ups]; exact hm a (by simp)
  | cons h l ih =>
    intro a hch hm
    have hch' := (List.isChain_cons_cons.1 hch).2
    have hm' : ∀ x ∈ h :: l, m ≤ x := fun x hx => hm x (by simp at hx ⊢; tauto)
    obtain ⟨i1, i2, i3, i4⟩ := ih h hch' hm'
    by_cases hah : a = h
    · subst hah
      rw [List.destutter'_cons, if_neg (by simp)]
      refine ⟨i1, i2, i3, ?_⟩
      rw [i4]; simp [ups]
    · rw [List.destutter'_cons, if_pos hah]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · obtain ⟨t, ht⟩ : ∃ t, l.destutter' (· ≠ ·) h = h :: t := by
          cases hd : l.destutter' (· ≠ ·) h with
          | nil => rw [hd] at i1; simp at i1
          | cons b t => rw [hd] at i1; simp at i1; exact ⟨t, by rw [i1]⟩
        rw [ht] at i2 ⊢
        exact List.isChain_cons_cons.2 ⟨(List.isChain_cons_cons.1 hch).1, i2⟩
      · intro x hx; simp at hx; rcases hx with rfl | hx; exact hm x (by simp); exact i3 x hx
      · obtain ⟨t, ht⟩ : ∃ t, l.destutter' (· ≠ ·) h = h :: t := by
          cases hd : l.destutter' (· ≠ ·) h with
          | nil => rw [hd] at i1; simp at i1
          | cons b t => rw [hd] at i1; simp at i1; exact ⟨t, by rw [i1]⟩
        rw [ht] at i4 ⊢
        simp only [ups] at i4 ⊢
        rw [i4]

/-- **Hoft's program after deleting repeats.** -/
theorem hoft_dedupe (L : List ℤ) (hL : L ≠ []) (hmin : ∀ x ∈ L, L.head? ≤ some x)
    (hch : List.IsChain St L) : hoft (dedupe L) = 1 + ups L := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hL
  have hm : ∀ x ∈ a :: l, a ≤ x := fun x hx => by simpa using hmin x hx
  obtain ⟨d1, d2, d3, d4⟩ := destutter_props a l a hch hm
  unfold hoft dedupe
  rw [List.destutter_cons', hoftF_eq _ _ (by rintro h; rw [h] at d1; simp at d1) le_rfl
    (by intro x hx; rw [d1]; simpa using d3 x hx) d2, d4]

end A400974H

namespace A400974H

open A400974W Finset

/-! ## The program applied to row `n` -/

/-- Row `n` of A249223 as a list `[w 1, …, w r]`. -/
def wrow (n : ℕ) : List ℤ := (List.range (rr n)).map (fun i => w n (i + 1))

/-- Row `n` of A262045: the palindrome `[w 1, …, w r, w r, …, w 1]`. -/
def urow (n : ℕ) : List ℤ := wrow n ++ (wrow n).reverse

/-- The part containing the centre of the row: extend from the middle (between the two copies of
`w r`) to the left and to the right while the widths are positive. -/
def crun (n : ℕ) : List ℤ :=
  (((urow n).take (rr n)).reverse.takeWhile (fun x => decide (0 < x))).reverse ++
    ((urow n).drop (rr n)).takeWhile (fun x => decide (0 < x))

/-- **A384230 by Hoft's program (A279387):** take the central part, delete the doubled centre
(the entry at index `length / 2`, as in `verify.py`), delete repeated consecutive widths, and
count the subparts.  An empty central part gives `0`. -/
def a384230P (n : ℕ) : ℕ := hoft (dedupe ((crun n).eraseIdx ((crun n).length / 2)))

theorem wrow_length (n : ℕ) : (wrow n).length = rr n := by simp [wrow]

/-- The half of the central part read from the centre outward. -/
def chalf (n : ℕ) : List ℤ := (wrow n).reverse.takeWhile (fun x => decide (0 < x))

theorem crun_eq (n : ℕ) : crun n = (chalf n).reverse ++ chalf n := by
  simp [crun, urow, chalf, List.take_append_of_le_length, wrow_length,
    List.drop_append_of_le_length]

theorem eraseIdx_mid (l : List ℤ) (x : ℤ) (m : List ℤ) :
    (l ++ x :: m).eraseIdx l.length = l ++ m := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-! ## Lists of consecutive values -/

theorem map_range_succ (g : ℕ → ℤ) (k : ℕ) :
    (List.range (k + 1)).map g = g 0 :: (List.range k).map (fun i => g (i + 1)) := by
  rw [List.range_succ_eq_map]; simp

theorem ups_map_range (g : ℕ → ℤ) : ∀ k : ℕ,
    (ups ((List.range (k + 1)).map g) : ℤ) =
      ∑ i ∈ range k, (if g (i + 1) = g i + 1 then 1 else 0) := by
  intro k
  induction k generalizing g with
  | zero => simp [ups]
  | succ k ih =>
    rw [map_range_succ, map_range_succ, Finset.sum_range_succ']
    simp only [ups]
    have := ih (fun i => g (i + 1))
    rw [map_range_succ] at this
    push_cast
    rw [this]
    split_ifs <;> simp <;> ring

theorem chain_map_range (g : ℕ → ℤ) (h : ∀ i, St (g i) (g (i + 1))) : ∀ k : ℕ,
    List.IsChain St ((List.range k).map g) := by
  intro k
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [map_range_succ]
    cases k with
    | zero => simp
    | succ k =>
      rw [map_range_succ]
      apply List.isChain_cons_cons.2
      refine ⟨h 0, ?_⟩
      have := ih (fun i => g (i + 1)) (fun i => h (i + 1))
      rw [map_range_succ] at this
      exact this

theorem takeWhile_map_range (p : ℤ → Bool) (g : ℕ → ℤ) : ∀ (r m : ℕ), m ≤ r →
    (∀ i < m, p (g i) = true) → (m < r → p (g m) = false) →
    ((List.range r).map g).takeWhile p = (List.range m).map g := by
  intro r
  induction r generalizing g with
  | zero => intro m hm _ _; rw [show m = 0 by omega]; simp
  | succ r ih =>
    intro m hm h1 h2
    rw [map_range_succ, List.takeWhile_cons]
    cases m with
    | zero => rw [h2 (by omega)]; simp
    | succ m =>
      rw [h1 0 (by omega), if_pos rfl, map_range_succ]
      congr 1
      exact ih (fun i => g (i + 1)) m (by omega) (fun i hi => h1 (i + 1) (by omega))
        (fun hm' => h2 (by omega))

theorem wrow_reverse (n : ℕ) :
    (wrow n).reverse = (List.range (rr n)).map (fun i => w n (rr n - i)) := by
  apply List.ext_getElem
  · simp [wrow]
  · intro i h1 h2
    simp only [wrow, List.length_reverse, List.length_map, List.length_range] at h1 h2
    simp only [wrow, List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    congr 1
    omega

/-! ## The width steps -/

theorem w_St (n k : ℕ) : St (w n k) (w n (k + 1)) := by
  have h := w_step n (k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  rcases T_le_one n (k + 1) with h0 | h0 <;> rw [h0] at h <;> split_ifs at h <;>
    simp only [St] <;> push_cast at h <;> omega

section Pos3

variable (n : ℕ) (hn : n ≠ 0) (hpos : 0 < f n (rr n))
include hn hpos

theorem w_pos_on (i : ℕ) (h1 : astart n ≤ i) (h2 : i ≤ rr n) : 0 < w n i := by
  obtain ⟨_, _, h3, _⟩ := astart_spec n hn hpos
  rw [w_eq_f n hn i (by have := rr_le n; omega)]
  exact_mod_cast h3 i h1 h2

theorem w_before : w n (astart n - 1) = 0 := by
  obtain ⟨hA1, _, _, h4⟩ := astart_spec n hn hpos
  rcases (show astart n = 1 ∨ 1 < astart n by omega) with h | h
  · rw [h]; rfl
  · rw [w_eq_f n hn _ (by have := rr_le n; have := (astart_spec n hn hpos).2.1; omega), h4 h]
    rfl

theorem T_astart : T n (astart n) = 1 := by
  obtain ⟨hA1, hAr, _, _⟩ := astart_spec n hn hpos
  have h := w_step n (astart n) hA1
  have hp := w_pos_on n hn hpos (astart n) le_rfl hAr
  rw [w_before n hn hpos] at h
  rcases T_le_one n (astart n) with h0 | h0
  · rw [h0] at h; split_ifs at h <;> simp at h <;> omega
  · exact h0

theorem w_astart : w n (astart n) = 1 := by
  obtain ⟨hA1, hAr, _, _⟩ := astart_spec n hn hpos
  have h := w_step n (astart n) hA1
  have hp := w_pos_on n hn hpos (astart n) le_rfl hAr
  rw [w_before n hn hpos, T_astart n hn hpos] at h
  split_ifs at h <;> push_cast at h <;> omega

theorem chalf_eq : chalf n =
    (List.range (rr n - astart n + 1)).map (fun i => w n (rr n - i)) := by
  obtain ⟨hA1, hAr, _, _⟩ := astart_spec n hn hpos
  unfold chalf
  rw [wrow_reverse]
  apply takeWhile_map_range _ _ _ _ (by omega)
  · intro i hi
    simp only [decide_eq_true_eq]
    exact w_pos_on n hn hpos _ (by omega) (by omega)
  · intro hm
    simp only [decide_eq_false_iff_not, not_lt]
    rw [show rr n - (rr n - astart n + 1) = astart n - 1 by omega, w_before n hn hpos]

theorem chalf_rev : (chalf n).reverse =
    (List.range (rr n - astart n + 1)).map (fun i => w n (astart n + i)) := by
  rw [chalf_eq n hn hpos]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    congr 1
    obtain ⟨hA1, hAr, _, _⟩ := astart_spec n hn hpos
    simp at h1; omega

/-- **The program equals the width model.** -/
theorem prog_eq_pos : (a384230P n : ℤ) = a384230 n := by
  obtain ⟨hA1, hAr, _, _⟩ := astart_spec n hn hpos
  obtain ⟨c, hc⟩ : ∃ c, rr n - astart n = c := ⟨_, rfl⟩
  have hC := chalf_eq n hn hpos
  have hCr := chalf_rev n hn hpos
  rw [hc] at hC hCr
  have hL : (crun n).eraseIdx ((crun n).length / 2) = (chalf n).reverse ++ (chalf n).tail := by
    rw [crun_eq]
    have hlen : ((chalf n).reverse ++ chalf n).length / 2 = (chalf n).reverse.length := by
      simp; omega
    rw [hlen]
    obtain ⟨x, t, ht⟩ : ∃ x t, chalf n = x :: t := by
      rw [hC, map_range_succ]; exact ⟨_, _, rfl⟩
    rw [ht, eraseIdx_mid]; rfl
  unfold a384230P
  rw [hL]
  have hT : (chalf n).tail = (List.range c).map (fun i => w n (rr n - 1 - i)) := by
    rw [hC, map_range_succ]
    simp only [List.tail_cons]
    apply List.map_congr_left; intro i _; congr 1; omega
  have hRev : (chalf n).reverse =
      (List.range c).map (fun i => w n (astart n + i)) ++ [w n (rr n)] := by
    rw [hCr, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil]
    rw [show astart n + c = rr n by omega]
  have hne : (chalf n).reverse ++ (chalf n).tail ≠ [] := by
    rw [hRev]; simp
  have hhead : ((chalf n).reverse ++ (chalf n).tail).head? = some 1 := by
    rw [hCr, map_range_succ]; simp [w_astart n hn hpos]
  have hmin : ∀ x ∈ (chalf n).reverse ++ (chalf n).tail,
      ((chalf n).reverse ++ (chalf n).tail).head? ≤ some x := by
    intro x hx
    rw [hhead]
    rw [hCr, hT, List.mem_append, List.mem_map, List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · simp at hi
      have := w_pos_on n hn hpos (astart n + i) (by omega) (by omega)
      simp; omega
    · simp at hi
      have := w_pos_on n hn hpos (rr n - 1 - i) (by omega) (by omega)
      simp; omega
  have hch : List.IsChain St ((chalf n).reverse ++ (chalf n).tail) := by
    rw [hRev, hT]
    apply List.isChain_append.2
    refine ⟨?_, chain_map_range _ (fun i => by
        by_cases hi : i + 1 < rr n
        · have := w_St n (rr n - 1 - (i + 1))
          rw [show rr n - 1 - (i + 1) + 1 = rr n - 1 - i by omega] at this
          exact ⟨this.2, this.1⟩
        · rw [show rr n - 1 - i = 0 by omega, show rr n - 1 - (i + 1) = 0 by omega]
          exact ⟨by omega, by omega⟩) _, ?_⟩
    · rw [← hRev, hCr]
      exact chain_map_range _ (fun i => by
        have := w_St n (astart n + i); rwa [show astart n + i + 1 = astart n + (i + 1) by ring] at this) _
    · intro x hx y hy
      simp only [List.getLast?_append, List.getLast?_singleton] at hx
      cases c with
      | zero => simp at hy
      | succ c =>
        rw [map_range_succ] at hy
        simp at hx hy
        rw [← hx, ← hy]
        have := w_St n (rr n - 1)
        rw [show rr n - 1 + 1 = rr n by omega] at this
        exact ⟨this.2, this.1⟩
  rw [hoft_dedupe _ hne hmin hch]
  have hsplit : (chalf n).reverse ++ (chalf n).tail =
      (List.range c).map (fun i => w n (astart n + i)) ++ w n (rr n) :: (chalf n).tail := by
    rw [hRev]; simp
  have hcons : w n (rr n) :: (chalf n).tail = chalf n := by
    rw [hC, map_range_succ]; simp
  rw [hsplit, ups_append, ← hRev, hcons, hCr, hC]
  push_cast
  rw [ups_map_range, ups_map_range, a384230_eq_steps n hn hpos]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, show rr n + 1 - astart n = c + 1 by omega,
    Finset.sum_range_succ', add_zero, T_astart n hn hpos]
  have hrefl : ∑ i ∈ range c, (if w n (rr n - (i + 1)) = w n (rr n - i) + 1 then (1 : ℤ) else 0) =
      ∑ i ∈ range c, (if w n (astart n + i) = w n (astart n + (i + 1)) + 1 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    simp at hi
    rw [show rr n - (c - 1 - i + 1) = astart n + i by omega,
      show rr n - (c - 1 - i) = astart n + (i + 1) by omega]
  rw [hrefl, ← Finset.sum_add_distrib]
  push_cast
  rw [add_comm (1 : ℤ)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := w_step n (astart n + (i + 1)) (by omega)
  rw [show astart n + (i + 1) - 1 = astart n + i by omega] at h
  rcases T_le_one n (astart n + (i + 1)) with h0 | h0 <;> rw [h0] at h ⊢ <;> split_ifs at h <;>
    push_cast at h ⊢ <;> split_ifs <;> omega

end Pos3

theorem prog_eq (n : ℕ) (hn : n ≠ 0) : a384230P n = a384230 n := by
  rcases Nat.eq_zero_or_pos (f n (rr n)) with h0 | hpos
  · have hw : ¬ 0 < w n (rr n) := by rw [w_eq_f n hn _ (rr_le n), h0]; simp
    have hC : chalf n = [] := by
      unfold chalf
      rw [wrow_reverse]
      have h1 := one_le_rr n hn
      obtain ⟨r', hr'⟩ : ∃ r', rr n = r' + 1 := ⟨rr n - 1, by omega⟩
      rw [hr', map_range_succ, List.takeWhile_cons]
      simp only [Nat.sub_zero, ← hr']
      rw [if_neg (by simpa using hw)]
    have : crun n = [] := by rw [crun_eq, hC]; rfl
    unfold a384230P
    rw [this]
    simp [a384230, hw, dedupe, hoft, hoftF]
  · exact_mod_cast prog_eq_pos n hn hpos

/-- **A400974 = A001511 · A384230, with A384230 given by Hoft's program.** -/
theorem main (n : ℕ) (hn : n ≠ 0) : a400974 n = (n.factorization 2 + 1) * a384230P n := by
  rw [prog_eq n hn]; exact A400974W.main n hn

end A400974H

#print axioms A400974H.prog_eq
#print axioms A400974H.main
