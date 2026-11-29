import Mathlib

/-!
# OEIS A401248 and A401249: Conjecture 1 (O. E. Pol, 2026)

A401248(n) = minimum number of terms in a 2-dense sublist of divisors of n;
A401249(n) = minimum number of odd terms in a 2-dense sublist of divisors of n.
Conjecture 1 of each entry: a(n) = A384222(n,1), resp. a(n) = A384225(n,1), i.e. the minimum is
attained by the first sublist.  Proved here: `oeis_A401248_conj1`, `oeis_A401249_conj1`.

Key fact (`first_le`): if `a` is the least element of a sublist and `D` is the first sublist,
then `d ↦ a·d` maps `D` injectively into the sublist of `a`.  Along the way: `D` is the set of
divisors of its largest element `L`, `gcd(L, n/L) = 1`, and every sublist start is coprime to `L`.

The 2-dense sublists are described through cuts as in A400974 / A400194: the definitions `Cut`,
`cuts`, `below`, `mem_cuts`, `odd_inj`, `card_closed` are copied verbatim from
`research/A400974/opus-c/lean/A400974Full.lean`; `blk`, `below_double`, `blk_closed`,
`blk_card` from `research/OEIS-B5/opus-a/lean/A400194.lean`.
-/

namespace A401248

open Finset

/-- `e < e'` are consecutive divisors of `n` with `e' > 2 e` (`Split` starts a new sublist). -/
def Cut (n e e' : ℕ) : Prop :=
  e ∣ n ∧ e' ∣ n ∧ e < e' ∧ (∀ g, g ∣ n → ¬ (e < g ∧ g < e')) ∧ 2 * e < e'

open Classical in
/-- All cuts of the divisor list of `n`. -/
noncomputable def cuts (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter (fun c => Cut n c.1 c.2)

open Classical in
/-- Cuts lying below the divisor `d` (they end at or before `d`). -/
noncomputable def below (n d : ℕ) : Finset (ℕ × ℕ) := (cuts n).filter (fun c => c.2 ≤ d)

theorem mem_cuts {n : ℕ} (hn : n ≠ 0) (c : ℕ × ℕ) : c ∈ cuts n ↔ Cut n c.1 c.2 := by
  unfold cuts
  simp only [mem_filter, mem_product, Nat.mem_divisors]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨⟨h.1, hn⟩, ⟨h.2.1, hn⟩⟩, h⟩

theorem pos_of_dvd {n x : ℕ} (hn : n ≠ 0) (h : x ∣ n) : 0 < x :=
  Nat.pos_of_ne_zero (by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd h))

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

open Classical in
/-- The 2-dense sublist containing the divisor `d`. -/
noncomputable def blk (n d : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d' => (below n d').card = (below n d).card)

/-- No cut separates `x` from `2x`. -/
lemma below_double (n x : ℕ) (hn : n ≠ 0) (h2 : 2 * x ∣ n) : below n (2 * x) = below n x := by
  have hx : x ∣ n := Nat.dvd_trans ⟨2, by ring⟩ h2
  ext c
  simp only [below, mem_filter]
  constructor
  · rintro ⟨hc, hle⟩
    refine ⟨hc, ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2', h3, h4, h5⟩ := (mem_cuts hn c).mp hc
    -- x is a divisor below c.2, so x ≤ c.1, hence c.2 > 2 c.1 ≥ 2x, contradiction
    have hxe : x ≤ c.1 := by
      by_contra h; push Not at h
      exact h4 x hx ⟨h, hlt⟩
    omega
  · rintro ⟨hc, hle⟩
    exact ⟨hc, by omega⟩

open Classical in
lemma blk_closed (n d : ℕ) (hn : n ≠ 0) :
    ∀ x, 2 * x ∣ n → (x ∈ blk n d ↔ 2 * x ∈ blk n d) := by
  intro x h2
  have hx : x ∣ n := Nat.dvd_trans ⟨2, by ring⟩ h2
  simp only [blk, mem_filter, Nat.mem_divisors, below_double n x hn h2]
  exact ⟨fun h => ⟨⟨h2, hn⟩, h.2⟩, fun h => ⟨⟨hx, hn⟩, h.2⟩⟩

lemma blk_card (n d : ℕ) (hn : n ≠ 0) :
    (blk n d).card = (n.factorization 2 + 1) * ((blk n d).filter Odd).card :=
  card_closed n hn (blk n d) (filter_subset _ _) (blk_closed n d hn)


/-! ### Cuts and chains -/

lemma pos_dvd {n x : ℕ} (hn : n ≠ 0) (h : x ∣ n) : 0 < x :=
  Nat.pos_of_ne_zero (by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd h))

/-- If no cut lies in `[x, y]` then `x` and `y` have the same cuts below. -/
lemma no_cut_same {n x y : ℕ} (hn : n ≠ 0) (hx : x ∣ n) (hxy : x ≤ y)
    (h : ∀ e e', Cut n e e' → x ≤ e → e' ≤ y → False) : below n y = below n x := by
  ext c
  simp only [below, mem_filter]
  constructor
  · rintro ⟨hc, hle⟩
    refine ⟨hc, ?_⟩
    by_contra hlt
    push Not at hlt
    have hcut := (mem_cuts hn c).mp hc
    have hxe : x ≤ c.1 := by
      by_contra h'; push Not at h'
      exact hcut.2.2.2.1 x hx ⟨h', hlt⟩
    exact h c.1 c.2 hcut hxe hle
  · rintro ⟨hc, hle⟩; exact ⟨hc, by omega⟩

/-- A 2-dense chain of divisors from `x` to `y` contains no cut. -/
lemma chain_no_cut {n : ℕ} (T : Finset ℕ) (hT : ∀ t ∈ T, t ∣ n) {x y : ℕ} (hx : x ∈ T)
    (hdense : ∀ t ∈ T, t < y → ∃ t' ∈ T, t < t' ∧ t' ≤ 2 * t) :
    ∀ e e', Cut n e e' → x ≤ e → e' ≤ y → False := by
  intro e e' hc hxe hey
  have hne : (T.filter (· ≤ e)).Nonempty := ⟨x, mem_filter.mpr ⟨hx, hxe⟩⟩
  set t := (T.filter (· ≤ e)).max' hne with ht
  have htm := (T.filter (· ≤ e)).max'_mem hne
  rw [← ht, mem_filter] at htm
  obtain ⟨t', ht'T, htt', ht'2⟩ := hdense t htm.1 (by have := hc.2.2.1; omega)
  have hte : e < t' := by
    by_contra h'; push Not at h'
    have := (T.filter (· ≤ e)).le_max' t' (mem_filter.mpr ⟨ht'T, h'⟩)
    rw [← ht] at this; omega
  exact hc.2.2.2.1 t' (hT t' ht'T) ⟨hte, by have := hc.2.2.2.2; omega⟩

/-! ### The first sublist -/

section first
variable {n : ℕ} (hn : n ≠ 0)
include hn

lemma below_one : below n 1 = ∅ := by
  ext c
  simp only [below, mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hc hle
  have hcut := (mem_cuts hn c).mp hc
  have := pos_dvd hn hcut.1
  have := hcut.2.2.2.2
  omega

open Classical in
lemma mem_D (d : ℕ) : d ∈ blk n 1 ↔ d ∣ n ∧ below n d = ∅ := by
  simp only [blk, mem_filter, Nat.mem_divisors, below_one hn, card_empty, card_eq_zero]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hn⟩, h.2⟩⟩

lemma one_mem_D : 1 ∈ blk n 1 := (mem_D hn 1).mpr ⟨one_dvd n, below_one hn⟩

lemma D_down {d d' : ℕ} (hd : d ∈ blk n 1) (hd' : d' ∣ n) (hle : d' ≤ d) : d' ∈ blk n 1 := by
  rw [mem_D hn] at hd ⊢
  refine ⟨hd', ?_⟩
  rw [eq_empty_iff_forall_notMem]
  intro c hc
  have : c ∈ below n d := by
    simp only [below, mem_filter] at hc ⊢; exact ⟨hc.1, by omega⟩
  rw [hd.2] at this; exact Finset.notMem_empty c this

/-- `L` = the largest element of the first sublist. -/
noncomputable def Lmax : ℕ := (blk n 1).max' ⟨1, one_mem_D hn⟩

lemma L_mem : Lmax hn ∈ blk n 1 := (blk n 1).max'_mem _
lemma le_L {d : ℕ} (hd : d ∈ blk n 1) : d ≤ Lmax hn := (blk n 1).le_max' d hd
lemma L_dvd : Lmax hn ∣ n := ((mem_D hn _).mp (L_mem hn)).1

lemma D_of_le {d : ℕ} (hd : d ∣ n) (hle : d ≤ Lmax hn) : d ∈ blk n 1 :=
  D_down hn (L_mem hn) hd hle

/-- No divisor of `n` lies in `(L, 2L]`. -/
lemma D_gap {y : ℕ} (hy : y ∣ n) (h1 : Lmax hn < y) (h2 : y ≤ 2 * Lmax hn) : False := by
  have hyD : y ∈ blk n 1 := by
    rw [mem_D hn]
    refine ⟨hy, ?_⟩
    rw [eq_empty_iff_forall_notMem]
    intro c hc
    simp only [below, mem_filter] at hc
    have hcut := (mem_cuts hn c).mp hc.1
    by_cases hcL : c.2 ≤ Lmax hn
    · have : c ∈ below n (Lmax hn) := by simp only [below, mem_filter]; exact ⟨hc.1, hcL⟩
      rw [((mem_D hn _).mp (L_mem hn)).2] at this; exact Finset.notMem_empty c this
    · push Not at hcL
      have hLe : Lmax hn ≤ c.1 := by
        by_contra h'; push Not at h'
        exact hcut.2.2.2.1 _ (L_dvd hn) ⟨h', hcL⟩
      have := hcut.2.2.2.2
      omega
  have := le_L hn hyD; omega

lemma D_dense {t : ℕ} (ht : t ∈ blk n 1) (htL : t < Lmax hn) :
    ∃ t' ∈ blk n 1, t < t' ∧ t' ≤ 2 * t := by
  have htn := ((mem_D hn t).mp ht).1
  have hne : (n.divisors.filter (t < ·)).Nonempty :=
    ⟨Lmax hn, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨L_dvd hn, hn⟩, htL⟩⟩
  set t' := (n.divisors.filter (t < ·)).min' hne with ht'
  have hm := (n.divisors.filter (t < ·)).min'_mem hne
  rw [← ht', mem_filter, Nat.mem_divisors] at hm
  have hmin : ∀ g, g ∣ n → t < g → t' ≤ g := fun g hg htg => by
    rw [ht']; exact (n.divisors.filter (t < ·)).min'_le g
      (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg, hn⟩, htg⟩)
  have ht'L : t' ≤ Lmax hn := hmin _ (L_dvd hn) htL
  refine ⟨t', D_of_le hn hm.1.1 ht'L, hm.2, ?_⟩
  by_contra hbig; push Not at hbig
  have hcut : Cut n t t' := ⟨htn, hm.1.1, hm.2,
    fun g hg hgt => by have := hmin g hg hgt.1; omega, hbig⟩
  have : (t, t') ∈ below n (Lmax hn) := by
    simp only [below, mem_filter]; exact ⟨(mem_cuts hn (t, t')).mpr hcut, ht'L⟩
  rw [((mem_D hn _).mp (L_mem hn)).2] at this; exact Finset.notMem_empty _ this

lemma D_pred {t : ℕ} (ht : t ∈ blk n 1) (h1 : 1 < t) :
    ∃ e ∈ blk n 1, e < t ∧ t ≤ 2 * e := by
  have hne : ((blk n 1).filter (· < t)).Nonempty := ⟨1, mem_filter.mpr ⟨one_mem_D hn, h1⟩⟩
  set e := ((blk n 1).filter (· < t)).max' hne with he
  have hm := ((blk n 1).filter (· < t)).max'_mem hne
  rw [← he, mem_filter] at hm
  obtain ⟨t', ht'D, het', ht'2⟩ := D_dense hn hm.1 (by have := le_L hn ht; omega)
  refine ⟨e, hm.1, hm.2, ?_⟩
  by_contra h'; push Not at h'
  have : t' ≤ e := by
    rw [he]; exact ((blk n 1).filter (· < t)).le_max' t' (mem_filter.mpr ⟨ht'D, by omega⟩)
  omega

/-- If `e ∣ L` and `e < p ≤ 2e`, then `pL ∤ n` (else `pL/e ∈ (L, 2L]`). -/
lemma no_pL {p e : ℕ} (he : e ∣ Lmax hn) (he0 : 0 < e) (h1 : e < p) (h2 : p ≤ 2 * e) :
    ¬ p * Lmax hn ∣ n := by
  intro hpL
  have hepL : e ∣ p * Lmax hn := dvd_mul_of_dvd_right he p
  obtain ⟨w, hw⟩ := hepL
  have hL0 : 0 < Lmax hn := pos_dvd hn (L_dvd hn)
  have hwn : w ∣ n := Nat.dvd_trans ⟨e, by rw [hw]; ring⟩ hpL
  have hw1 : Lmax hn < w := by nlinarith
  have hw2 : w ≤ 2 * Lmax hn := by nlinarith
  exact D_gap hn hwn hw1 hw2

/-- Every element of the first sublist divides `L`. -/
lemma D_dvd_L : ∀ d ∈ blk n 1, d ∣ Lmax hn := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd
  by_contra hnd
  have hdn := ((mem_D hn d).mp hd).1
  have hd0 := pos_dvd hn hdn
  set g := Nat.gcd d (Lmax hn) with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hd0
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left d (Lmax hn)
  rw [← hg] at hk
  have hk1 : k ≠ 1 := by intro h; rw [h, mul_one] at hk; exact hnd (hk ▸ Nat.gcd_dvd_right _ _)
  have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
  set p := k.minFac
  have hp := Nat.minFac_prime hk1
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hud : g * p ∣ d := by rw [hk]; exact Nat.mul_dvd_mul_left g hpk
  have hule : g * p ≤ d := Nat.le_of_dvd hd0 hud
  have huD : g * p ∈ blk n 1 := D_down hn hd (Nat.dvd_trans hud hdn) hule
  have hunL : ¬ g * p ∣ Lmax hn := by
    intro h
    have : g * p ∣ g := by rw [hg]; exact Nat.dvd_gcd hud h
    have := Nat.le_of_dvd hg0 this
    have := hp.two_le; nlinarith
  have hud' : g * p = d := by
    by_contra hne
    exact hunL (ih (g * p) (lt_of_le_of_ne hule hne) huD)
  -- lcm(d, L) = p * L divides n
  have hlcm : Nat.lcm d (Lmax hn) = p * Lmax hn := by
    have h1 := Nat.gcd_mul_lcm d (Lmax hn)
    rw [← hg, ← hud'] at h1
    have : g * Nat.lcm (g * p) (Lmax hn) = g * (p * Lmax hn) := by rw [h1]; ring
    rw [hud'] at this
    exact Nat.eq_of_mul_eq_mul_left hg0 this
  have hpLn : p * Lmax hn ∣ n := hlcm ▸ Nat.lcm_dvd hdn (L_dvd hn)
  have hpD : p ∈ blk n 1 :=
    D_down hn hd (Nat.dvd_trans (hud' ▸ dvd_mul_left p g) hdn)
      (by rw [← hud']; exact Nat.le_mul_of_pos_left p hg0)
  obtain ⟨e, heD, hep, hpe⟩ := D_pred hn hpD hp.one_lt
  have hed : e < d := by
    have : p ≤ d := by rw [← hud']; exact Nat.le_mul_of_pos_left p hg0
    omega
  have heL := ih e hed heD
  exact no_pL hn heL (pos_dvd hn ((mem_D hn e).mp heD).1) hep hpe hpLn

/-- `gcd(L, n/L) = 1`. -/
lemma L_coprime : Nat.Coprime (Lmax hn) (n / Lmax hn) := by
  apply Nat.coprime_of_dvd
  intro p hp hpL hpM
  have hpLn : p * Lmax hn ∣ n := by
    have := Nat.mul_dvd_mul_left (Lmax hn) hpM
    rwa [Nat.mul_div_cancel' (L_dvd hn), mul_comm] at this
  have hpD : p ∈ blk n 1 :=
    D_of_le hn (Nat.dvd_trans hpL (L_dvd hn)) (Nat.le_of_dvd (pos_dvd hn (L_dvd hn)) hpL)
  obtain ⟨e, heD, hep, hpe⟩ := D_pred hn hpD hp.one_lt
  exact no_pL hn (D_dvd_L hn e heD) (pos_dvd hn ((mem_D hn e).mp heD).1) hep hpe hpLn

open Classical in
/-- **Key lemma**: the first sublist is not longer than any other sublist. -/
theorem first_le (x : ℕ) (hx : x ∣ n) : (blk n 1).card ≤ (blk n x).card := by
  have hxb : x ∈ blk n x := by
    simp [blk, Nat.mem_divisors, hx, hn]
  have hne : (blk n x).Nonempty := ⟨x, hxb⟩
  set a := (blk n x).min' hne with ha
  have haB : a ∈ blk n x := by rw [ha]; exact (blk n x).min'_mem hne
  have han : a ∣ n := by
    simp only [blk, mem_filter, Nat.mem_divisors] at haB; exact haB.1.1
  have ha0 := pos_dvd hn han
  have hblk : ∀ y, y ∣ n → below n y = below n a → y ∈ blk n x := by
    intro y hy hyb
    simp only [blk, mem_filter, Nat.mem_divisors] at haB ⊢
    exact ⟨⟨hy, hn⟩, by rw [hyb]; exact haB.2⟩
  set L := Lmax hn
  set M := n / L
  have hLM : L * M = n := Nat.mul_div_cancel' (L_dvd hn)
  have hcop := L_coprime hn
  -- the start `a` is coprime to `L`
  have haL : Nat.Coprime a L := by
    by_contra hnc
    set g := Nat.gcd a L
    have hg1 : 1 < g := by
      have : g ≠ 1 := hnc
      have : 0 < g := Nat.gcd_pos_of_pos_left _ ha0
      omega
    set h := Nat.gcd a M
    have hgh : a = g * h := by
      have := Nat.Coprime.gcd_mul a hcop
      rw [hLM, Nat.gcd_eq_left han] at this
      exact this
    have hh0 : 0 < h := Nat.gcd_pos_of_pos_left _ ha0
    have hgD : g ∈ blk n 1 :=
      D_of_le hn (Nat.dvd_trans (Nat.gcd_dvd_right a L) (L_dvd hn))
        (Nat.le_of_dvd (pos_dvd hn (L_dvd hn)) (Nat.gcd_dvd_right a L))
    obtain ⟨e, heD, heg, hge⟩ := D_pred hn hgD hg1
    have heL : e ∣ L := D_dvd_L hn e heD
    have hhM : h ∣ M := Nat.gcd_dvd_right a M
    have hy : h * e ∣ n := by
      rw [← hLM, mul_comm L M]
      exact Nat.mul_dvd_mul hhM heL
    have hya : h * e < a := by rw [hgh]; nlinarith
    have hay : a ≤ 2 * (h * e) := by rw [hgh]; nlinarith
    have hsame : below n a = below n (h * e) :=
      no_cut_same hn hy hya.le (fun c1 c2 hc h1 h2 => by have := hc.2.2.2.2; omega)
    have hyB := hblk (h * e) hy hsame.symm
    have := (blk n x).min'_le (h * e) hyB
    rw [← ha] at this; omega
  -- the map d ↦ a d
  have hmap : ∀ d ∈ blk n 1, a * d ∈ blk n x := by
    intro d hd
    have hdL := D_dvd_L hn d hd
    have hdn := ((mem_D hn d).mp hd).1
    have had : a * d ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.coprime_dvd_right hdL haL) han hdn
    apply hblk _ had
    have hd0 := pos_dvd hn hdn
    refine no_cut_same hn han (Nat.le_mul_of_pos_right a hd0) ?_
    refine chain_no_cut ((blk n 1).image (a * ·)) ?_ (mem_image.mpr ⟨1, one_mem_D hn, mul_one a⟩) ?_
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (Nat.Coprime.coprime_dvd_right (D_dvd_L hn u hu) haL) han ((mem_D hn u).mp hu).1
    · intro t ht htd
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      have hud : u < d := lt_of_mul_lt_mul_left htd (Nat.zero_le a)
      obtain ⟨u', hu'D, huu', hu'2⟩ := D_dense hn hu (lt_of_lt_of_le hud (le_L hn hd))
      exact ⟨a * u', mem_image.mpr ⟨u', hu'D, rfl⟩, Nat.mul_lt_mul_of_pos_left huu' ha0,
        by nlinarith⟩
  have hinj : Set.InjOn (a * ·) (blk n 1 : Set ℕ) :=
    fun d1 _ d2 _ h => Nat.eq_of_mul_eq_mul_left ha0 h
  calc (blk n 1).card = ((blk n 1).image (a * ·)).card := (card_image_of_injOn hinj).symm
    _ ≤ (blk n x).card := card_le_card (fun y hy => by
        obtain ⟨d, hd, rfl⟩ := mem_image.mp hy; exact hmap d hd)

end first

/-! ### The entries -/

/-- A401248: minimum number of terms in a 2-dense sublist of divisors of `n`. -/
noncomputable def a401248 (n : ℕ) : ℕ := sInf {k | ∃ d ∈ n.divisors, k = (blk n d).card}

open Classical in
/-- A401249: minimum number of odd terms in a 2-dense sublist of divisors of `n`. -/
noncomputable def a401249 (n : ℕ) : ℕ := sInf {k | ∃ d ∈ n.divisors, k = ((blk n d).filter Odd).card}

/-- A384222(n,1): number of terms of the first 2-dense sublist (the one containing 1). -/
noncomputable def A384222_first (n : ℕ) : ℕ := (blk n 1).card

open Classical in
/-- A384225(n,1): number of odd terms of the first 2-dense sublist. -/
noncomputable def A384225_first (n : ℕ) : ℕ := ((blk n 1).filter Odd).card

/-- **A401248, Conjecture 1**: `a(n) = A384222(n,1)`. -/
theorem oeis_A401248_conj1 (n : ℕ) (hn : n ≠ 0) : a401248 n = A384222_first n := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩, rfl⟩
  · apply le_csInf (s := {k | ∃ d ∈ n.divisors, k = (blk n d).card})
      ⟨(blk n 1).card, 1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩, rfl⟩
    rintro k ⟨d, hd, rfl⟩
    exact first_le hn d (Nat.dvd_of_mem_divisors hd)

open Classical in
/-- **A401249, Conjecture 1**: `a(n) = A384225(n,1)`. -/
theorem oeis_A401249_conj1 (n : ℕ) (hn : n ≠ 0) : a401249 n = A384225_first n := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩, rfl⟩
  · apply le_csInf (s := {k | ∃ d ∈ n.divisors, k = ((blk n d).filter Odd).card})
      ⟨((blk n 1).filter Odd).card, 1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩, rfl⟩
    rintro k ⟨d, hd, rfl⟩
    have h := first_le hn d (Nat.dvd_of_mem_divisors hd)
    rw [blk_card n 1 hn, blk_card n d hn] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.succ_pos _)

end A401248

#print axioms A401248.oeis_A401248_conj1
#print axioms A401248.oeis_A401249_conj1
