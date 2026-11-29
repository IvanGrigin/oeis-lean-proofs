import Mathlib

/-!
# OEIS A400194 and A400195 (2-dense sublists of divisors, O. E. Pol 2026)

A400194(n) = maximum number of terms in a 2-dense sublist of divisors of n,
A400195(n) = maximum number of odd terms in a 2-dense sublist of divisors of n.
Conjecture in A400195 (and formula in A400194, whose entry already sketches a proof):
A400194(n) = A001511(n) · A400195(n).  Proved here: `oeis_A400194_A400195`.

The 2-dense sublists (`Split[Divisors[n], #2 <= 2 # &]`) are described through *cuts*
(consecutive divisors e < e' with e' > 2e): the sublist of a divisor d consists of the divisors
with the same number of cuts below.  The definitions `Cut`, `cuts`, `below`, `mem_cuts`,
`pos_of_dvd`, `odd_inj`, `card_closed` are copied verbatim from
`research/A400974/opus-c/lean/A400974Full.lean` (A400974 work of Opus B / Opus C).
-/

namespace A400194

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

/-- A400194: maximum number of terms in a 2-dense sublist of divisors of `n`. -/
noncomputable def a400194 (n : ℕ) : ℕ := n.divisors.sup (fun d => (blk n d).card)

open Classical in
/-- A400195: maximum number of odd terms in a 2-dense sublist of divisors of `n`. -/
noncomputable def a400195 (n : ℕ) : ℕ := n.divisors.sup (fun d => ((blk n d).filter Odd).card)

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

/-- **A400194(n) = A001511(n) · A400195(n)**, with A001511(n) = v₂(n) + 1. -/
theorem oeis_A400194_A400195 (n : ℕ) (hn : n ≠ 0) :
    a400194 n = (n.factorization 2 + 1) * a400195 n := by
  unfold a400194 a400195
  rw [Finset.sup_congr rfl (fun d _ => blk_card n d hn)]
  set c := n.factorization 2 + 1
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    exact Nat.mul_le_mul_left c (Finset.le_sup (f := fun d => ((blk n d).filter Odd).card) hd)
  · obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup n.divisors
      ⟨1, Nat.one_mem_divisors.mpr hn⟩ (fun d => ((blk n d).filter Odd).card)
    rw [hmax]
    exact Finset.le_sup (f := fun d => c * ((blk n d).filter Odd).card) hd

end A400194

#print axioms A400194.oeis_A400194_A400195
