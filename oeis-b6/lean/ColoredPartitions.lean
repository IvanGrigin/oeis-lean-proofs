import Mathlib

/-!
# OEIS A387957, A389343, A390208, A390217, A392002 (coloured partitions)

Each entry counts partitions of `n` whose parts are coloured by `{0, …, m-1}` (a multiset of pairs
(part, colour), see the examples in A387957) with colour sum `≡ r (mod m)`:

| entry   | m | r | conjectured g.f. |
|---------|---|---|------------------|
| A392002 | 2 | 1 | (1/2)(∏(1-x^j)^{-2} − ∏(1-x^{2j})^{-1}) |
| A389343 | 3 | 0 | (1/3)(∏(1-x^j)^{-3} + 2∏(1-x^{3j})^{-1}) |
| A390208 | 3 | 1 | (1/3)(∏(1-x^j)^{-3} − ∏(1-x^{3j})^{-1}); same for r = 2 |
| A390217 | 4 | 0 | (1/4)(∏(1-x^j)^{-4} + ∏(1-x^{2j})^{-2} + 2∏(1-x^{4j})^{-1}) |
| A387957 | 4 | 1 | (1/4)(∏(1-x^j)^{-4} − ∏(1-x^{2j})^{-2}); same for r = 3 |

Definitions in the entries' language (section "Bridge"): `IsColPart m n M` (a multiset `M` of pairs
(part, colour) with positive parts summing to `n`), `Aentry m r n`, `Nentry k n` (all coloured
partitions), `Dentry d k n` (all parts divisible by `d`).  `gf_Dentry` proves that `Dentry d k`
has generating function `∏_{j≥1}(1 - x^{dj})^{-k}` and `gf_Nentry` that `Nentry k` has
`∏_{j≥1}(1 - x^j)^{-k}` (via `Nentry_eq_Dentry_one`), so the final
theorems `A392002 … A387957` are exactly the conjectured g.f. identities, coefficientwise.

Proof: the coloured partitions are put in bijection (`Φ`, `card_entry`) with colour vectors
`(λ_0, …, λ_{m-1})` of partitions (`CP m n`); the colour sum becomes `∑ c·ℓ(λ_c)`.  For a
primitive `d`-th root of unity `w`, `d ∣ m`, the key identity `sum_pow_colorSum`
`∑_τ w^{colour sum} = Dentry d (m/d) n` follows from `∏_{c<m}(1 - w^c T) = (1 - T^d)^{m/d}` and
Euler's product (`Nat.Partition.genFun`, Mathlib).  The roots-of-unity filter `filter_eq` then
gives `m·a(n) = ∑_{k<m} ζ^{-rk} ∑_τ ζ^{k·(colour sum)}`, evaluated with `ζ = -1, e^{2πi/3}, i`.
-/

open Finset PowerSeries
open PowerSeries.WithPiTopology

namespace ColoredPartitions

/-- An `m`-colored partition of `n`: a size vector `s` with `∑ s = n` and, for each colour `c`,
a partition `λ_c ⊢ s c` (the parts of colour `c`). -/
abbrev CPt (m : ℕ) := Σ s : Fin m →₀ ℕ, ∀ c, Nat.Partition (s c)

def CP (m n : ℕ) : Finset (CPt m) := (univ.finsuppAntidiag n).sigma (fun _ => univ)

/-- Sum of colours: a part of colour `c` contributes `c`. -/
def colorSum {m : ℕ} (τ : CPt m) : ℕ := ∑ c : Fin m, (c : ℕ) * (τ.2 c).parts.card

variable {K : Type*} [Field K]

theorem coeff_prod_mk (m n : ℕ) (W : Fin m → ∀ k, Nat.Partition k → K) :
    coeff n (∏ c, PowerSeries.mk (fun k => ∑ μ : Nat.Partition k, W c k μ)) =
    ∑ τ ∈ CP m n, ∏ c, W c (τ.1 c) (τ.2 c) := by
  classical
  rw [coeff_prod, CP, sum_sigma]
  apply sum_congr rfl
  intro s _
  simp only [coeff_mk]
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- `Q y = ∑_n (∑_{μ ⊢ n} y^{ℓ(μ)}) X^n`. -/
noncomputable def Q (y : K) : K⟦X⟧ := PowerSeries.mk (fun k => ∑ μ : Nat.Partition k, y ^ μ.parts.card)

theorem Q_eq_genFun (y : K) : Q y = Nat.Partition.genFun (fun _ c => y ^ c) := by
  ext n
  simp only [Q, coeff_mk, Nat.Partition.coeff_genFun]
  apply sum_congr rfl
  intro μ _
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp only [Multiset.toFinsupp_apply]
  rw [prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq]

/-- `∏_{c<d} (1 - w^c T) = 1 - T^d` for a primitive `d`-th root of unity `w`. -/
theorem prod_range_one_sub {w : K} {d : ℕ} (hw : IsPrimitiveRoot w d) (hd : 0 < d) (T : K⟦X⟧) :
    ∏ c ∈ range d, (1 - C (w ^ c) * T) = 1 - T ^ d := by
  classical
  have hw' : IsPrimitiveRoot (C w : K⟦X⟧) d := hw.map_of_injective (f := C) (C_injective)
  have h := hw'.pow_sub_pow_eq_prod_sub_mul (1 : K⟦X⟧) T hd
  rw [one_pow] at h
  rw [h]
  symm
  rw [Finset.prod_eq_multiset_prod]
  have hval : (Polynomial.nthRootsFinset d (1 : K⟦X⟧)).val = Polynomial.nthRoots d (1 : K⟦X⟧) := by
    rw [Polynomial.nthRootsFinset]
    convert Multiset.toFinset_val _
    exact (Multiset.dedup_eq_self.2 hw'.nthRoots_one_nodup).symm
  rw [hval, hw'.nthRoots_eq (one_pow d), Multiset.map_map, ← Finset.range_val,
    ← Finset.prod_eq_multiset_prod]
  apply Finset.prod_congr rfl
  intro c _
  simp [map_pow]

/-- `∏_{c<m} (1 - w^c T) = (1 - T^d)^{m/d}` when `d ∣ m`. -/
theorem prod_fin_one_sub {w : K} {d m : ℕ} (hw : IsPrimitiveRoot w d) (hd : 0 < d) (hdm : d ∣ m)
    (T : K⟦X⟧) : ∏ c : Fin m, (1 - C (w ^ (c : ℕ)) * T) = (1 - T ^ d) ^ (m / d) := by
  obtain ⟨q, rfl⟩ := hdm
  rw [Fin.prod_univ_eq_prod_range (fun c => 1 - C (w ^ c) * T), Nat.mul_div_cancel_left _ hd]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, prod_range_add, ih, pow_succ]
    congr 1
    rw [← prod_range_one_sub hw hd T]
    apply Finset.prod_congr rfl
    intro c _
    rw [pow_add, pow_mul, hw.pow_eq_one, one_pow, one_mul]

section Top
variable [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]

theorem multipliable_one_add {f : ℕ → K⟦X⟧} (hf : ∀ i, (i + 1 : ℕ) ≤ (f i).order) :
    Multipliable (fun i => 1 + f i) := by
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr (fun n ↦ Filter.eventually_atTop.mpr ⟨n, ?_⟩)
  intro i hi
  exact lt_of_lt_of_le (by norm_cast; omega) (hf i)

theorem multipliable_one_sub_C_mul (y : K) :
    Multipliable (fun i : ℕ => (1 : K⟦X⟧) - C y * X ^ (i + 1)) := by
  simp_rw [sub_eq_add_neg]
  apply multipliable_one_add
  intro i
  rw [order_neg]
  exact le_trans (by rw [order_X_pow]) (le_order_mul _ _ |>.trans' (le_add_self))

theorem factor_eq (y : K) (k : ℕ) (hk : 0 < k) :
    (1 + ∑' j : ℕ, y ^ (j + 1) • X ^ (k * (j + 1)) : K⟦X⟧) = ∑' j : ℕ, (C y * X ^ k) ^ j := by
  have h0 : constantCoeff (C y * X ^ k : K⟦X⟧) = 0 := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
    simp
  have hs := summable_pow_of_constantCoeff_eq_zero h0
  rw [hs.tsum_eq_zero_add, pow_zero]
  congr 1
  apply tsum_congr
  intro j
  rw [mul_pow, ← map_pow, ← pow_mul, smul_eq_C_mul]

theorem Q_mul_tprod (y : K) : Q y * ∏' i : ℕ, (1 - C y * X ^ (i + 1)) = 1 := by
  have hm := Nat.Partition.multipliable_genFun (R := K) (fun _ c => y ^ c)
  rw [Q_eq_genFun, Nat.Partition.genFun_eq_tprod, ← hm.tprod_mul (multipliable_one_sub_C_mul y)]
  refine Eq.trans (tprod_congr (fun i => ?_)) (tprod_one (α := K⟦X⟧) (β := ℕ))
  have h0 : constantCoeff (C y * X ^ (i + 1) : K⟦X⟧) = 0 := by simp
  rw [factor_eq y (i + 1) (by omega), tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0]

/-- `R_d = ∑_n #{μ ⊢ n : all parts divisible by d} X^n`. -/
noncomputable def Rd (d : ℕ) : K⟦X⟧ :=
  PowerSeries.mk (fun k => ∑ μ : Nat.Partition k, if ∀ x ∈ μ.parts, d ∣ x then (1 : K) else 0)

theorem Rd_eq (d : ℕ) : (Rd d : K⟦X⟧) =
    ∏' i : ℕ, if d ∣ i + 1 then ∑' j : ℕ, X ^ ((i + 1) * j) else 1 := by
  rw [← Nat.Partition.powerSeriesMk_card_restricted_eq_tprod K (d ∣ ·)]
  ext n
  simp [Rd, Nat.Partition.restricted, Finset.sum_boole]

theorem tprod_reindex {d : ℕ} (hd : 0 < d) :
    ∏' i : ℕ, ((1 : K⟦X⟧) - X ^ ((i + 1) * d)) =
    ∏' i : ℕ, (if d ∣ i + 1 then (1 : K⟦X⟧) - X ^ (i + 1) else 1) := by
  symm
  refine tprod_eq_tprod_of_ne_one_bij (fun i ↦ (i.val + 1) * d - 1) ?_ ?_ ?_
  · intro a b h
    simp only at h
    have ha : 1 ≤ (a.val + 1) * d := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hb : 1 ≤ (b.val + 1) * d := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : (a.val + 1) * d = (b.val + 1) * d := by omega
    exact Subtype.ext (by have := Nat.eq_of_mul_eq_mul_right hd this; omega)
  · intro i hi
    simp only [Function.mem_mulSupport, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    obtain ⟨⟨j, hj⟩, _⟩ := hi
    have hj0 : j ≠ 0 := by rintro rfl; omega
    refine ⟨⟨j - 1, ?_⟩, ?_⟩
    · simp only [Function.mem_mulSupport, ne_eq, sub_eq_self, pow_eq_zero_iff', X_ne_zero,
        false_and, not_false_eq_true]
    · simp only
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj0)]
      rw [mul_comm] at hj; omega
  · intro i
    have h1 : 1 ≤ (i.val + 1) * d := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : (i.val + 1) * d - 1 + 1 = (i.val + 1) * d := by omega
    simp only [this]
    rw [if_pos (Dvd.intro_left _ rfl)]

theorem multipliable_ite (d : ℕ) :
    Multipliable (fun i : ℕ => if d ∣ i + 1 then (1 : K⟦X⟧) - X ^ (i + 1) else 1) := by
  have : (fun i : ℕ => if d ∣ i + 1 then (1 : K⟦X⟧) - X ^ (i + 1) else 1) =
      fun i => 1 + (if d ∣ i + 1 then -X ^ (i + 1) else 0) := by
    funext i; split_ifs <;> ring
  rw [this]
  apply multipliable_one_add
  intro i
  split_ifs
  · rw [order_neg, order_X_pow]
  · simp

theorem Rd_mul_tprod {d : ℕ} (hd : 0 < d) :
    (Rd d : K⟦X⟧) * ∏' i : ℕ, (1 - X ^ ((i + 1) * d)) = 1 := by
  rw [Rd_eq, tprod_reindex hd,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted K (d ∣ ·)).tprod_mul
      (multipliable_ite d)]
  refine Eq.trans (tprod_congr (fun i => ?_)) (tprod_one (α := K⟦X⟧) (β := ℕ))
  split_ifs
  · simp_rw [pow_mul]
    exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  · simp

end Top

/-- Colored partitions with `k` colours all of whose parts are divisible by `d`
(the `n`-th coefficient of `∏_j (1 - x^{dj})^{-k}`). -/
def D (d k n : ℕ) : ℕ := ((CP k n).filter (fun τ => ∀ c, ∀ x ∈ (τ.2 c).parts, d ∣ x)).card

/-- **Key identity.** For a primitive `d`-th root of unity `w`, `d ∣ m`:
`∑_{τ ∈ CP m n} w^{colorSum τ} = D d (m/d) n`. -/
theorem sum_pow_colorSum {w : K} {d m : ℕ} (hw : IsPrimitiveRoot w d) (hd : 0 < d) (hdm : d ∣ m)
    (n : ℕ) : ∑ τ ∈ CP m n, w ^ colorSum τ = (D d (m / d) n : K) := by
  classical
  letI : TopologicalSpace K := ⊥
  haveI : DiscreteTopology K := ⟨rfl⟩
  have hL : ∑ τ ∈ CP m n, w ^ colorSum τ = coeff n (∏ c : Fin m, Q (w ^ (c : ℕ))) := by
    rw [show (∏ c : Fin m, Q (w ^ (c : ℕ))) = ∏ c : Fin m, PowerSeries.mk (fun k =>
      ∑ μ : Nat.Partition k, (fun (c : Fin m) k (μ : Nat.Partition k) => (w ^ (c : ℕ)) ^ μ.parts.card) c k μ)
      from rfl, coeff_prod_mk]
    apply sum_congr rfl
    intro τ _
    simp only [colorSum, ← pow_mul, prod_pow_eq_pow_sum]
  have hR : (D d (m / d) n : K) = coeff n (∏ _c : Fin (m / d), (Rd d : K⟦X⟧)) := by
    rw [show (∏ _c : Fin (m / d), (Rd d : K⟦X⟧)) = ∏ c : Fin (m / d), PowerSeries.mk (fun k =>
      ∑ μ : Nat.Partition k, (fun (_ : Fin (m / d)) k (μ : Nat.Partition k) =>
        if ∀ x ∈ μ.parts, d ∣ x then (1 : K) else 0) c k μ) from rfl, coeff_prod_mk]
    simp only [prod_boole, D]
    rw [Finset.natCast_card_filter]
    apply sum_congr rfl
    intro τ _
    by_cases h : ∀ c : Fin (m / d), ∀ x ∈ (τ.snd c).parts, d ∣ x <;> simp [h]
  rw [hL, hR]
  congr 1
  set E : K⟦X⟧ := ∏' i : ℕ, (1 - X ^ ((i + 1) * d)) with hE
  have hmE : Multipliable (fun i : ℕ => (1 : K⟦X⟧) - X ^ ((i + 1) * d)) := by
    simp_rw [sub_eq_add_neg]
    apply multipliable_one_add
    intro i
    rw [order_neg, order_X_pow]
    norm_cast
    nlinarith
  have ha : (∏ c : Fin m, Q (w ^ (c : ℕ))) * E ^ (m / d) = 1 := by
    rw [hE, ← hmE.tprod_pow]
    have : ∀ i : ℕ, ((1 : K⟦X⟧) - X ^ ((i + 1) * d)) ^ (m / d) =
        ∏ c : Fin m, (1 - C (w ^ (c : ℕ)) * X ^ (i + 1)) := by
      intro i
      rw [prod_fin_one_sub hw hd hdm, ← pow_mul, mul_comm]
    simp_rw [this]
    rw [Multipliable.tprod_finsetProd (fun c _ => multipliable_one_sub_C_mul _), ← prod_mul_distrib]
    exact Finset.prod_eq_one (fun c _ => Q_mul_tprod _)
  have hb : (∏ _c : Fin (m / d), (Rd d : K⟦X⟧)) * E ^ (m / d) = 1 := by
    rw [show E ^ (m / d) = ∏ _c : Fin (m / d), E by simp, ← prod_mul_distrib, hE]
    simp [Rd_mul_tprod hd]
  linear_combination (∏ _c : Fin (m / d), (Rd d : K⟦X⟧)) * ha - (∏ c : Fin m, Q (w ^ (c : ℕ))) * hb

/-- The entries' sequences: colorings with colour sum `≡ r (mod m)`. -/
def A (m r n : ℕ) : ℕ := ((CP m n).filter (fun τ => colorSum τ % m = r)).card

theorem sum_range_pow_root {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (j : ℕ) :
    ∑ k ∈ range m, (ζ ^ j) ^ k = if m ∣ j then (m : K) else 0 := by
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd j).2 h]; simp
  · have hne : ζ ^ j ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd j).1 h')
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

theorem dvd_iff_mod {m r s : ℕ} (hr : r < m) : m ∣ m - r + s ↔ s % m = r := by
  have hs := Nat.div_add_mod s m
  have ht := Nat.mod_lt s (show 0 < m by omega)
  set t := s % m
  set q := s / m
  rw [← hs, show m - r + (m * q + t) = (m - r + t) + m * q by ring,
    Nat.dvd_add_left (dvd_mul_right m q)]
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · omega
    · omega
    · have : m * (k + 1 + 1) ≥ 2 * m := by nlinarith
      omega
  · intro h; exact ⟨1, by omega⟩

/-- **Roots-of-unity filter.** -/
theorem filter_eq {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) {r : ℕ} (hr : r < m) (n : ℕ) :
    (m : K) * A m r n = ∑ k ∈ range m, ζ ^ (k * (m - r)) * ∑ τ ∈ CP m n, (ζ ^ k) ^ colorSum τ := by
  simp_rw [mul_sum, ← pow_mul, ← pow_add]
  rw [sum_comm]
  have : ∀ τ ∈ CP m n, ∑ k ∈ range m, ζ ^ (k * (m - r) + k * colorSum τ) =
      if colorSum τ % m = r then (m : K) else 0 := by
    intro τ _
    simp_rw [← mul_add, mul_comm _ (m - r + colorSum τ), pow_mul]
    rw [sum_range_pow_root hζ]
    exact if_congr (dvd_iff_mod hr) rfl rfl
  rw [sum_congr rfl this, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, A, mul_comm]

theorem D_one (k n : ℕ) : D 1 k n = (CP k n).card := by
  simp [D]

/-! ## The five entries (over `ℂ`) -/

open Complex in
theorem a392002 (n : ℕ) : 2 * A 2 1 n + D 2 1 n = (CP 2 n).card := by
  have hζ : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  have h := filter_eq hζ (r := 1) (by norm_num) n
  simp only [sum_range_succ, sum_range_zero, zero_add] at h
  rw [pow_zero, sum_pow_colorSum IsPrimitiveRoot.one one_pos (one_dvd 2), pow_one,
    sum_pow_colorSum hζ two_pos dvd_rfl, D_one] at h
  norm_num at h
  exact_mod_cast (by linear_combination h : (2 * A 2 1 n + D 2 1 n : ℂ) = (CP 2 n).card)

/-- The three inner sums for `m = 3`. -/
theorem three_sums {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (n r : ℕ) (hr : r < 3) :
    (3 : ℂ) * A 3 r n = (CP 3 n).card + (ζ ^ (3 - r) + ζ ^ (2 * (3 - r))) * D 3 1 n := by
  have h := filter_eq hζ hr n
  simp only [sum_range_succ, sum_range_zero, zero_add] at h
  rw [sum_pow_colorSum (w := ζ ^ 0) (by rw [pow_zero]; exact IsPrimitiveRoot.one) one_pos (one_dvd 3),
    sum_pow_colorSum (w := ζ ^ 1) (by rw [pow_one]; exact hζ) (by norm_num) dvd_rfl,
    sum_pow_colorSum (w := ζ ^ 2) (hζ.pow_of_coprime 2 (by norm_num)) (by norm_num) dvd_rfl] at h
  norm_num [D_one] at h
  rw [h]; ring

theorem a389343 (n : ℕ) : 3 * A 3 0 n = (CP 3 n).card + 2 * D 3 1 n := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have h := three_sums hζ n 0 (by norm_num)
  simp only [Nat.sub_zero, show 2 * 3 = 3 * 2 from rfl, pow_mul, hζ.pow_eq_one, one_pow] at h
  exact_mod_cast (by linear_combination h : (3 * A 3 0 n : ℂ) = (CP 3 n).card + 2 * D 3 1 n)

theorem a390208_aux (n r : ℕ) (hr1 : 1 ≤ r) (hr : r < 3) : 3 * A 3 r n + D 3 1 n = (CP 3 n).card := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have h := three_sums hζ n r hr
  have h3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have hg : 1 + ζ + ζ ^ 2 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num)
    simpa [sum_range_succ, add_assoc] using this
  have hw : ζ ^ (3 - r) + ζ ^ (2 * (3 - r)) = -1 := by
    interval_cases r
    · norm_num; linear_combination hg + (ζ + 1) * h3 - h3 - ζ * h3 + ζ * h3
    · norm_num; linear_combination hg
  rw [hw] at h
  exact_mod_cast (by linear_combination h : (3 * A 3 r n + D 3 1 n : ℂ) = (CP 3 n).card)

theorem a390208 (n : ℕ) : 3 * A 3 1 n + D 3 1 n = (CP 3 n).card := a390208_aux n 1 le_rfl (by norm_num)

/-- The comment of A390208: residue 2 gives the same numbers. -/
theorem a390208_two (n : ℕ) : A 3 2 n = A 3 1 n := by
  have h1 := a390208_aux n 1 le_rfl (by norm_num)
  have h2 := a390208_aux n 2 (by norm_num) (by norm_num)
  omega

open Complex in
theorem four_sums (n r : ℕ) (hr : r < 4) :
    (4 : ℂ) * A 4 r n = (CP 4 n).card + (I ^ (4 - r) + I ^ (3 * (4 - r))) * D 4 1 n +
      I ^ (2 * (4 - r)) * D 2 2 n := by
  have hζ := Complex.isPrimitiveRoot_I
  have h := filter_eq hζ hr n
  simp only [sum_range_succ, sum_range_zero, zero_add] at h
  rw [sum_pow_colorSum (w := I ^ 0) (by rw [pow_zero]; exact IsPrimitiveRoot.one) one_pos (one_dvd 4),
    sum_pow_colorSum (w := I ^ 1) (by rw [pow_one]; exact hζ) (by norm_num) dvd_rfl,
    sum_pow_colorSum (w := I ^ 2) (hζ.pow (by norm_num) (show 4 = 2 * 2 from rfl)) (by norm_num)
      (by norm_num),
    sum_pow_colorSum (w := I ^ 3) (hζ.pow_of_coprime 3 (by norm_num)) (by norm_num) dvd_rfl] at h
  norm_num [D_one] at h
  rw [h]; ring

open Complex in
theorem a390217 (n : ℕ) : 4 * A 4 0 n = (CP 4 n).card + D 2 2 n + 2 * D 4 1 n := by
  have h := four_sums n 0 (by norm_num)
  have h4 : I ^ 4 = 1 := Complex.isPrimitiveRoot_I.pow_eq_one
  simp only [Nat.sub_zero, show 3 * 4 = 4 * 3 from rfl, show 2 * 4 = 4 * 2 from rfl, pow_mul, h4,
    one_pow] at h
  exact_mod_cast (by linear_combination h : (4 * A 4 0 n : ℂ) = (CP 4 n).card + D 2 2 n + 2 * D 4 1 n)

open Complex in
theorem a387957_aux (n r : ℕ) (hr : r = 1 ∨ r = 3) : 4 * A 4 r n + D 2 2 n = (CP 4 n).card := by
  have h := four_sums n r (by omega)
  have hI : I ^ 2 = -1 := I_sq
  have h1 : I ^ (4 - r) + I ^ (3 * (4 - r)) = 0 := by
    rcases hr with rfl | rfl
    · norm_num
    · norm_num
  have h2 : I ^ (2 * (4 - r)) = -1 := by
    rcases hr with rfl | rfl
    · norm_num
    · norm_num [hI]
  rw [h1, h2] at h
  exact_mod_cast (by linear_combination h : (4 * A 4 r n + D 2 2 n : ℂ) = (CP 4 n).card)

theorem a387957 (n : ℕ) : 4 * A 4 1 n + D 2 2 n = (CP 4 n).card := a387957_aux n 1 (by norm_num)

/-- The comment of A387957: residue 3 gives the same numbers. -/
theorem a387957_three (n : ℕ) : A 4 3 n = A 4 1 n := by
  have h1 := a387957_aux n 1 (by norm_num)
  have h3 := a387957_aux n 3 (by norm_num)
  omega

/-! ## Bridge to the entries' definition: multisets of pairs (part, colour) -/

/-- A partition of `n` with parts coloured by `{0, …, m-1}`: a multiset of pairs (part, colour)
with positive parts summing to `n`. -/
def IsColPart (m n : ℕ) (M : Multiset (ℕ × Fin m)) : Prop :=
  (∀ p ∈ M, 0 < p.1) ∧ (M.map Prod.fst).sum = n

/-- Sum of colours of a coloured partition. -/
def colSumM {m : ℕ} (M : Multiset (ℕ × Fin m)) : ℕ := (M.map (fun p => (p.2 : ℕ))).sum

/-- **The entries' sequences, literally**: the number of coloured partitions of `n` with colour
sum `≡ r (mod m)`. -/
noncomputable def Aentry (m r n : ℕ) : ℕ := Nat.card {M // IsColPart m n M ∧ colSumM M % m = r}

/-- From a colour vector of partitions to the multiset of pairs. -/
def Φ {m : ℕ} (τ : CPt m) : Multiset (ℕ × Fin m) := ∑ c, (τ.2 c).parts.map (fun x => (x, c))

theorem sum_filter_colour {m : ℕ} (M : Multiset (ℕ × Fin m)) :
    ∑ c, M.filter (fun p => p.2 = c) = M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp_rw [Multiset.filter_cons]
    rw [sum_add_distrib, ih]
    simp [Finset.sum_ite_eq, Multiset.singleton_add]

theorem filter_finset_sum {α ι : Type*} (p : α → Prop) [DecidablePred p] (s : Finset ι)
    (g : ι → Multiset α) : (∑ c ∈ s, g c).filter p = ∑ c ∈ s, (g c).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Multiset.filter_add, ih]

theorem filter_Φ {m : ℕ} (τ : CPt m) (c : Fin m) :
    (Φ τ).filter (fun p => p.2 = c) = (τ.2 c).parts.map (fun x => (x, c)) := by
  rw [Φ, filter_finset_sum]
  rw [Finset.sum_eq_single c]
  · rw [Multiset.filter_eq_self.2]; intro p hp; simp at hp; obtain ⟨x, _, rfl⟩ := hp; rfl
  · intro b _ hb
    rw [Multiset.filter_eq_nil.2]; intro p hp; simp at hp; obtain ⟨x, _, rfl⟩ := hp; exact hb
  · simp

theorem map_sum_hom {m : ℕ} {β : Type*} [AddCommMonoid β] (f : ℕ × Fin m → β)
    (g : Fin m → Multiset (ℕ × Fin m)) : ((∑ c, g c).map f).sum = ∑ c, ((g c).map f).sum := by
  rw [← Multiset.coe_sumAddMonoidHom, ← Multiset.coe_mapAddMonoidHom, ← AddMonoidHom.comp_apply,
    map_sum]
  rfl

theorem colSumM_Φ {m : ℕ} (τ : CPt m) : colSumM (Φ τ) = colorSum τ := by
  rw [colSumM, Φ, map_sum_hom, colorSum]
  apply sum_congr rfl
  intro c _
  simp [Multiset.map_map, mul_comm]

theorem isColPart_Φ {m n : ℕ} {τ : CPt m} (hτ : τ ∈ CP m n) : IsColPart m n (Φ τ) := by
  simp only [CP, mem_sigma, mem_finsuppAntidiag] at hτ
  constructor
  · intro p hp
    rw [Φ, Multiset.mem_sum] at hp
    obtain ⟨c, _, hp⟩ := hp
    rw [Multiset.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact (τ.2 c).parts_pos hx
  · rw [Φ, map_sum_hom, ← hτ.1.1]
    apply sum_congr rfl
    intro c _
    simp [Multiset.map_map, (τ.2 c).parts_sum]

theorem Φ_injOn {m n : ℕ} {τ τ' : CPt m} (h : τ ∈ CP m n) (h' : τ' ∈ CP m n) (he : Φ τ = Φ τ') :
    τ = τ' := by
  have hp : ∀ c, (τ.2 c).parts = (τ'.2 c).parts := by
    intro c
    have := congrArg (fun M => (M.filter (fun p => p.2 = c)).map Prod.fst) he
    simpa [filter_Φ, Multiset.map_map, Function.comp_def] using this
  obtain ⟨s, l⟩ := τ
  obtain ⟨s', l'⟩ := τ'
  have hs : s = s' := by
    ext c
    rw [← (l c).parts_sum, ← (l' c).parts_sum, hp c]
  subst hs
  have hl : l = l' := funext fun c => Nat.Partition.ext (hp c)
  rw [hl]

theorem Φ_surj {m n : ℕ} {M : Multiset (ℕ × Fin m)} (hM : IsColPart m n M) :
    ∃ τ ∈ CP m n, Φ τ = M := by
  classical
  let s : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun c => ((M.filter (fun p => p.2 = c)).map Prod.fst).sum)
  let l : ∀ c, Nat.Partition (s c) := fun c =>
    ⟨(M.filter (fun p => p.2 = c)).map Prod.fst, by
      intro x hx
      simp only [Multiset.mem_map, Multiset.mem_filter] at hx
      obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hx
      exact hM.1 p hp, by simp [s]⟩
  refine ⟨⟨s, l⟩, ?_, ?_⟩
  · simp only [CP, mem_sigma, mem_finsuppAntidiag, mem_univ, and_true, subset_univ]
    rw [← hM.2, ← sum_filter_colour M, map_sum_hom]
    simp [s]
  · rw [Φ]
    conv_rhs => rw [← sum_filter_colour M]
    apply sum_congr rfl
    intro c _
    simp only [l, Multiset.map_map, Function.comp_def]
    conv_rhs => rw [← Multiset.map_id (M.filter _)]
    apply Multiset.map_congr rfl
    intro p hp
    rw [Multiset.mem_filter] at hp
    rw [← hp.2]; rfl

theorem card_entry {m n : ℕ} (q : Multiset (ℕ × Fin m) → Prop) [DecidablePred q] :
    Nat.card {M // IsColPart m n M ∧ q M} = ((CP m n).filter (fun τ => q (Φ τ))).card := by
  classical
  have e : {τ // τ ∈ (CP m n).filter (fun τ => q (Φ τ))} ≃ {M // IsColPart m n M ∧ q M} := by
    refine Equiv.ofBijective (fun τ => ⟨Φ τ.1, isColPart_Φ (mem_filter.1 τ.2).1,
      (mem_filter.1 τ.2).2⟩) ⟨?_, ?_⟩
    · intro a b hab
      exact Subtype.ext (Φ_injOn (mem_filter.1 a.2).1 (mem_filter.1 b.2).1
        (congrArg Subtype.val hab))
    · rintro ⟨M, hM, hq⟩
      obtain ⟨τ, hτ, rfl⟩ := Φ_surj hM
      exact ⟨⟨τ, mem_filter.2 ⟨hτ, hq⟩⟩, rfl⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem Aentry_eq_A (m r n : ℕ) : Aentry m r n = A m r n := by
  classical
  rw [Aentry, card_entry, A]
  simp only [colSumM_Φ]

/-- All coloured partitions (entry language). -/
noncomputable def Nentry (k n : ℕ) : ℕ := Nat.card {M // IsColPart k n M ∧ True}

/-- Coloured partitions all of whose parts are divisible by `d` (entry language); this is the
`n`-th coefficient of `∏_{j ≥ 1} (1 - x^{dj})^{-k}`. -/
noncomputable def Dentry (d k n : ℕ) : ℕ := Nat.card {M // IsColPart k n M ∧ ∀ p ∈ M, d ∣ p.1}

theorem Nentry_eq (k n : ℕ) : Nentry k n = (CP k n).card := by
  classical
  rw [Nentry, card_entry]; simp

theorem Dentry_eq (d k n : ℕ) : Dentry d k n = D d k n := by
  classical
  rw [Dentry, card_entry, D]
  congr 1
  apply Finset.filter_congr
  intro τ _
  simp only [Φ, Multiset.mem_sum, mem_univ, true_and, Multiset.mem_map]
  constructor
  · intro h c x hx; exact h (x, c) ⟨c, x, hx, rfl⟩
  · rintro h p ⟨c, x, hx, rfl⟩; exact h c x hx

/-- `Dentry d k` has generating function `∏_{j ≥ 1} (1 - x^{dj})^{-k}` (for `d = 1`: `Nentry k`),
over any topological field, e.g. `ℚ` or `ℂ` with their usual topology. -/
theorem gf_Dentry [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] {d : ℕ} (hd : 0 < d)
    (k : ℕ) : PowerSeries.mk (fun n => (Dentry d k n : K)) *
      (∏' i : ℕ, (1 - X ^ ((i + 1) * d))) ^ k = 1 := by
  classical
  have hmk : PowerSeries.mk (fun n => (Dentry d k n : K)) = ∏ _c : Fin k, (Rd d : K⟦X⟧) := by
    ext n
    rw [coeff_mk, Dentry_eq]
    rw [show (∏ _c : Fin k, (Rd d : K⟦X⟧)) = ∏ c : Fin k, PowerSeries.mk (fun j =>
      ∑ μ : Nat.Partition j, (fun (_ : Fin k) j (μ : Nat.Partition j) =>
        if ∀ x ∈ μ.parts, d ∣ x then (1 : K) else 0) c j μ) from rfl, coeff_prod_mk]
    simp only [prod_boole, D]
    rw [Finset.natCast_card_filter]
    apply sum_congr rfl
    intro τ _
    by_cases h : ∀ c : Fin k, ∀ x ∈ (τ.snd c).parts, d ∣ x <;> simp [h]
  rw [hmk, show (∏' i : ℕ, ((1 : K⟦X⟧) - X ^ ((i + 1) * d))) ^ k =
    ∏ _c : Fin k, ∏' i : ℕ, ((1 : K⟦X⟧) - X ^ ((i + 1) * d)) by simp, ← prod_mul_distrib]
  exact Finset.prod_eq_one (fun _ _ => Rd_mul_tprod hd)

theorem Nentry_eq_Dentry_one (k n : ℕ) : Nentry k n = Dentry 1 k n := by
  rw [Nentry_eq, Dentry_eq, D_one]

/-- `Nentry k` has generating function `∏_{j ≥ 1} (1 - x^j)^{-k}`. -/
theorem gf_Nentry [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] (k : ℕ) :
    PowerSeries.mk (fun n => (Nentry k n : K)) * (∏' i : ℕ, (1 - X ^ (i + 1))) ^ k = 1 := by
  simpa [Nentry_eq_Dentry_one] using gf_Dentry (K := K) one_pos k

/-! ## The five conjectures, stated with the entries' definitions -/

/-- **A392002**: `a(n) = (1/2)·([x^n] ∏(1-x^j)^{-2} − [x^n] ∏(1-x^{2j})^{-1})`. -/
theorem A392002 (n : ℕ) : 2 * Aentry 2 1 n + Dentry 2 1 n = Nentry 2 n := by
  rw [Aentry_eq_A, Dentry_eq, Nentry_eq]; exact a392002 n

/-- **A389343**: `a(n) = (1/3)·([x^n] ∏(1-x^j)^{-3} + 2·[x^n] ∏(1-x^{3j})^{-1})`. -/
theorem A389343 (n : ℕ) : 3 * Aentry 3 0 n = Nentry 3 n + 2 * Dentry 3 1 n := by
  rw [Aentry_eq_A, Dentry_eq, Nentry_eq]; exact a389343 n

/-- **A390208**: `a(n) = (1/3)·([x^n] ∏(1-x^j)^{-3} − [x^n] ∏(1-x^{3j})^{-1})`, and residue 2
gives the same numbers. -/
theorem A390208 (n : ℕ) : 3 * Aentry 3 1 n + Dentry 3 1 n = Nentry 3 n ∧
    Aentry 3 2 n = Aentry 3 1 n := by
  rw [Aentry_eq_A, Aentry_eq_A, Dentry_eq, Nentry_eq]; exact ⟨a390208 n, a390208_two n⟩

/-- **A390217**: `a(n) = (1/4)·([x^n] ∏(1-x^j)^{-4} + [x^n] ∏(1-x^{2j})^{-2} + 2·[x^n] ∏(1-x^{4j})^{-1})`. -/
theorem A390217 (n : ℕ) : 4 * Aentry 4 0 n = Nentry 4 n + Dentry 2 2 n + 2 * Dentry 4 1 n := by
  rw [Aentry_eq_A, Dentry_eq, Dentry_eq, Nentry_eq]; exact a390217 n

/-- **A387957**: `a(n) = (1/4)·([x^n] ∏(1-x^j)^{-4} − [x^n] ∏(1-x^{2j})^{-2})`, and residue 3
gives the same numbers. -/
theorem A387957 (n : ℕ) : 4 * Aentry 4 1 n + Dentry 2 2 n = Nentry 4 n ∧
    Aentry 4 3 n = Aentry 4 1 n := by
  rw [Aentry_eq_A, Aentry_eq_A, Dentry_eq, Nentry_eq]; exact ⟨a387957 n, a387957_three n⟩

end ColoredPartitions

#print axioms ColoredPartitions.A392002
#print axioms ColoredPartitions.A389343
#print axioms ColoredPartitions.A390208
#print axioms ColoredPartitions.A390217
#print axioms ColoredPartitions.A387957
#print axioms ColoredPartitions.gf_Dentry
#print axioms ColoredPartitions.gf_Nentry
