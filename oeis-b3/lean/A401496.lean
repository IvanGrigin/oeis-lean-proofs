/-
OEIS A401496 (labeled Riordan graphs whose complement is a labeled Riordan graph), all five
conjectures of the entry, for the actual count `aR n` (research/OEIS-B3/fav-5.2/PROOFS.md):
  `aR_eq`              : aR n = cnt n                                   (Corollary 3);
  `oeis_A401496_rec`   : a(n+2) + 4 = 8·a(n)                (n ≥ 1, i.e. a(n) = 8a(n−2) − 4, n ≥ 3);
  `oeis_A401496_diff`  : a(n+1) = a(n) + 2^⌊3(n−1)/2⌋ (n ≥ 1);
  `oeis_A401496_sum`   : a(n) = 1 + Σ_{k=1}^{n−1} 2^⌊3(k−1)/2⌋ (n ≥ 1);
  `oeis_A401496_A113836` : a(n) = A113836(n−1) + 1 (n ≥ 1), A113836(m) = Σ_{i=1}^{m} 2^(A001651(i−1)−1),
                         A001651 = numbers not divisible by 3 (offset 0, `Nat.nth`);
  `oeis_A401496_closed`: 7·a(2k+1) = 3·8^k + 4 and 7·a(2k+2) = 10·8^k + 4;
  `oeis_A401496_gf`    : (1 − x)(1 − 8x²)·Σ_{n≥1} a(n)xⁿ = x(1 − 2x)(1 + 3x) in ℤ⟦x⟧.
Model: a graph of order n = N + 1 is the table of its entries G c r (c ≤ r < N; vertices r + 2 and
c + 1); a labeled Riordan graph is a table graphOf N g f with g, f ∈ GF(2)[[t]], f(0) = 0.
Contains A401496Count.lean (which contains Fav 5.2's A401496.lean).
-/
import Mathlib

/-!
# OEIS A401496: when is the complement of a Riordan graph a Riordan graph?

A labeled Riordan graph of order `n = N + 1` is given by power series `g, f` over `GF(2)` with
`f(0) = 0`: for `i > j` the vertices `i, j` are adjacent iff the coefficient of `t^(i-2)` in
`g * f^(j-1)` is `1`.  With `r = i - 2` and `c = j - 1` the entries of the graph are the
coefficients `coeff r (g * f ^ c)` for `c ≤ r < N`, and the complement has the entries
`coeff r (g * f ^ c) + 1`.

`criterion_coeff` is Theorem 3 of PROOFS.md: if `g(0) = 0` (vertices 1 and 2 not adjacent), the
complement is again a Riordan graph if and only if `X ^ N ∣ g * (f - X) ^ 2`, i.e.
`ord g + 2 * ord (f + t) ≥ N`.  The counting formula (Corollary 3) is `aR_eq` below.
-/

open PowerSeries

namespace A401496

/-- The polynomial identity behind the criterion (valid in every commutative ring). -/
theorem key {R : Type*} [CommRing R] (g u s t : R) (k : ℕ) :
    g * (s - t) ^ 2 ∣
      (g * s + u * t) ^ (k + 1) - (g + u) ^ k * (g * s ^ (k + 1) + u * t ^ (k + 1)) := by
  induction k with
  | zero =>
    have h0 : (g * s + u * t) ^ (0 + 1) - (g + u) ^ 0 * (g * s ^ (0 + 1) + u * t ^ (0 + 1)) = 0 := by
      ring
    rw [h0]
    exact dvd_zero _
  | succ k ih =>
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow s t (k + 1)
    have e : (g * s + u * t) ^ (k + 1 + 1)
          - (g + u) ^ (k + 1) * (g * s ^ (k + 1 + 1) + u * t ^ (k + 1 + 1))
        = (g * s + u * t) * ((g * s + u * t) ^ (k + 1)
            - (g + u) ^ k * (g * s ^ (k + 1) + u * t ^ (k + 1)))
          - g * (s - t) ^ 2 * ((g + u) ^ k * u * q) := by
      linear_combination (-((g + u) ^ k * g * u * (s - t))) * hq
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

/-- `1 / (1 - X) = 1 + X + X^2 + …`; the complete graph has columns `X ^ c * u`. -/
noncomputable def u : (ZMod 2)⟦X⟧ := PowerSeries.mk fun _ => 1

theorem isUnit_u : IsUnit u := by
  rw [isUnit_iff_constantCoeff]
  simp [u, constantCoeff_mk]

/-- The criterion, with columns compared modulo `X ^ N`. -/
theorem criterion (N : ℕ) (g f : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0)
    (hf : constantCoeff f = 0) :
    (∃ g' f' : (ZMod 2)⟦X⟧, constantCoeff f' = 0 ∧
        ∀ c, c < N → (X : (ZMod 2)⟦X⟧) ^ N ∣ g' * f' ^ c - (g * f ^ c + X ^ c * u)) ↔
      (X : (ZMod 2)⟦X⟧) ^ N ∣ g * (f - X) ^ 2 := by
  constructor
  · rintro ⟨g', f', -, h⟩
    rcases Nat.lt_or_ge N 3 with hN | hN
    · have h1 : (X : (ZMod 2)⟦X⟧) ∣ g := X_dvd_iff.mpr hg
      have h2 : (X : (ZMod 2)⟦X⟧) ∣ f - X := X_dvd_iff.mpr (by simp [hf])
      have h3 : (X : (ZMod 2)⟦X⟧) ^ 3 ∣ g * (f - X) ^ 2 := by
        have h4 := mul_dvd_mul h1 (pow_dvd_pow_of_dvd h2 2)
        rwa [show (X : (ZMod 2)⟦X⟧) * X ^ 2 = X ^ 3 by ring] at h4
      exact (pow_dvd_pow _ (by omega)).trans h3
    · obtain ⟨A, hA⟩ := h 0 (by omega)
      obtain ⟨B, hB⟩ := h 1 (by omega)
      obtain ⟨D, hD⟩ := h 2 (by omega)
      simp only [pow_zero, mul_one, one_mul, pow_one] at hA hB
      have hdvd : (X : (ZMod 2)⟦X⟧) ^ N ∣ g * (f - X) ^ 2 * u := by
        refine ⟨(2 * g' * f' - (g' * f' - (g * f + X * u))) * B
          + ((g' - (g + u)) - g') * D - g' * f' ^ 2 * A, ?_⟩
        linear_combination (-(g' * f' ^ 2)) * hA
          + (2 * g' * f' - (g' * f' - (g * f + X * u))) * hB + ((g' - (g + u)) - g') * hD
      exact isUnit_u.dvd_mul_right.mp hdvd
  · intro h
    have hunit : IsUnit (g + u) := by
      rw [isUnit_iff_constantCoeff]
      simp [hg, u, constantCoeff_mk]
    obtain ⟨v, hv⟩ := hunit.exists_right_inv
    refine ⟨g + u, (g * f + X * u) * v, by simp [hg, hf], ?_⟩
    intro c _
    rcases c with _ | k
    · simp
    · have hvk : (g + u) ^ k * v ^ k = 1 := by rw [← mul_pow, hv, one_pow]
      have hkey := key g u f X k
      have e : (g + u) * ((g * f + X * u) * v) ^ (k + 1) - (g * f ^ (k + 1) + X ^ (k + 1) * u)
          = v ^ k * ((g * f + u * X) ^ (k + 1)
              - (g + u) ^ k * (g * f ^ (k + 1) + u * X ^ (k + 1))) := by
        rw [mul_pow]
        linear_combination (v ^ k * (g * f + X * u) ^ (k + 1)) * hv
          + (g * f ^ (k + 1) + X ^ (k + 1) * u) * hvk
      rw [e]
      exact dvd_mul_of_dvd_right (h.trans hkey) _

theorem coeff_low (g f : (ZMod 2)⟦X⟧) (hf : constantCoeff f = 0) {m c : ℕ} (hm : m < c) :
    coeff m (g * f ^ c) = 0 :=
  X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) c) g) m hm

theorem bridge (g f g' f' : (ZMod 2)⟦X⟧) (hf : constantCoeff f = 0)
    (hf' : constantCoeff f' = 0) (N c : ℕ) :
    (X : (ZMod 2)⟦X⟧) ^ N ∣ g' * f' ^ c - (g * f ^ c + X ^ c * u) ↔
      ∀ r, c ≤ r → r < N → coeff r (g' * f' ^ c) = coeff r (g * f ^ c) + 1 := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h r hcr hr
    have h1 := h r hr
    rw [map_sub, map_add, coeff_X_pow_mul'] at h1
    simp only [hcr, ↓reduceIte, u, coeff_mk] at h1
    linear_combination h1
  · intro h m hm
    rw [map_sub, map_add, coeff_X_pow_mul']
    by_cases hcm : c ≤ m
    · simp only [hcm, ↓reduceIte, u, coeff_mk]
      rw [h m hcm hm]
      ring
    · simp only [hcm, ↓reduceIte]
      rw [coeff_low g' f' hf' (not_le.mp hcm), coeff_low g f hf (not_le.mp hcm)]
      ring

/-- **A401496, Theorem 3.** Let `g(0) = 0` and `f(0) = 0`.  The complement of the Riordan graph
of order `N + 1` given by `(g, f)` (entries `coeff r (g * f ^ c) + 1` for `c ≤ r < N`) is a
Riordan graph if and only if `X ^ N ∣ g * (f - X) ^ 2`. -/
theorem criterion_coeff (N : ℕ) (g f : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0)
    (hf : constantCoeff f = 0) :
    (∃ g' f' : (ZMod 2)⟦X⟧, constantCoeff f' = 0 ∧
        ∀ c r, c ≤ r → r < N → coeff r (g' * f' ^ c) = coeff r (g * f ^ c) + 1) ↔
      (X : (ZMod 2)⟦X⟧) ^ N ∣ g * (f - X) ^ 2 := by
  rw [← criterion N g f hg hf]
  constructor
  · rintro ⟨g', f', hf', h⟩
    exact ⟨g', f', hf', fun c _ => (bridge g f g' f' hf hf' N c).mpr (h c)⟩
  · rintro ⟨g', f', hf', h⟩
    exact ⟨g', f', hf', fun c r hcr hr =>
      (bridge g f g' f' hf hf' N c).mp (h c (lt_of_le_of_lt hcr hr)) r hcr hr⟩

/-! ### The formulas of the entry, derived from the counting formula

`cnt n` is the value given by Corollary 3 of PROOFS.md (in the form of the second conjecture of
the entry): `cnt n = 1 + ∑_{k=1}^{n-1} 2 ^ ⌊3 (k - 1) / 2⌋`.  The corollary itself (that this is
the number of graphs) is `aR_eq` below; the theorems here show that the other conjectured
formulas of the entry follow from it. -/

/-- The counting formula of Corollary 3. -/
def cnt (n : ℕ) : ℕ := 1 + ∑ k ∈ Finset.Icc 1 (n - 1), 2 ^ (3 * (k - 1) / 2)

theorem cnt_succ (n : ℕ) (hn : 1 ≤ n) : cnt (n + 1) = cnt n + 2 ^ (3 * (n - 1) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [cnt, Nat.add_sub_cancel]
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [Nat.add_sub_cancel]
  ring

/-- The form of Corollary 3: `cnt n = 2 + ∑_{M=1}^{n-2} 2 ^ ⌊3 M / 2⌋` for `n ≥ 2`. -/
theorem cnt_eq (n : ℕ) (hn : 2 ≤ n) :
    cnt n = 2 + ∑ M ∈ Finset.Icc 1 (n - 2), 2 ^ (3 * M / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    have h1 := cnt_succ (m + 2) (by omega)
    have h2 := ih (by omega)
    simp only [Nat.add_sub_cancel] at h2 ⊢
    rw [show m + 1 + 2 = m + 2 + 1 by ring, h1, h2, Finset.sum_Icc_succ_top (by omega)]
    rw [show m + 2 - 1 = m + 1 by omega]
    ring

theorem closed (k : ℕ) :
    7 * cnt (2 * k + 1) = 3 * 8 ^ k + 4 ∧ 7 * cnt (2 * k + 2) = 10 * 8 ^ k + 4 := by
  induction k with
  | zero => constructor <;> simp [cnt]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : cnt (2 * (k + 1) + 1) = cnt (2 * k + 2) + 2 * 8 ^ k := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring, cnt_succ _ (by omega),
        show 3 * (2 * k + 2 - 1) / 2 = 3 * k + 1 by omega, pow_succ, pow_mul]
      norm_num
      ring
    have e2 : cnt (2 * (k + 1) + 2) = cnt (2 * (k + 1) + 1) + 8 ^ (k + 1) := by
      rw [show 2 * (k + 1) + 2 = 2 * (k + 1) + 1 + 1 by ring, cnt_succ _ (by omega),
        show 3 * (2 * (k + 1) + 1 - 1) / 2 = 3 * (k + 1) by omega, pow_mul]
      norm_num
    constructor
    · rw [e1]; ring_nf; ring_nf at h2; omega
    · rw [e2, e1]; ring_nf; ring_nf at h2; omega

/-- First conjecture of the entry: `a(n+2) = 8 a(n) - 4`. -/
theorem rec8 (n : ℕ) (hn : 1 ≤ n) : cnt (n + 2) + 4 = 8 * cnt n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 := (closed j).2
    have h2 := (closed (j + 1)).2
    rw [show 2 * (j + 1) + 2 = 2 * (j + 1) + 2 from rfl] at h2
    have e : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [e]
    rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by ring] at h2
    rw [pow_succ] at h2
    omega
  · have h1 := (closed k).1
    have h2 := (closed (k + 1)).1
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_succ] at h2
    omega


/-! ## Corollary 3: the number of graphs

A labeled Riordan graph of order n = N + 1 is encoded by its entries `G c r` for `c ≤ r < N`
(vertices i = r + 2 > j = c + 1 are adjacent iff the entry is 1; entries with c > r are 0).
`aR n` counts the graphs G with G and its complement both Riordan; `aR_eq : aR n = cnt n`. -/

abbrev F := ZMod 2

noncomputable def graphOf (N : ℕ) (g f : F⟦X⟧) : Fin N → Fin N → F :=
  fun c r => if c.val ≤ r.val then coeff r.val (g * f ^ c.val) else 0

def IsRG (N : ℕ) (G : Fin N → Fin N → F) : Prop :=
  ∃ g f : F⟦X⟧, constantCoeff f = 0 ∧ graphOf N g f = G

def compl (N : ℕ) (G : Fin N → Fin N → F) : Fin N → Fin N → F :=
  fun c r => if c.val ≤ r.val then G c r + 1 else 0

open Classical in
/-- A401496(n): labeled Riordan graphs of order n whose complement is a labeled Riordan graph. -/
noncomputable def aR (n : ℕ) : ℕ :=
  (Finset.univ.filter fun G : Fin (n - 1) → Fin (n - 1) → F =>
    IsRG (n - 1) G ∧ IsRG (n - 1) (compl (n - 1) G)).card

theorem zmod2_ne {x : F} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

theorem two_eq_zero_F : (1 : F) + 1 = 0 := by decide

theorem graphOf_low {N : ℕ} {g f : F⟦X⟧} {c r : Fin N} (h : ¬ c.val ≤ r.val) :
    graphOf N g f c r = 0 := by
  simp only [graphOf, h, if_false]

theorem compl_compl {N : ℕ} {G : Fin N → Fin N → F} (hG : ∀ c r : Fin N, ¬ c.val ≤ r.val → G c r = 0) :
    compl N (compl N G) = G := by
  funext c r
  unfold compl
  split_ifs with h
  · rw [add_assoc, two_eq_zero_F, add_zero]
  · exact (hG c r h).symm

theorem compl_RG_iff {N : ℕ} (g f g' f' : F⟦X⟧) :
    graphOf N g' f' = compl N (graphOf N g f) ↔
      ∀ c r, c ≤ r → r < N → coeff r (g' * f' ^ c) = coeff r (g * f ^ c) + 1 := by
  constructor
  · intro h c r hcr hr
    have := congrFun (congrFun h ⟨c, by omega⟩) ⟨r, hr⟩
    simp only [graphOf, compl, show c ≤ r from hcr, if_true] at this
    exact this
  · intro h
    funext c r
    simp only [graphOf, compl]
    split_ifs with hcr
    · exact h c r hcr r.isLt
    · rfl

/-! ### Graphs depend on g mod X^N and f mod X^(N − ord g) -/

theorem dvd_of_coeff {N : ℕ} {φ ψ : F⟦X⟧} (h : ∀ k < N, coeff k φ = coeff k ψ) :
    (X : F⟦X⟧) ^ N ∣ φ - ψ :=
  X_pow_dvd_iff.mpr fun k hk => by rw [map_sub, h k hk, sub_self]

theorem coeff_of_dvd {N : ℕ} {φ ψ : F⟦X⟧} (h : (X : F⟦X⟧) ^ N ∣ φ - ψ) :
    ∀ k < N, coeff k φ = coeff k ψ := fun k hk => by
  have := X_pow_dvd_iff.mp h k hk
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem graph_congr (N a : ℕ) (g g' f f' : F⟦X⟧) (ha : a ≤ N)
    (hga : ∀ k < a, coeff k g = 0) (hgg : ∀ k < N, coeff k g = coeff k g')
    (hff : ∀ k < N - a, coeff k f = coeff k f') : graphOf N g f = graphOf N g' f' := by
  funext c r
  simp only [graphOf]
  split_ifs with hcr
  · have h1 : (X : F⟦X⟧) ^ N ∣ g - g' := dvd_of_coeff hgg
    have h2 : (X : F⟦X⟧) ^ a ∣ g' := X_pow_dvd_iff.mpr fun k hk => by
      rw [← hgg k (by omega)]; exact hga k hk
    have h3 : (X : F⟦X⟧) ^ (N - a) ∣ f ^ c.val - f' ^ c.val :=
      (dvd_of_coeff hff).trans (sub_dvd_pow_sub_pow f f' c.val)
    have h4 : (X : F⟦X⟧) ^ N ∣ g * f ^ c.val - g' * f' ^ c.val := by
      have e : g * f ^ c.val - g' * f' ^ c.val = (g - g') * f ^ c.val + g' * (f ^ c.val - f' ^ c.val) := by
        ring
      rw [e]
      refine dvd_add (dvd_mul_of_dvd_left h1 _) ?_
      have hp : (X : F⟦X⟧) ^ a * X ^ (N - a) = X ^ N := by rw [← pow_add, Nat.add_sub_cancel' ha]
      rw [← hp]
      exact mul_dvd_mul h2 h3
    exact coeff_of_dvd h4 r r.isLt
  · rfl

theorem split_X {g : F⟦X⟧} {a : ℕ} (hga : ∀ k < a, coeff k g = 0) (h1 : coeff a g ≠ 0) :
    ∃ u : F⟦X⟧, IsUnit u ∧ g = X ^ a * u := by
  obtain ⟨u, hu⟩ := X_pow_dvd_iff.mpr hga
  refine ⟨u, ?_, hu⟩
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
  rw [hu, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h1
  exact isUnit_iff_ne_zero.mpr h1

theorem graph_inj (N a : ℕ) (ha : a < N) (g g' f f' : F⟦X⟧) (hf : constantCoeff f = 0)
    (hf' : constantCoeff f' = 0) (hga : ∀ k < a, coeff k g = 0) (hga1 : coeff a g ≠ 0)
    (h : graphOf N g f = graphOf N g' f') :
    (∀ k < N, coeff k g = coeff k g') ∧ (∀ k < N - a, coeff k f = coeff k f') := by
  have hcol : ∀ c r, c ≤ r → r < N → coeff r (g * f ^ c) = coeff r (g' * f' ^ c) := by
    intro c r hcr hr
    have := congrFun (congrFun h ⟨c, by omega⟩) ⟨r, hr⟩
    simp only [graphOf, show c ≤ r from hcr, if_true] at this
    exact this
  have h0 : ∀ k < N, coeff k g = coeff k g' := by
    intro k hk
    have := hcol 0 k (Nat.zero_le k) hk
    simpa using this
  refine ⟨h0, ?_⟩
  have hgf : (X : F⟦X⟧) ^ N ∣ g * f - g' * f' := by
    apply dvd_of_coeff
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
        hf, hf', mul_zero, mul_zero]
    · have := hcol 1 r hr1 hr
      simpa using this
  have h1 : (X : F⟦X⟧) ^ N ∣ g' * (f - f') := by
    have e : g' * (f - f') = (g * f - g' * f') - (g - g') * f := by ring
    rw [e]
    exact dvd_sub hgf (dvd_mul_of_dvd_left (dvd_of_coeff h0) _)
  have hga' : ∀ k < a, coeff k g' = 0 := fun k hk => by rw [← h0 k (by omega)]; exact hga k hk
  have hga1' : coeff a g' ≠ 0 := by rw [← h0 a ha]; exact hga1
  obtain ⟨u, hu, hgu⟩ := split_X hga' hga1'
  rw [hgu, show N = a + (N - a) by omega, pow_add, mul_assoc] at h1
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero a X_ne_zero)).mp h1
  have h3 := (hu.dvd_mul_left).mp h2
  exact coeff_of_dvd h3

/-- If X^N ∣ g·h² and ord g = a, then the coefficients of h below ⌈(N − a)/2⌉ vanish. -/
theorem crit_low (N a : ℕ) (ha : a ≤ N) (g h : F⟦X⟧) (hga : ∀ k < a, coeff k g = 0)
    (hga1 : coeff a g ≠ 0) (hd : (X : F⟦X⟧) ^ N ∣ g * h ^ 2) :
    ∀ k < (N - a + 1) / 2, coeff k h = 0 := by
  by_contra hc
  push_neg at hc
  have hex : ∃ k, k < (N - a + 1) / 2 ∧ coeff k h ≠ 0 := hc
  set e := Nat.find hex with he
  obtain ⟨he1, he2⟩ := Nat.find_spec hex
  have hmin : ∀ k < e, coeff k h = 0 := fun k hk => by
    by_contra hk'
    exact Nat.find_min hex hk ⟨by omega, hk'⟩
  obtain ⟨u, hu, hgu⟩ := split_X hga hga1
  obtain ⟨v, hv, hhv⟩ := split_X hmin he2
  have hw : IsUnit (u * v ^ 2) := hu.mul (hv.pow 2)
  have e2 : g * h ^ 2 = X ^ (a + 2 * e) * (u * v ^ 2) := by rw [hgu, hhv]; ring
  rw [e2] at hd
  have := X_pow_dvd_iff.mp hd (a + 2 * e) (by omega)
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at this
  exact (isUnit_iff_constantCoeff.mp hw).ne_zero this

/-! ### The normal forms -/

/-- g = X^a + Σ_{i<L} gv_i X^(a+1+i). -/
noncomputable def gcan (a L : ℕ) (gv : Fin L → F) : F⟦X⟧ :=
  PowerSeries.mk fun k => if k = a then 1 else
    if h : a + 1 ≤ k ∧ k < a + 1 + L then gv ⟨k - (a + 1), by omega⟩ else 0

/-- f with coefficients fv on [e, M), equal to those of X below e, and 0 from M on. -/
noncomputable def fcan (e M : ℕ) (fv : Fin (M - e) → F) : F⟦X⟧ :=
  PowerSeries.mk fun k => if h : e ≤ k ∧ k < M then fv ⟨k - e, by omega⟩ else if k = 1 then 1 else 0

theorem gcan_low (a L : ℕ) (gv : Fin L → F) : ∀ k < a, coeff k (gcan a L gv) = 0 := by
  intro k hk
  simp only [gcan, coeff_mk]
  rw [if_neg (by omega), dif_neg (by omega)]

theorem gcan_a (a L : ℕ) (gv : Fin L → F) : coeff a (gcan a L gv) = 1 := by
  simp [gcan, coeff_mk]

theorem gcan_coeff (a L : ℕ) (gv : Fin L → F) (i : Fin L) :
    coeff (a + 1 + i.val) (gcan a L gv) = gv i := by
  simp only [gcan, coeff_mk]
  rw [if_neg (by omega), dif_pos ⟨by omega, by have := i.isLt; omega⟩]
  congr 1
  exact Fin.ext (by simp)

theorem fcan_coeff (e M : ℕ) (fv : Fin (M - e) → F) (i : Fin (M - e)) :
    coeff (e + i.val) (fcan e M fv) = fv i := by
  simp only [fcan, coeff_mk]
  rw [dif_pos ⟨by omega, by have := i.isLt; omega⟩]
  congr 1
  exact Fin.ext (by simp)

theorem gcan_coeff' (a L : ℕ) (gv : Fin L → F) (k : ℕ) (h1 : a < k) (h2 : k < a + 1 + L) :
    coeff k (gcan a L gv) = gv ⟨k - (a + 1), by omega⟩ := by
  simp only [gcan, coeff_mk]
  rw [if_neg (by omega), dif_pos ⟨by omega, h2⟩]

theorem fcan_coeff' (e M : ℕ) (fv : Fin (M - e) → F) (k : ℕ) (h1 : e ≤ k) (h2 : k < M) :
    coeff k (fcan e M fv) = fv ⟨k - e, by omega⟩ := by
  simp only [fcan, coeff_mk]
  rw [dif_pos ⟨h1, h2⟩]

theorem fcan_low' (e M : ℕ) (fv : Fin (M - e) → F) (k : ℕ) (h1 : k < e) :
    coeff k (fcan e M fv) = if k = 1 then 1 else 0 := by
  simp only [fcan, coeff_mk]
  rw [dif_neg (by omega)]

theorem fcan_X (e M : ℕ) (he : 1 ≤ e) (fv : Fin (M - e) → F) :
    ∀ k < e, coeff k (fcan e M fv - X) = 0 := by
  intro k hk
  simp only [fcan, map_sub, coeff_mk, coeff_X]
  rw [dif_neg (by omega)]
  split_ifs <;> simp

theorem fcan_zero (e M : ℕ) (he : 1 ≤ e) (fv : Fin (M - e) → F) :
    constantCoeff (fcan e M fv) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp only [fcan, coeff_mk]
  rw [dif_neg (by omega), if_neg (by omega)]

/-- The fiber of S0 with ord g = a has 2^(M−1)·2^⌊M/2⌋ elements, M = N − a. -/
theorem crit_can (N a : ℕ) (ha1 : 1 ≤ a) (ha : a < N) (gv : Fin (N - a - 1) → F)
    (fv : Fin ((N - a) - (N - a + 1) / 2) → F) :
    (X : F⟦X⟧) ^ N ∣ gcan a (N - a - 1) gv * (fcan ((N - a + 1) / 2) (N - a) fv - X) ^ 2 := by
  have h1 : (X : F⟦X⟧) ^ a ∣ gcan a (N - a - 1) gv := X_pow_dvd_iff.mpr (gcan_low a _ gv)
  have h2 : (X : F⟦X⟧) ^ ((N - a + 1) / 2) ∣ fcan ((N - a + 1) / 2) (N - a) fv - X :=
    X_pow_dvd_iff.mpr (fcan_X _ _ (by omega) fv)
  have h3 := mul_dvd_mul h1 (pow_dvd_pow_of_dvd h2 2)
  rw [← pow_mul, ← pow_add] at h3
  exact (pow_dvd_pow X (by omega)).trans h3

/-! ### Counting -/

/-- The first column of G (the coefficients of g). -/
def col0 (N : ℕ) (G : Fin N → Fin N → F) (k : ℕ) : F :=
  if h : k < N then G ⟨0, by omega⟩ ⟨k, h⟩ else 0

theorem col0_graph (N : ℕ) (g f : F⟦X⟧) (k : ℕ) (hk : k < N) :
    col0 N (graphOf N g f) k = coeff k g := by
  simp [col0, graphOf, hk]

open Classical in
noncomputable def fo (N : ℕ) (G : Fin N → Fin N → F) : ℕ :=
  if h : ∃ k, k < N ∧ col0 N G k ≠ 0 then Nat.find h else N

open Classical in
noncomputable def Sset (N : ℕ) : Finset (Fin N → Fin N → F) :=
  Finset.univ.filter fun G => IsRG N G ∧ IsRG N (compl N G)

theorem RG_low {N : ℕ} {G : Fin N → Fin N → F} (h : IsRG N G) :
    ∀ c r : Fin N, ¬ c.val ≤ r.val → G c r = 0 := by
  obtain ⟨g, f, -, rfl⟩ := h
  intro c r hcr
  exact graphOf_low hcr

theorem mem_S_compl {N : ℕ} {G : Fin N → Fin N → F} (h : G ∈ Sset N) : compl N G ∈ Sset N := by
  classical
  simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  refine ⟨h.2, ?_⟩
  rw [compl_compl (RG_low h.1)]
  exact h.1

/-- Complementation halves the count. -/
theorem card_S_half (N : ℕ) (hN : 0 < N) :
    (Sset N).card = 2 * ((Sset N).filter fun G => G ⟨0, hN⟩ ⟨0, hN⟩ = 0).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := Sset N)
    (fun G => G ⟨0, hN⟩ ⟨0, hN⟩ = 0)
  have heq : ((Sset N).filter fun G => G ⟨0, hN⟩ ⟨0, hN⟩ = 0).card =
      ((Sset N).filter fun G => ¬ G ⟨0, hN⟩ ⟨0, hN⟩ = 0).card := by
    apply Finset.card_nbij' (compl N) (compl N)
    · intro G hG
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter] at hG ⊢
      refine ⟨mem_S_compl hG.1, ?_⟩
      simp only [compl, le_refl, if_true, hG.2, zero_add]
      decide
    · intro G hG
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter] at hG ⊢
      refine ⟨mem_S_compl hG.1, ?_⟩
      simp only [compl, le_refl, if_true]
      rw [zmod2_ne hG.2]
      decide
    · intro G hG
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter, Sset, Finset.mem_univ,
        true_and] at hG
      exact compl_compl (RG_low hG.1.1)
    · intro G hG
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter, Sset, Finset.mem_univ,
        true_and] at hG
      exact compl_compl (RG_low hG.1.1)
  omega

theorem fo_spec {N : ℕ} {G : Fin N → Fin N → F} {a : ℕ} (ha : a < N) :
    fo N G = a ↔ (∀ k < a, col0 N G k = 0) ∧ col0 N G a ≠ 0 := by
  classical
  unfold fo
  constructor
  · intro h
    split_ifs at h with hex
    · subst h
      obtain ⟨-, h2⟩ := Nat.find_spec hex
      refine ⟨fun k hk => ?_, h2⟩
      by_contra hk'
      exact Nat.find_min hex hk ⟨by omega, hk'⟩
    · omega
  · rintro ⟨h1, h2⟩
    have hex : ∃ k, k < N ∧ col0 N G k ≠ 0 := ⟨a, ha, h2⟩
    rw [dif_pos hex]
    apply le_antisymm
    · exact Nat.find_min' hex ⟨ha, h2⟩
    · by_contra hlt
      push_neg at hlt
      exact (Nat.find_spec hex).2 (h1 _ hlt)

theorem fo_le (N : ℕ) (G : Fin N → Fin N → F) : fo N G ≤ N := by
  classical
  unfold fo
  split_ifs with hex
  · exact (Nat.find_spec hex).1.le
  · exact le_rfl

theorem S0_zero_col {N : ℕ} {G : Fin N → Fin N → F} (h : G ∈ Sset N) (hfo : fo N G = N) :
    G = fun _ _ => 0 := by
  classical
  simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨⟨g, f, hf, rfl⟩, -⟩ := h
  have hz : ∀ k < N, coeff k g = 0 := by
    intro k hk
    by_contra hk'
    have hex : ∃ j, j < N ∧ col0 N (graphOf N g f) j ≠ 0 := ⟨k, hk, by rwa [col0_graph _ _ _ _ hk]⟩
    unfold fo at hfo
    rw [dif_pos hex] at hfo
    have := (Nat.find_spec hex).1
    omega
  funext c r
  simp only [graphOf]
  split_ifs with hcr
  · have hd : (X : F⟦X⟧) ^ N ∣ g := X_pow_dvd_iff.mpr hz
    exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hd _) r r.isLt
  · rfl

theorem zero_mem_S (N : ℕ) : (fun _ _ => (0 : F)) ∈ Sset N := by
  classical
  simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨0, X, by simp, ?_⟩, ⟨u, X, by simp, ?_⟩⟩
  · funext c r; simp [graphOf]
  · funext c r
    simp only [graphOf, compl, zero_add]
    split_ifs with hcr
    · rw [coeff_mul_X_pow', if_pos hcr]
      simp [u, coeff_mk]
    · rfl

theorem fiber_card (N a : ℕ) (ha1 : 1 ≤ a) (ha : a < N) :
    ((Sset N).filter fun G => fo N G = a).card = 2 ^ (N - a - 1) * 2 ^ ((N - a) / 2) := by
  classical
  have hcardP : (Finset.univ : Finset ((Fin (N - a - 1) → F) ×
      (Fin ((N - a) - (N - a + 1) / 2) → F))).card = 2 ^ (N - a - 1) * 2 ^ ((N - a) / 2) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ZMod.card, show (N - a) - (N - a + 1) / 2 = (N - a) / 2 by omega]
  rw [← hcardP]
  symm
  apply Finset.card_bij (fun p _ => graphOf N (gcan a (N - a - 1) p.1)
    (fcan ((N - a + 1) / 2) (N - a) p.2))
  · intro p _
    simp only [Finset.mem_filter, Sset, Finset.mem_univ, true_and]
    have hf0 := fcan_zero ((N - a + 1) / 2) (N - a) (by omega) p.2
    refine ⟨⟨⟨_, _, hf0, rfl⟩, ?_⟩, ?_⟩
    · obtain ⟨g', f', hf', hrel⟩ := (criterion_coeff N (gcan a (N - a - 1) p.1)
        (fcan ((N - a + 1) / 2) (N - a) p.2)
        (by rw [← coeff_zero_eq_constantCoeff_apply]; exact gcan_low a _ p.1 0 (by omega)) hf0).mpr
        (crit_can N a ha1 ha p.1 p.2)
      exact ⟨g', f', hf', (compl_RG_iff _ _ _ _).mpr hrel⟩
    · rw [fo_spec ha]
      refine ⟨fun k hk => ?_, ?_⟩
      · rw [col0_graph _ _ _ _ (by omega)]; exact gcan_low a _ p.1 k hk
      · rw [col0_graph _ _ _ _ ha, gcan_a]; exact one_ne_zero
  · intro p _ p' _ h
    obtain ⟨h1, h2⟩ := graph_inj N a ha _ _ _ _ (fcan_zero _ _ (by omega) p.2)
      (fcan_zero _ _ (by omega) p'.2) (gcan_low a _ p.1) (by rw [gcan_a]; exact one_ne_zero) h
    apply Prod.ext
    · funext i
      rw [← gcan_coeff a _ p.1 i, ← gcan_coeff a _ p'.1 i]
      exact h1 _ (by have := i.isLt; omega)
    · funext i
      rw [← fcan_coeff _ _ p.2 i, ← fcan_coeff _ _ p'.2 i]
      exact h2 _ (by have := i.isLt; omega)
  · intro G hG
    simp only [Finset.mem_filter, Sset, Finset.mem_univ, true_and] at hG
    obtain ⟨⟨⟨g, f, hf, rfl⟩, ⟨g', f', hf', hcompl⟩⟩, hfo⟩ := hG
    rw [fo_spec ha] at hfo
    obtain ⟨hlow, hat⟩ := hfo
    have hga : ∀ k < a, coeff k g = 0 := fun k hk => by
      rw [← col0_graph N g f k (by omega)]; exact hlow k hk
    have hga1 : coeff a g ≠ 0 := by rw [← col0_graph N g f a ha]; exact hat
    have hg0 : constantCoeff g = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact hga 0 (by omega)
    have hdiv := (criterion_coeff N g f hg0 hf).mp ⟨g', f', hf', (compl_RG_iff _ _ _ _).mp hcompl⟩
    have hlowf := crit_low N a ha.le g (f - X) hga hga1 hdiv
    refine ⟨(fun i => coeff (a + 1 + i.val) g, fun i => coeff ((N - a + 1) / 2 + i.val) f),
      Finset.mem_univ _, ?_⟩
    apply graph_congr N a _ _ _ _ ha.le (gcan_low a _ _)
    · intro k hk
      rcases lt_trichotomy k a with hk' | rfl | hk'
      · rw [gcan_low a _ _ k hk', hga k hk']
      · rw [gcan_a]; exact (zmod2_ne hga1).symm
      · rw [gcan_coeff' a _ _ k hk' (by omega)]
        show coeff (a + 1 + (k - (a + 1))) g = coeff k g
        rw [show a + 1 + (k - (a + 1)) = k by omega]
    · intro k hk
      by_cases hke : (N - a + 1) / 2 ≤ k
      · rw [fcan_coeff' _ _ _ k hke hk]
        show coeff ((N - a + 1) / 2 + (k - (N - a + 1) / 2)) f = coeff k f
        rw [show (N - a + 1) / 2 + (k - (N - a + 1) / 2) = k by omega]
      · rw [fcan_low' _ _ _ k (by omega)]
        have := hlowf k (by omega)
        rw [map_sub, coeff_X, sub_eq_zero] at this
        exact this.symm

theorem sum_reflect_Icc (N : ℕ) (h : ℕ → ℕ) :
    ∑ a ∈ Finset.Icc 1 (N - 1), h (N - a) = ∑ M ∈ Finset.Icc 1 (N - 1), h M := by
  apply Finset.sum_nbij' (fun a => N - a) (fun M => N - M)
  · intro a ha; simp only [Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc] at ha; omega
  · intro a ha; simp only [Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc] at ha; omega
  · intro a ha; rfl

theorem card_S0 (N : ℕ) (hN : 0 < N) :
    ((Sset N).filter fun G => G ⟨0, hN⟩ ⟨0, hN⟩ = 0).card =
      1 + ∑ M ∈ Finset.Icc 1 (N - 1), 2 ^ (M - 1) * 2 ^ (M / 2) := by
  classical
  set S0 := (Sset N).filter fun G => G ⟨0, hN⟩ ⟨0, hN⟩ = 0 with hS0
  have hmaps : ∀ G ∈ S0, fo N G ∈ Finset.Icc 1 N := by
    intro G hG
    simp only [hS0, Finset.mem_filter] at hG
    simp only [Finset.mem_Icc]
    refine ⟨?_, fo_le N G⟩
    by_contra h0
    have h0' : fo N G = 0 := by omega
    rw [fo_spec hN] at h0'
    apply h0'.2
    simp only [col0, dif_pos hN]
    exact hG.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [show Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
  rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have htop : (S0.filter fun G => fo N G = N).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨fun _ _ => 0, ?_⟩
    ext G
    simp only [hS0, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hG, -⟩, hfo⟩
      exact S0_zero_col hG hfo
    · rintro rfl
      refine ⟨⟨zero_mem_S N, rfl⟩, ?_⟩
      classical
      unfold fo
      rw [dif_neg]
      push_neg
      intro k hk
      simp [col0, hk]
  rw [htop]
  congr 1
  rw [← sum_reflect_Icc N (fun M => 2 ^ (M - 1) * 2 ^ (M / 2))]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Finset.mem_Icc] at ha
  rw [show (S0.filter fun G => fo N G = a) = (Sset N).filter (fun G => fo N G = a) by
    ext G
    simp only [hS0, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      have := (fo_spec (show a < N by omega)).mp h2
      have h00 := this.1 0 (by omega)
      simpa [col0, hN] using h00]
  rw [fiber_card N a ha.1 (by omega)]

/-- **A401496, Corollary 3**: the number of labeled Riordan graphs of order n whose complement is
a labeled Riordan graph is `cnt n = 1 + Σ_{k=1}^{n-1} 2^⌊3(k−1)/2⌋`. -/
theorem aR_eq (n : ℕ) (hn : 1 ≤ n) : aR n = cnt n := by
  classical
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    have : aR 1 = 1 := by
      unfold aR
      rw [Finset.card_eq_one]
      refine ⟨fun c => c.elim0, ?_⟩
      ext G
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; funext c; exact c.elim0
      · intro _
        exact ⟨⟨0, X, by simp, funext fun c => c.elim0⟩, ⟨0, X, by simp, funext fun c => c.elim0⟩⟩
    rw [this]
    simp [cnt]
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have hN : 0 < N := by omega
    have hA : aR (N + 1) = (Sset N).card := by
      unfold aR Sset; rfl
    rw [hA, card_S_half N hN, card_S0 N hN, cnt_eq (N + 1) (by omega),
      show N + 1 - 2 = N - 1 by omega, mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro M hM
    simp only [Finset.mem_Icc] at hM
    rw [← pow_add, ← pow_succ']
    congr 1
    omega

/-- First conjecture of the entry for the actual count: a(n+2) = 8a(n) − 4 (n ≥ 1). -/
theorem oeis_A401496_rec (n : ℕ) (hn : 1 ≤ n) : aR (n + 2) + 4 = 8 * aR n := by
  rw [aR_eq n hn, aR_eq (n + 2) (by omega)]
  exact rec8 n hn

/-! ## The five conjectures of the entry for the actual count -/

theorem oeis_A401496_diff (n : ℕ) (hn : 1 ≤ n) : aR (n + 1) = aR n + 2 ^ (3 * (n - 1) / 2) := by
  rw [aR_eq (n + 1) (by omega), aR_eq n hn]
  exact cnt_succ n hn

theorem oeis_A401496_sum (n : ℕ) (hn : 1 ≤ n) :
    aR n = 1 + ∑ k ∈ Finset.Icc 1 (n - 1), 2 ^ (3 * (k - 1) / 2) := by
  rw [aR_eq n hn]
  rfl

theorem oeis_A401496_closed (k : ℕ) :
    7 * aR (2 * k + 1) = 3 * 8 ^ k + 4 ∧ 7 * aR (2 * k + 2) = 10 * 8 ^ k + 4 := by
  rw [aR_eq _ (by omega), aR_eq _ (by omega)]
  exact closed k

/-- A001651: the numbers not divisible by 3 (offset 0). -/
noncomputable def A001651 (k : ℕ) : ℕ := Nat.nth (fun m => ¬ 3 ∣ m) k

/-- A113836(m) = Σ_{i=1}^{m} 2^(A001651(i−1) − 1). -/
noncomputable def A113836 (m : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 m, 2 ^ (A001651 (i - 1) - 1)

theorem count_not3 (m : ℕ) : Nat.count (fun k => ¬ 3 ∣ k) m = m - (m + 2) / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.count_succ, ih]
    split_ifs with h <;> omega

theorem A001651_eq (i : ℕ) (hi : 1 ≤ i) : A001651 (i - 1) = (3 * i - 1) / 2 := by
  have hp : ¬ 3 ∣ (3 * i - 1) / 2 := by omega
  have hc : Nat.count (fun k => ¬ 3 ∣ k) ((3 * i - 1) / 2) = i - 1 := by
    rw [count_not3]; omega
  unfold A001651
  rw [← hc]
  exact Nat.nth_count hp

theorem oeis_A401496_A113836 (n : ℕ) (hn : 1 ≤ n) : aR n = A113836 (n - 1) + 1 := by
  rw [oeis_A401496_sum n hn, add_comm]
  unfold A113836
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_Icc] at hk
  rw [A001651_eq k hk.1]
  congr 1
  omega

theorem aR_one : aR 1 = 1 := by rw [aR_eq 1 le_rfl]; simp [cnt]

theorem aR_two : aR 2 = 2 := by
  rw [show 2 = 1 + 1 from rfl, oeis_A401496_diff 1 le_rfl, aR_one]
  norm_num

theorem aR_three : aR 3 = 4 := by
  rw [show 3 = 2 + 1 from rfl, oeis_A401496_diff 2 (by norm_num), aR_two]
  norm_num

open PowerSeries in
/-- The g.f. of the entry: Σ_{n≥1} a(n)xⁿ = x(1 − 2x)(1 + 3x)/((1 − x)(1 − 8x²)). -/
theorem oeis_A401496_gf :
    ((1 - PowerSeries.X) * (1 - 8 * PowerSeries.X ^ 2) : ℤ⟦X⟧) *
        PowerSeries.mk (fun n => if n = 0 then 0 else (aR n : ℤ)) =
      PowerSeries.X * (1 - 2 * PowerSeries.X) * (1 + 3 * PowerSeries.X) := by
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then 0 else (aR n : ℤ)) with hA
  have e1 : ((1 - PowerSeries.X) * (1 - 8 * PowerSeries.X ^ 2) : ℤ⟦X⟧) * A =
      A - PowerSeries.X ^ 1 * A - (8 : ℤ) • (PowerSeries.X ^ 2 * A) +
        (8 : ℤ) • (PowerSeries.X ^ 3 * A) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have e2 : (PowerSeries.X * (1 - 2 * PowerSeries.X) * (1 + 3 * PowerSeries.X) : ℤ⟦X⟧) =
      PowerSeries.X ^ 1 + PowerSeries.X ^ 2 - (6 : ℤ) • PowerSeries.X ^ 3 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [e1, e2]
  ext n
  simp only [hA, map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, smul_eq_mul]
  match n with
  | 0 => simp
  | 1 => simp [aR_one, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  | 2 => simp [aR_one, aR_two, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  | 3 => simp [aR_one, aR_two, aR_three, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  | m + 4 =>
    have h1 : (aR (m + 1 + 2) : ℤ) + 4 = 8 * aR (m + 1) := by
      exact_mod_cast oeis_A401496_rec (m + 1) (by omega)
    have h2 : (aR (m + 2 + 2) : ℤ) + 4 = 8 * aR (m + 2) := by
      exact_mod_cast oeis_A401496_rec (m + 2) (by omega)
    simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
    linear_combination h2 - h1

end A401496

#print axioms A401496.criterion_coeff
#print axioms A401496.aR_eq
#print axioms A401496.oeis_A401496_rec
#print axioms A401496.oeis_A401496_diff
#print axioms A401496.oeis_A401496_sum
#print axioms A401496.oeis_A401496_A113836
#print axioms A401496.oeis_A401496_closed
#print axioms A401496.oeis_A401496_gf
