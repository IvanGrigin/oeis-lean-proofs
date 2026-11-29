import Mathlib

/-!
# OEIS A373226 (S. Ghoshal, 2024): points of the diagonal Vicsek fractal in an n × n square

Definition (as in the entry's program): the level-K diagonal Vicsek matrix is obtained from the seed
[[1,0,1],[0,1,0],[1,0,1]] by K substitutions, so cell (i, j) of the 3^K × 3^K matrix is 1 iff every
pair of base-3 digits (i_k, j_k) is a 1-cell of the seed, i.e. i_k ≡ j_k (mod 2) (`F`).
a(n) counts the 1-cells in the centre n × n window: rows and columns c − ⌊n/2⌋, …, c − ⌊n/2⌋ + n − 1
with c = (3^K − 1)/2 (`c K`), for any K large enough (we take K = n; `aK_succ` shows the count does not
depend on K).

Conjecture of the entry proved here (`oeis_A373226_triple`): a(3n) = 5·a(n).
-/

open Finset

namespace A373226

/-- Cell `(i, j)` of the diagonal Vicsek fractal (base-3 digits of equal parity). -/
def F (i j : ℕ) : Bool :=
  if i = 0 ∧ j = 0 then true else (i % 3 % 2 == j % 3 % 2) && F (i / 3) (j / 3)
termination_by i + j
decreasing_by omega

lemma F_zero : F 0 0 = true := by rw [F]; simp

lemma F_unfold (i j : ℕ) : F i j = ((i % 3 % 2 == j % 3 % 2) && F (i / 3) (j / 3)) := by
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h; simp [F_zero]
  · rw [F, if_neg h]

lemma F_digit (i j d e : ℕ) (hd : d < 3) (he : e < 3) :
    F (3 * i + d) (3 * j + e) = ((d % 2 == e % 2) && F i j) := by
  rw [F_unfold]
  rw [show (3 * i + d) % 3 = d by omega, show (3 * j + e) % 3 = e by omega,
    show (3 * i + d) / 3 = i by omega, show (3 * j + e) / 3 = j by omega]

/-- The centre `c K = (3^K − 1)/2`. -/
def c : ℕ → ℕ
  | 0 => 0
  | K + 1 => 3 * c K + 1

lemma two_c (K : ℕ) : 2 * c K + 1 = 3 ^ K := by
  induction K with
  | zero => rfl
  | succ K ih => rw [c, pow_succ]; omega

/-- The fractal in coordinates relative to the centre. -/
def Fz (K : ℕ) (x y : ℤ) : Prop := F ((c K : ℤ) + x).toNat ((c K : ℤ) + y).toNat = true

instance (K : ℕ) (x y : ℤ) : Decidable (Fz K x y) := by unfold Fz; infer_instance

/-- One balanced-ternary digit. -/
lemma step (K : ℕ) (x y e f : ℤ) (hx : |x| ≤ c K) (hy : |y| ≤ c K) (he : |e| ≤ 1) (hf : |f| ≤ 1) :
    Fz (K + 1) (3 * x + e) (3 * y + f) ↔ ((e = 0 ↔ f = 0) ∧ Fz K x y) := by
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (c K : ℤ) + x by rw [abs_le] at hx; omega)
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (c K : ℤ) + y by rw [abs_le] at hy; omega)
  rw [abs_le] at he hf
  obtain ⟨d, hde⟩ : ∃ d : ℕ, (d : ℤ) = 1 + e := ⟨(1 + e).toNat, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨d', hdf⟩ : ∃ d : ℕ, (d : ℤ) = 1 + f := ⟨(1 + f).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hd : d < 3 := by omega
  have hd' : d' < 3 := by omega
  have h1 : ((c (K + 1) : ℕ) : ℤ) + (3 * x + e) = ((3 * i + d : ℕ) : ℤ) := by
    push_cast [c]; omega
  have h2 : ((c (K + 1) : ℕ) : ℤ) + (3 * y + f) = ((3 * j + d' : ℕ) : ℤ) := by
    push_cast [c]; omega
  unfold Fz
  rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast, hi, hj, Int.toNat_natCast, Int.toNat_natCast,
    F_digit i j d d' hd hd']
  simp only [Bool.and_eq_true, beq_iff_eq]
  have : (d % 2 = d' % 2) ↔ (e = 0 ↔ f = 0) := by omega
  rw [this]

/-- Balanced-ternary decomposition. -/
lemma decomp (K : ℕ) (x : ℤ) (hx : |x| ≤ c (K + 1)) :
    ∃ x' e : ℤ, x = 3 * x' + e ∧ |e| ≤ 1 ∧ |x'| ≤ c K := by
  refine ⟨(x + 1) / 3, x - 3 * ((x + 1) / 3), by ring, ?_, ?_⟩
  · rw [abs_le]; omega
  · rw [abs_le] at hx ⊢; simp only [c] at hx; push_cast at hx; omega

/-- Negation symmetry. -/
lemma neg_sym (K : ℕ) : ∀ x y : ℤ, |x| ≤ c K → |y| ≤ c K → (Fz K (-x) y ↔ Fz K x y) := by
  induction K with
  | zero =>
    intro x y hx _
    have : x = 0 := by simp only [c] at hx; push_cast at hx; exact abs_nonpos_iff.mp hx
    subst this; simp
  | succ K ih =>
    intro x y hx hy
    obtain ⟨x', e, rfl, he, hx'⟩ := decomp K x hx
    obtain ⟨y', f, rfl, hf, hy'⟩ := decomp K y hy
    rw [show -(3 * x' + e) = 3 * (-x') + (-e) by ring,
      step K (-x') y' (-e) f (by rwa [abs_neg]) hy' (by rwa [abs_neg]) hf,
      step K x' y' e f hx' hy' he hf, ih x' y' hx' hy']
    simp only [neg_eq_zero]

/-- Adding a top digit 1 to both coordinates does not change the fractal. -/
lemma F_top (K : ℕ) : ∀ i j : ℕ, i < 3 ^ K → j < 3 ^ K → F (i + 3 ^ K) (j + 3 ^ K) = F i j := by
  induction K with
  | zero =>
    intro i j hi hj
    have : i = 0 := by simpa using hi
    have : j = 0 := by simpa using hj
    subst i j
    rw [F_unfold]; simp [F_zero]
  | succ K ih =>
    intro i j hi hj
    rw [F_unfold, F_unfold i j]
    have e1 : (i + 3 ^ (K + 1)) % 3 = i % 3 := by rw [pow_succ]; omega
    have e2 : (j + 3 ^ (K + 1)) % 3 = j % 3 := by rw [pow_succ]; omega
    have e3 : (i + 3 ^ (K + 1)) / 3 = i / 3 + 3 ^ K := by rw [pow_succ]; omega
    have e4 : (j + 3 ^ (K + 1)) / 3 = j / 3 + 3 ^ K := by rw [pow_succ]; omega
    rw [e1, e2, e3, e4, ih (i / 3) (j / 3) (by rw [pow_succ] at hi; omega) (by rw [pow_succ] at hj; omega)]

lemma Fz_succ (K : ℕ) (x y : ℤ) (hx : |x| ≤ c K) (hy : |y| ≤ c K) : Fz (K + 1) x y ↔ Fz K x y := by
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (c K : ℤ) + x by rw [abs_le] at hx; omega)
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (c K : ℤ) + y by rw [abs_le] at hy; omega)
  have h3 := two_c K
  have h3' : 2 * (c K : ℤ) + 1 = (3 : ℤ) ^ K := by exact_mod_cast h3
  have hi3 : i < 3 ^ K := by rw [abs_le] at hx; omega
  have hj3 : j < 3 ^ K := by rw [abs_le] at hy; omega
  have h1 : ((c (K + 1) : ℕ) : ℤ) + x = ((i + 3 ^ K : ℕ) : ℤ) := by push_cast [c]; omega
  have h2 : ((c (K + 1) : ℕ) : ℤ) + y = ((j + 3 ^ K : ℕ) : ℤ) := by push_cast [c]; omega
  unfold Fz
  rw [h1, h2, hi, hj, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast,
    F_top K i j hi3 hj3]

/-! ### The count -/

/-- The window `[−⌊n/2⌋, n − ⌊n/2⌋)` around the centre. -/
def W (n : ℕ) : Finset ℤ := Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ))

/-- Number of 1-cells of the level-K matrix in the centre `n × n` window. -/
def aK (K n : ℕ) : ℕ := ((W n ×ˢ W n).filter (fun p => Fz K p.1 p.2)).card

/-- A373226: the count at level K = n. -/
def a (n : ℕ) : ℕ := aK n n

lemma mem_W {n : ℕ} {x : ℤ} : x ∈ W n ↔ -((n / 2 : ℕ) : ℤ) ≤ x ∧ x < (n : ℤ) - (n / 2 : ℕ) := by
  simp [W]

lemma W_bound {K n : ℕ} (h : n ≤ 2 * c K) {x : ℤ} (hx : x ∈ W n) : |x| ≤ c K := by
  rw [mem_W] at hx; rw [abs_le]; omega

/-- The level does not matter once the window fits. -/
lemma aK_succ (K n : ℕ) (h : n ≤ 2 * c K) : aK (K + 1) n = aK K n := by
  unfold aK
  congr 1
  refine Finset.filter_congr fun p hp => ?_
  rw [mem_product] at hp
  exact Fz_succ K p.1 p.2 (W_bound h hp.1) (W_bound h hp.2)

lemma c_mono : Monotone c := monotone_nat_of_le_succ fun K => by rw [c]; omega

lemma aK_mono (n K : ℕ) (h : n ≤ 2 * c K) : ∀ j, aK (K + j) n = aK K n := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, aK_succ (K + j) n (h.trans (by have := c_mono (Nat.le_add_right K j); omega)), ih]

/-- The decomposition map `W(3n) → W(n) × {−1,0,1}` (with the swap for even `n`). -/
def ψ (n : ℕ) (x : ℤ) : ℤ × ℤ :=
  if n % 2 = 0 ∧ x = 3 * ((n / 2 : ℕ) : ℤ) - 1 then (-((n / 2 : ℕ) : ℤ), -1)
  else ((x + 1) / 3, x - 3 * ((x + 1) / 3))

def χ (n : ℕ) (q : ℤ × ℤ) : ℤ :=
  if n % 2 = 0 ∧ q.1 = -((n / 2 : ℕ) : ℤ) ∧ q.2 = -1 then 3 * ((n / 2 : ℕ) : ℤ) - 1
  else 3 * q.1 + q.2

def E : Finset ℤ := Icc (-1) 1

lemma ψ_mem (n : ℕ) (x : ℤ) (hx : x ∈ W (3 * n)) : (ψ n x).1 ∈ W n ∧ (ψ n x).2 ∈ E := by
  rw [mem_W] at hx
  unfold ψ; split_ifs with h
  · simp only [mem_W, E, mem_Icc]; omega
  · simp only [mem_W, E, mem_Icc]; omega

lemma χψ (n : ℕ) (x : ℤ) (hx : x ∈ W (3 * n)) : χ n (ψ n x) = x := by
  rw [mem_W] at hx
  unfold ψ χ; split_ifs <;> simp_all <;> omega

lemma χ_mem (n : ℕ) (q : ℤ × ℤ) (h1 : q.1 ∈ W n) (h2 : q.2 ∈ E) : χ n q ∈ W (3 * n) := by
  rw [mem_W] at h1 ⊢; simp only [E, mem_Icc] at h2
  unfold χ; split_ifs <;> omega

lemma ψχ (n : ℕ) (q : ℤ × ℤ) (h1 : q.1 ∈ W n) (h2 : q.2 ∈ E) : ψ n (χ n q) = q := by
  rw [mem_W] at h1; simp only [E, mem_Icc] at h2
  obtain ⟨u, v⟩ := q
  simp only at h1 h2
  unfold χ ψ; split_ifs <;> simp_all [Prod.ext_iff] <;> omega

lemma F_symm : ∀ i j : ℕ, F i j = F j i := by
  have hb : ∀ a b : ℕ, (a == b) = (b == a) := fun a b => by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
  intro i j
  induction hs : i + j using Nat.strong_induction_on generalizing i j with
  | _ s ih =>
  by_cases h0 : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h0; rfl
  · rw [F_unfold, F_unfold j i, ih (i / 3 + j / 3) (by omega) (i / 3) (j / 3) rfl, hb]

lemma Fz_symm (K : ℕ) (x y : ℤ) : Fz K x y ↔ Fz K y x := by
  unfold Fz; rw [F_symm]

lemma neg_sym2 (K : ℕ) (x y : ℤ) (hx : |x| ≤ c K) (hy : |y| ≤ c K) :
    Fz K x (-y) ↔ Fz K x y := by
  rw [Fz_symm, neg_sym K y x hy hx, Fz_symm]

lemma ψ_spec (n : ℕ) (x : ℤ) (hx : x ∈ W (3 * n)) :
    x = 3 * (ψ n x).1 + (ψ n x).2 ∨ x = 3 * (-(ψ n x).1) + (ψ n x).2 := by
  rw [mem_W] at hx
  unfold ψ; split_ifs with hs
  · right; simp only [neg_neg]; omega
  · left; ring

/-- The fractal condition through `ψ`. -/
lemma Fz_ψ (K n : ℕ) (h : n ≤ 2 * c K) (x y : ℤ) (hx : x ∈ W (3 * n)) (hy : y ∈ W (3 * n)) :
    Fz (K + 1) x y ↔ (((ψ n x).2 = 0 ↔ (ψ n y).2 = 0) ∧ Fz K (ψ n x).1 (ψ n y).1) := by
  have hpx := ψ_mem n x hx
  have hpy := ψ_mem n y hy
  have bx := W_bound h hpx.1
  have by' := W_bound h hpy.1
  have ex : |(ψ n x).2| ≤ 1 := by have := hpx.2; simp only [E, mem_Icc] at this; rw [abs_le]; omega
  have ey : |(ψ n y).2| ≤ 1 := by have := hpy.2; simp only [E, mem_Icc] at this; rw [abs_le]; omega
  have sx := ψ_spec n x hx
  have sy := ψ_spec n y hy
  generalize (ψ n x).1 = u at *
  generalize (ψ n x).2 = e at *
  generalize (ψ n y).1 = v at *
  generalize (ψ n y).2 = f at *
  have bu' : |-u| ≤ c K := by rwa [abs_neg]
  have bv' : |-v| ≤ c K := by rwa [abs_neg]
  rcases sx with rfl | rfl <;> rcases sy with rfl | rfl
  · exact step K u v e f bx by' ex ey
  · rw [step K u (-v) e f bx bv' ex ey, neg_sym2 K u v bx by']
  · rw [step K (-u) v e f bu' by' ex ey, neg_sym K u v bx by']
  · rw [step K (-u) (-v) e f bu' bv' ex ey, neg_sym2 K (-u) v bu' by', neg_sym K u v bx by']

/-- **Main count**: `aK (K+1) (3n) = 5 · aK K n` when the window fits. -/
theorem aK_triple (K n : ℕ) (h : n ≤ 2 * c K) : aK (K + 1) (3 * n) = 5 * aK K n := by
  set E5 := (E ×ˢ E).filter (fun q : ℤ × ℤ => (q.1 = 0 ↔ q.2 = 0)) with hE5
  have hE5c : E5.card = 5 := by rw [hE5]; decide
  have hcount : aK (K + 1) (3 * n) =
      (((W n ×ˢ W n).filter (fun p => Fz K p.1 p.2)) ×ˢ E5).card := by
    unfold aK
    refine Finset.card_nbij' (fun p => (((ψ n p.1).1, (ψ n p.2).1), ((ψ n p.1).2, (ψ n p.2).2)))
      (fun q => (χ n (q.1.1, q.2.1), χ n (q.1.2, q.2.2))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      have hψ := (Fz_ψ K n h p.1 p.2 h1 h2).mp h3
      simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_product, hE5]
      exact ⟨⟨⟨(ψ_mem n _ h1).1, (ψ_mem n _ h2).1⟩, hψ.2⟩, ⟨(ψ_mem n _ h1).2, (ψ_mem n _ h2).2⟩, hψ.1⟩
    · intro q hq
      simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_product, hE5] at hq
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩ := hq
      have m1 := χ_mem n (q.1.1, q.2.1) h1 h4
      have m2 := χ_mem n (q.1.2, q.2.2) h2 h5
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq]
      refine ⟨⟨m1, m2⟩, ?_⟩
      rw [Fz_ψ K n h _ _ m1 m2, ψχ n (q.1.1, q.2.1) h1 h4, ψχ n (q.1.2, q.2.2) h2 h5]
      exact ⟨h6, h3⟩
    · intro p hp
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
      simp only [χψ n _ hp.1.1, χψ n _ hp.1.2]
    · intro q hq
      simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_product, hE5] at hq
      obtain ⟨⟨⟨h1, h2⟩, _⟩, ⟨h4, h5⟩, _⟩ := hq
      have e1 := ψχ n (q.1.1, q.2.1) h1 h4
      have e2 := ψχ n (q.1.2, q.2.2) h2 h5
      simp only [e1, e2]
  rw [hcount, card_product, hE5c, mul_comm]
  rfl

lemma le_two_c (n : ℕ) : n ≤ 2 * c n := by
  have := two_c n
  have := Nat.lt_pow_self (show 1 < 3 by norm_num) (n := n)
  omega

/-- **A373226**: `a(3n) = 5 a(n)`. -/
theorem oeis_A373226_triple (n : ℕ) : a (3 * n) = 5 * a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · unfold a
    have h1 : 3 * n ≤ 2 * c (n + 1) := by
      have := le_two_c n; rw [c]; omega
    have h2 := aK_mono (3 * n) (n + 1) h1 (2 * n - 1)
    rw [show n + 1 + (2 * n - 1) = 3 * n by omega] at h2
    rw [h2, aK_triple n n (le_two_c n)]

end A373226

#print axioms A373226.oeis_A373226_triple
