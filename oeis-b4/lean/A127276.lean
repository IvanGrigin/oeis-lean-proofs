/-
OEIS A127276 (conjecture of R. J. Mathar, 2010), proof of Fav 5.2,
`research/OEIS-B4/fav-5.2/PROOFS.md`, Theorem 3; formalized by Opus C.

Entry. A127276 is the Hankel transform of A127275, i.e.
  A127276(n) = det [ A127275(i+j) ]_{0 ≤ i,j ≤ n},
and A127275 is the "Expansion of (sqrt(1-4x)-x)/(1-4x)".
Conjecture (Mathar): g.f. -(4x-1)(x-1)/(2x-1)^3 and a(n) = 2^n - n(n+1)·2^(n-2).

Definition used here, verbatim from the entry: a power series A over ℚ is the expansion of
(sqrt(1-4x) - x)/(1-4x) iff (1-4x)·A + x = sqrt(1-4x), where sqrt(1-4x) is the power series
with square 1-4x and constant term 1.  Equivalently: ((1-4x)·A + x)^2 = 1-4x and A(0) = 1
(the constant term of (1-4x)A + x is A(0)).  `exists_unique_A` shows exactly one such A exists,
`coeff_A` identifies its coefficients (C(2m,m) - 4^(m-1) for m ≥ 1, and 1 for m = 0).

Main results:
* `oeis_A127276`   : for that A, det [coeff (i+j) A]_{0≤i,j≤n} = 2^n - n(n+1)·2^n/4
                     (= 2^n - n(n+1)·2^(n-2)) for every n.
* `oeis_A127276_gf`: Σ_n A127276(n) x^n · (1-2x)^3 = (1-x)(1-4x), i.e. the g.f. is
                     -(4x-1)(x-1)/(2x-1)^3.

Route (algebraic version of the paper proof; no integrals): with c(i,k) = C(2i, i+k),
e_0 = 1, e_k = 2 (k ≥ 1), Vandermonde gives C(2(i+j), i+j) = Σ_k e_k c(i,k) c(j,k),
Σ_k e_k c(i,k) = 4^i and Σ_k e_k (-1)^k c(i,k) = [i = 0].  Hence the Hankel matrix factors as
L · (D + D W C Wᵀ D) · Lᵀ with L = [c(i,k)] unitriangular, D = diag(e), W = [1, (-1)^k],
C = diag(-1/4, 1/4); the Weinstein–Aronszajn identity reduces the determinant to 2×2.
-/
import Mathlib

open Finset Matrix

namespace A127276

/-! ### 1. Binomial identities -/

/-- Folding a sum over `0..2i` around its middle term. -/
theorem fold (F : ℕ → ℚ) (i : ℕ) :
    ∑ r ∈ range (2 * i + 1), F r =
      F i + ∑ k ∈ range i, (F (i - (k + 1)) + F (i + (k + 1))) := by
  rw [show 2 * i + 1 = i + (i + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ',
    sum_add_distrib, ← Finset.sum_range_reflect F i]
  have : ∀ k ∈ range i, F (i - 1 - k) = F (i - (k + 1)) := by
    intro k _; congr 1; omega
  rw [Finset.sum_congr rfl this, add_zero]
  ring

/-- The weights e_0 = 1, e_k = 2. -/
def e (k : ℕ) : ℚ := if k = 0 then 1 else 2

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_succ (k : ℕ) : e (k + 1) = 2 := by simp [e]

theorem wfold (h : ℕ → ℚ) (i n : ℕ) (hi : i ≤ n) (hz : ∀ k, i < k → h k = 0) :
    ∑ k ∈ range (n + 1), e k * h k = h 0 + 2 * ∑ k ∈ range i, h (k + 1) := by
  rw [Finset.sum_range_succ', e_zero, one_mul, add_comm]
  simp only [e_succ]
  rw [← Finset.mul_sum]
  congr 2
  symm
  apply Finset.sum_subset (fun x hx => by simp at hx ⊢; omega)
  intro k hk hk'
  simp at hk hk'
  exact hz _ (by omega)

theorem choose_vanish (i k : ℕ) (hk : i < k) : ((2 * i).choose (i + k) : ℚ) = 0 := by
  rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem sumP (i n : ℕ) (hi : i ≤ n) :
    ∑ k ∈ range (n + 1), e k * ((2 * i).choose (i + k) : ℚ) = 4 ^ i := by
  rw [wfold _ i n hi (fun k hk => choose_vanish i k hk)]
  have h4 : (4 : ℚ) ^ i = ∑ r ∈ range (2 * i + 1), ((2 * i).choose r : ℚ) := by
    rw [show (4 : ℚ) ^ i = 2 ^ (2 * i) by rw [pow_mul]; norm_num]
    exact_mod_cast (Nat.sum_range_choose (2 * i)).symm
  rw [h4, fold (fun r => ((2 * i).choose r : ℚ)), add_zero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [Nat.choose_symm_of_eq_add (show 2 * i = (i - (k + 1)) + (i + (k + 1)) by omega)]
  ring

theorem altsum (i : ℕ) :
    ∑ r ∈ range (2 * i + 1), (-1 : ℚ) ^ r * ((2 * i).choose r : ℚ) = if i = 0 then 1 else 0 := by
  have h := Int.alternating_sum_range_choose (n := 2 * i)
  have hq : ∑ r ∈ range (2 * i + 1), (-1 : ℚ) ^ r * ((2 * i).choose r : ℚ) =
      ((∑ r ∈ range (2 * i + 1), ((-1) ^ r * (2 * i).choose r : ℤ) : ℤ) : ℚ) := by
    push_cast; rfl
  rw [hq, h]
  by_cases h0 : i = 0 <;> simp [h0]

theorem neg_one_pow_sub (i k : ℕ) (hk : k + 1 ≤ i) :
    (-1 : ℚ) ^ (i - (k + 1)) = (-1) ^ i * (-1) ^ (k + 1) := by
  have h1 : (-1 : ℚ) ^ i = (-1) ^ (i - (k + 1)) * (-1) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

theorem sumQ (i n : ℕ) (hi : i ≤ n) :
    ∑ k ∈ range (n + 1), e k * ((-1 : ℚ) ^ k * ((2 * i).choose (i + k) : ℚ)) =
      if i = 0 then 1 else 0 := by
  rw [wfold _ i n hi (fun k hk => by rw [choose_vanish i k hk, mul_zero])]
  have key : ∑ r ∈ range (2 * i + 1), (-1 : ℚ) ^ r * ((2 * i).choose r : ℚ) =
      (-1) ^ i * ((-1 : ℚ) ^ 0 * ((2 * i).choose (i + 0) : ℚ) +
        2 * ∑ k ∈ range i, (-1 : ℚ) ^ (k + 1) * ((2 * i).choose (i + (k + 1)) : ℚ)) := by
    rw [fold (fun r => (-1 : ℚ) ^ r * ((2 * i).choose r : ℚ)), mul_add, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range] at hk
      rw [Nat.choose_symm_of_eq_add (show 2 * i = (i - (k + 1)) + (i + (k + 1)) by omega),
        neg_one_pow_sub i k (by omega), pow_add]
      ring
  rw [altsum] at key
  by_cases h0 : i = 0
  · subst h0; simp
  · rw [if_neg h0] at key ⊢
    rcases mul_eq_zero.1 key.symm with h | h
    · exact absurd h (pow_ne_zero _ (by norm_num))
    · exact h

theorem vand_le (i j n : ℕ) (hij : i ≤ j) (hi : i ≤ n) :
    ∑ k ∈ range (n + 1), e k * (((2 * i).choose (i + k) : ℚ) * ((2 * j).choose (j + k) : ℚ)) =
      ((2 * (i + j)).choose (i + j) : ℚ) := by
  rw [wfold _ i n hi (fun k hk => by rw [choose_vanish i k hk, zero_mul])]
  have hv : ((2 * (i + j)).choose (i + j) : ℚ) =
      ∑ r ∈ range (2 * i + 1), ((2 * i).choose r : ℚ) * ((2 * j).choose (i + j - r) : ℚ) := by
    rw [show 2 * (i + j) = 2 * i + 2 * j by ring, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    symm
    apply Finset.sum_subset (fun x hx => by simp at hx ⊢; omega)
    intro r hr hr'
    simp at hr hr'
    rw [Nat.choose_eq_zero_of_lt (by omega : 2 * i < r)]; simp
  rw [hv, fold (fun r => ((2 * i).choose r : ℚ) * ((2 * j).choose (i + j - r) : ℚ)),
    Finset.mul_sum]
  congr 1
  · simp only [add_zero, Nat.add_sub_cancel_left]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [Nat.choose_symm_of_eq_add (show 2 * i = (i - (k + 1)) + (i + (k + 1)) by omega),
      show i + j - (i - (k + 1)) = j + (k + 1) by omega,
      show i + j - (i + (k + 1)) = j - (k + 1) by omega,
      Nat.choose_symm_of_eq_add (show 2 * j = (j - (k + 1)) + (j + (k + 1)) by omega)]
    ring

theorem vand (i j n : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    ∑ k ∈ range (n + 1), e k * (((2 * i).choose (i + k) : ℚ) * ((2 * j).choose (j + k) : ℚ)) =
      ((2 * (i + j)).choose (i + j) : ℚ) := by
  rcases le_total i j with h | h
  · exact vand_le i j n h hi
  · have := vand_le j i n h hj
    rw [add_comm j i] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro k _; ring

theorem sum_e (n : ℕ) : ∑ k ∈ range (n + 1), e k = 2 * n + 1 := by
  induction n with
  | zero => simp [e]
  | succ n ih => rw [Finset.sum_range_succ, ih, e_succ]; push_cast; ring

theorem sum_e_alt (n : ℕ) : ∑ k ∈ range (n + 1), e k * (-1) ^ k = (-1 : ℚ) ^ n := by
  induction n with
  | zero => simp [e]
  | succ n ih => rw [Finset.sum_range_succ, ih, e_succ, pow_succ]; ring

/-! ### 2. The sequence A127275 in closed form -/

/-- Closed form of A127275: a(0) = 1, a(m) = C(2m,m) - 4^(m-1) for m ≥ 1. -/
def a0 : ℕ → ℚ
  | 0 => 1
  | m + 1 => ((m + 1).centralBinom : ℚ) - 4 ^ m

theorem a0_eq (i j : ℕ) :
    a0 (i + j) = ((2 * (i + j)).choose (i + j) : ℚ) - (1 / 4) * (4 ^ i * 4 ^ j) +
      (1 / 4) * ((if i = 0 then 1 else 0) * (if j = 0 then 1 else 0)) := by
  rcases Nat.eq_zero_or_pos (i + j) with h | h
  · have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi hj; simp [a0]
  · obtain ⟨m, hm⟩ : ∃ m, i + j = m + 1 := ⟨i + j - 1, by omega⟩
    have hz : (if i = 0 then (1 : ℚ) else 0) * (if j = 0 then 1 else 0) = 0 := by
      split_ifs <;> first | omega | simp
    rw [hz, ← pow_add, hm, a0, Nat.centralBinom_eq_two_mul_choose, pow_succ]
    ring

/-! ### 3. The factorization of the Hankel matrix -/

/-- Hankel matrix of order n+1 of a sequence. -/
def hankelOf (a : ℕ → ℚ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i j => a ((i : ℕ) + j)

variable (n : ℕ)

def L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i k => ((2 * (i : ℕ)).choose (i + k) : ℚ)

def D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.diagonal fun k => e k

def W : Matrix (Fin (n + 1)) (Fin 2) ℚ := Matrix.of fun k c => ![1, (-1 : ℚ) ^ (k : ℕ)] c

def Cm : Matrix (Fin 2) (Fin 2) ℚ := !![-1 / 4, 0; 0, 1 / 4]

def Mm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  D n + (D n * W n) * (Cm * (D n * W n)ᵀ)

theorem fin_le (i : Fin (n + 1)) : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.2

theorem LU0 (i : Fin (n + 1)) : (L n * (D n * W n)) i 0 = 4 ^ (i : ℕ) := by
  rw [← Matrix.mul_assoc, Matrix.mul_apply]
  simp only [D, Matrix.mul_diagonal, W, L, Matrix.of_apply, Matrix.cons_val_zero, mul_one]
  rw [← sumP i n (fin_le n i)]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range
    (fun k => e k * ((2 * (i : ℕ)).choose (i + k) : ℚ)) (n + 1))
  apply Finset.sum_congr rfl; intro k _; ring

theorem LU1 (i : Fin (n + 1)) :
    (L n * (D n * W n)) i 1 = if (i : ℕ) = 0 then 1 else 0 := by
  rw [← Matrix.mul_assoc, Matrix.mul_apply]
  simp only [D, Matrix.mul_diagonal, W, L, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← sumQ i n (fin_le n i)]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range
    (fun k => e k * ((-1 : ℚ) ^ k * ((2 * (i : ℕ)).choose (i + k) : ℚ))) (n + 1))
  apply Finset.sum_congr rfl; intro k _; ring

theorem factor : hankelOf a0 n = L n * Mm n * (L n)ᵀ := by
  have h2 : L n * ((D n * W n) * (Cm * (D n * W n)ᵀ)) * (L n)ᵀ =
      (L n * (D n * W n)) * Cm * (L n * (D n * W n))ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  ext i j
  rw [Mm, Matrix.mul_add, Matrix.add_mul, h2, Matrix.add_apply]
  have hD : (L n * D n * (L n)ᵀ) i j = ((2 * ((i : ℕ) + j)).choose (i + j) : ℚ) := by
    rw [Matrix.mul_apply]
    simp only [D, Matrix.mul_diagonal, Matrix.transpose_apply, L, Matrix.of_apply]
    refine Eq.trans ?_ (vand i j n (fin_le n i) (fin_le n j))
    refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun k => e k *
      (((2 * (i : ℕ)).choose (i + k) : ℚ) * ((2 * (j : ℕ)).choose (j + k) : ℚ))) (n + 1))
    apply Finset.sum_congr rfl; intro k _; ring
  have hU : ((L n * (D n * W n)) * Cm * (L n * (D n * W n))ᵀ) i j =
      -(1 / 4) * (4 ^ (i : ℕ) * 4 ^ (j : ℕ)) +
        (1 / 4) * ((if (i : ℕ) = 0 then 1 else 0) * (if (j : ℕ) = 0 then 1 else 0)) := by
    have h0 := LU0 n
    have h1 := LU1 n
    set P := L n * (D n * W n) with hP
    clear_value P
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, h0, h1, Cm,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val']
    ring
  rw [hD, hU, hankelOf, Matrix.of_apply, a0_eq]
  ring

theorem detL : (L n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (L n) ?_]
  · apply Finset.prod_eq_one
    intro i _
    simp only [L, Matrix.of_apply]
    rw [show (i : ℕ) + i = 2 * i by ring, Nat.choose_self]; simp
  · intro i j hij
    have hij' : (i : ℕ) < j := by simpa using hij
    simp only [L, Matrix.of_apply]
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem detD : (D n).det = 2 ^ n := by
  rw [D, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, e_zero, e_succ, one_mul]
  simp

theorem gram : (W n)ᵀ * D n * W n = !![(2 * n + 1 : ℚ), (-1) ^ n; (-1) ^ n, 2 * n + 1] := by
  have hs : ∀ c d : Fin 2, ((W n)ᵀ * D n * W n) c d =
      ∑ k : Fin (n + 1), W n k c * e k * W n k d := by
    intro c d
    rw [Matrix.mul_apply]
    simp only [D, Matrix.mul_diagonal, Matrix.transpose_apply]
  have s1 : ∑ k : Fin (n + 1), e k = 2 * n + 1 :=
    (Fin.sum_univ_eq_sum_range (fun k => e k) (n + 1)).trans (sum_e n)
  have s2 : ∑ k : Fin (n + 1), e k * (-1) ^ (k : ℕ) = (-1) ^ n :=
    (Fin.sum_univ_eq_sum_range (fun k => e k * (-1) ^ k) (n + 1)).trans (sum_e_alt n)
  ext c d
  rw [hs]
  fin_cases c <;> fin_cases d <;>
    simp only [W, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.empty_val',
      one_mul, mul_one]
  · exact s1
  · exact s2
  · rw [← s2]; apply Finset.sum_congr rfl; intro k _; ring
  · rw [← s1]; apply Finset.sum_congr rfl; intro k _
    rw [mul_comm, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

theorem detM : (Mm n).det = 2 ^ n * (1 - (n * (n + 1) : ℚ) / 4) := by
  have hM : Mm n = D n * (1 + W n * (Cm * (W n)ᵀ * D n)) := by
    simp only [Mm, Matrix.transpose_mul, D, Matrix.diagonal_transpose, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_assoc]
  rw [hM, Matrix.det_mul, Matrix.det_one_add_mul_comm, detD,
    show Cm * (W n)ᵀ * D n * W n = Cm * ((W n)ᵀ * D n * W n) by
      simp only [Matrix.mul_assoc], gram, Matrix.det_fin_two]
  have hsq : (-1 : ℚ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  simp only [Cm, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.empty_val', Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  linear_combination ((2 : ℚ) ^ n / 16) * hsq

/-- det [a0(i+j)]_{0≤i,j≤n} = 2^n - n(n+1)·2^n/4. -/
theorem det_hankel : (hankelOf a0 n).det = 2 ^ n - n * (n + 1) * 2 ^ n / 4 := by
  rw [factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, detL, detM]
  ring

/-! ### 4. A127275 from its definition -/

open PowerSeries

/-- Generating function of the Catalan numbers. -/
noncomputable def Cat : ℚ⟦X⟧ := PowerSeries.mk fun m => (catalan m : ℚ)

theorem Cat_eq : Cat = 1 + X * Cat ^ 2 := by
  ext m
  rcases m with _ | m
  · simp [Cat]
  · rw [map_add, coeff_succ_X_mul, pow_two, coeff_mul, coeff_one]
    simp only [Cat, coeff_mk, catalan_succ']
    push_cast
    simp

/-- sqrt(1-4x) = 1 - 2x·Cat(x). -/
noncomputable def S0 : ℚ⟦X⟧ := 1 - 2 * X * Cat

theorem S0_sq : S0 ^ 2 = 1 - 4 * X := by
  rw [S0]; linear_combination (-4 * X) * Cat_eq

theorem S0_const : constantCoeff S0 = 1 := by simp [S0]

theorem sqrt_unique (S : ℚ⟦X⟧) (h : S ^ 2 = 1 - 4 * X) (h0 : constantCoeff S = 1) : S = S0 := by
  have h1 : (S - S0) * (S + S0) = 0 := by linear_combination h - S0_sq
  have h2 : S + S0 ≠ 0 := by
    intro h3
    have := congrArg constantCoeff h3
    rw [map_add, h0, S0_const, map_zero] at this
    norm_num at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2)

/-- The series of the closed form. -/
noncomputable def A0 : ℚ⟦X⟧ := PowerSeries.mk a0

theorem A0_spec : (1 - 4 * X) * A0 + X = S0 := by
  have h4 : (4 : ℚ⟦X⟧) = C 4 := (map_ofNat C 4).symm
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat C 2).symm
  have hl : (1 - 4 * X) * A0 + X = A0 - C 4 * (X * A0) + X := by rw [h4]; ring
  have hr : S0 = 1 - C 2 * (X * Cat) := by rw [S0, h2]; ring
  rw [hl, hr]
  ext m
  rcases m with _ | m
  · simp [A0, a0]
  · simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X, coeff_one, A0, Cat,
      coeff_mk]
    rcases m with _ | k
    · have hc : Nat.centralBinom 1 = 2 := by decide
      simp [a0, hc]; norm_num
    · simp only [a0, Nat.add_one_ne_zero, if_false, zero_sub,
        show ¬ (k + 1 + 1 = 1) by omega, mul_zero, add_zero]
      have h1 := Nat.succ_mul_centralBinom_succ (k + 1)
      have h2 := succ_mul_catalan_eq_centralBinom (k + 1)
      have h1' : ((k : ℚ) + 2) * ((k + 1 + 1).centralBinom : ℚ) =
          2 * (2 * (k + 1) + 1) * ((k + 1).centralBinom : ℚ) := by exact_mod_cast h1
      have h2' : ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = ((k + 1).centralBinom : ℚ) := by
        exact_mod_cast h2
      have hk : (k : ℚ) + 2 ≠ 0 := by positivity
      apply mul_left_cancel₀ hk
      rw [pow_succ]
      linear_combination h1' + 2 * h2'

theorem A0_const : constantCoeff A0 = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [A0, a0]

/-- "Expansion of (sqrt(1-4x)-x)/(1-4x)": the defining property of A127275. -/
def IsA127275 (A : ℚ⟦X⟧) : Prop :=
  ((1 - 4 * X) * A + X) ^ 2 = 1 - 4 * X ∧ constantCoeff A = 1

theorem isA127275_iff (A : ℚ⟦X⟧) : IsA127275 A ↔ A = A0 := by
  constructor
  · rintro ⟨h, h0⟩
    have hc : constantCoeff ((1 - 4 * X) * A + X) = 1 := by simp [h0]
    have hS := sqrt_unique _ h hc
    rw [← A0_spec] at hS
    have hne : (1 - 4 * X : ℚ⟦X⟧) ≠ 0 := by
      intro h'
      have := congrArg constantCoeff h'
      simp at this
    have : (1 - 4 * X) * (A - A0) = 0 := by linear_combination hS
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hne)
  · rintro rfl
    exact ⟨by rw [A0_spec, S0_sq], A0_const⟩

theorem exists_unique_A : ∃! A : ℚ⟦X⟧, IsA127275 A :=
  ⟨A0, (isA127275_iff A0).2 rfl, fun A hA => (isA127275_iff A).1 hA⟩

/-- Coefficients of A127275: a(0) = 1, a(m) = C(2m,m) - 4^(m-1) for m ≥ 1. -/
theorem coeff_A (A : ℚ⟦X⟧) (hA : IsA127275 A) (m : ℕ) : coeff m A = a0 m := by
  rw [(isA127275_iff A).1 hA, A0, coeff_mk]

/-! ### 5. The entry A127276 -/

/-- **OEIS A127276** (Mathar's conjecture): the Hankel transform of A127275 is
2^n - n(n+1)·2^(n-2) for every n ≥ 0. -/
theorem oeis_A127276 (A : ℚ⟦X⟧) (hA : IsA127275 A) (n : ℕ) :
    (hankelOf (fun m => coeff m A) n).det = 2 ^ n - n * (n + 1) * 2 ^ n / 4 := by
  have : (fun m => coeff m A) = a0 := funext (coeff_A A hA)
  rw [this, det_hankel]

/-- **OEIS A127276, g.f.** (Mathar's conjecture): Σ a(n) x^n = (1-x)(1-4x)/(1-2x)^3. -/
theorem oeis_A127276_gf (A : ℚ⟦X⟧) (hA : IsA127275 A) :
    PowerSeries.mk (fun n => (hankelOf (fun m => coeff m A) n).det) * (1 - 2 * X) ^ 3 =
      (1 - X) * (1 - 4 * X) := by
  have hf : PowerSeries.mk (fun n => (hankelOf (fun m => coeff m A) n).det) =
      PowerSeries.mk (fun n => (2 : ℚ) ^ n - n * (n + 1) * 2 ^ n / 4) := by
    congr 1; funext n; exact oeis_A127276 A hA n
  rw [hf]
  set f : ℕ → ℚ := fun n => (2 : ℚ) ^ n - n * (n + 1) * 2 ^ n / 4 with hfdef
  have e1 : PowerSeries.mk f * (1 - 2 * X) ^ 3 =
      PowerSeries.mk f - C 6 * (X ^ 1 * PowerSeries.mk f) + C 12 * (X ^ 2 * PowerSeries.mk f) -
        C 8 * (X ^ 3 * PowerSeries.mk f) := by
    rw [show (C 6 : ℚ⟦X⟧) = 6 from map_ofNat C 6, show (C 12 : ℚ⟦X⟧) = 12 from map_ofNat C 12,
      show (C 8 : ℚ⟦X⟧) = 8 from map_ofNat C 8]
    ring
  have e2 : (1 - X) * (1 - 4 * X) = (1 : ℚ⟦X⟧) - C 5 * X ^ 1 + C 4 * X ^ 2 := by
    rw [show (C 5 : ℚ⟦X⟧) = 5 from map_ofNat C 5, show (C 4 : ℚ⟦X⟧) = 4 from map_ofNat C 4]
    ring
  rw [e1, e2]
  ext m
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, coeff_mk]
  rcases m with _ | _ | _ | m
  · simp [hfdef]
  · simp [hfdef]; norm_num
  · simp [hfdef]; norm_num
  · have h1 : ¬ (m + 1 + 1 + 1 = 1) := by omega
    have h2 : ¬ (m + 1 + 1 + 1 = 2) := by omega
    have h3 : ¬ (m + 1 + 1 + 1 = 0) := by omega
    simp only [h1, h2, h3, if_false, show 1 ≤ m + 1 + 1 + 1 by omega,
      show 2 ≤ m + 1 + 1 + 1 by omega, show 3 ≤ m + 1 + 1 + 1 by omega, if_true,
      show m + 1 + 1 + 1 - 1 = m + 2 by omega, show m + 1 + 1 + 1 - 2 = m + 1 by omega,
      show m + 1 + 1 + 1 - 3 = m by omega, hfdef]
    push_cast
    ring

end A127276

#print axioms A127276.det_hankel
#print axioms A127276.exists_unique_A
#print axioms A127276.oeis_A127276
#print axioms A127276.oeis_A127276_gf
