/-
OEIS A401899 (Scott M. Foltz): a(4·F(k)) = 3·F(k) for k ≥ 4, where a(n) is the number of distinct
eigenvalues of the Laplacian of the weighted n-cycle whose edge {e, e+1 mod n} has weight 1 or 2
according as letter e of the Fibonacci word A003849 is 0 or 1.
Unconditional Lean formalization (Opus A) of Codex's proof (research/A401899/codex/PROOF.md),
reviewed by Fav 5.2 (research/A401899/fav-5.2/REVIEW.md), along a Lean-friendly route:

* Definitions (`lap`, `a401899`): the Laplacian is built edge by edge as in the entry's programs;
  a(n) = Set.ncard of the real eigenvalues (the matrix is symmetric, so all eigenvalues are real).
* Transfer matrices, pointwise in μ, for cycles twisted by ω = ±1 (`tlap`): dim E_μ ≤ 2, and
  dim E_μ = 2 iff the transfer product equals ω·I (`finrank_ES_le`, `P_of_finrank`, `finrank_of_P`,
  with the explicit construction `exists_eigen`).
* Spectral theorem (Mathlib, `Matrix.IsHermitian`): dim E_μ = #{j : eig_j = μ} (`finrank_eig`).
* Codex §2's twisted Hermitian Laplacian (boundary factor i) is replaced by the real antiperiodic
  cycle of length 2q with word UU: its eigenvalues are exactly the roots of tr U, each double, so
  tr U has exactly q real roots.
* Codex §1 (`W_dec`: the first 4q letters are UUVV) and §3 (trace recursion, invariant J = μ²/4,
  no two zeros in a trace triple, the 2×2 `obstruction`); at μ = 0 the product is lower triangular.
* Counting: a(4q) = 4q − #{μ : dim E_μ = 2} = 4q − q = 3q (`oeis_A401899`).
-/
import Mathlib

open Matrix Finset Fin.NatCast

namespace A401899

/-! ## Twisted cycle Laplacians and transfer matrices -/

section Cycle
variable {n : ℕ} [NeZero n]

/-- Twist on the edge from n−1 to 0. -/
def cf (ω : ℝ) (e : Fin n) : ℝ := if e.val = n - 1 then ω else 1

/-- The Laplacian of the weighted n-cycle, with the edge (n−1, 0) twisted by ω (= ±1). -/
noncomputable def tlap (w : Fin n → ℝ) (ω : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ e : Fin n, w e • (single e e 1 + single (e + 1) (e + 1) 1 - cf ω e • single e (e + 1) 1 -
    cf ω e • single (e + 1) e 1)

theorem tlap_mulVec (hn : 3 ≤ n) (w : Fin n → ℝ) (ω : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (tlap w ω *ᵥ v) i = w i * (v i - cf ω i * v (i + 1)) +
      w (i - 1) * (v i - cf ω (i - 1) * v (i - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 : (1 : Fin (m + 3)) ≠ 0 := by rw [Ne, Fin.one_eq_zero_iff]; omega
  have hne : i ≠ i - 1 := fun h => h1 (by simpa using congrArg (fun x => i - x) h)
  have hne2 : i + 1 ≠ i := fun h => h1 (by simpa using congrArg (fun x => x - i) h)
  unfold tlap
  rw [sum_mulVec, Finset.sum_apply, Fintype.sum_eq_add i (i - 1) hne]
  · simp [smul_mulVec, add_mulVec, sub_mulVec, single_mulVec, Function.update_apply, hne2,
      hne2.symm, hne, hne.symm]
  · intro e ⟨he1, he2⟩
    have h3 : i ≠ e + 1 := fun h => he2 (by subst h; simp)
    simp [smul_mulVec, add_mulVec, sub_mulVec, single_mulVec, Function.update_apply,
      Ne.symm he1, h3]

theorem tlap_symm (w : Fin n → ℝ) (ω : ℝ) : (tlap w ω).IsHermitian := by
  unfold tlap IsHermitian
  rw [conjTranspose_sum]
  apply sum_congr rfl
  intro e _
  simp only [conjTranspose_smul, conjTranspose_add, conjTranspose_sub, conjTranspose_single,
    star_trivial]
  abel

/-- The extension of v to ℕ with u_{j+n} = ω·u_j. -/
def ext (ω : ℝ) (v : Fin n → ℝ) (j : ℕ) : ℝ := ω ^ (j / n) * v (j : Fin n)

theorem cast_add_n (j : ℕ) : ((j + n : ℕ) : Fin n) = (j : Fin n) := by
  apply Fin.ext; simp [Nat.add_mod_right]

theorem ext_add_n (ω : ℝ) (v : Fin n → ℝ) (j : ℕ) : ext ω v (j + n) = ω * ext ω v j := by
  unfold ext; rw [cast_add_n, Nat.add_div_right j (NeZero.pos n), pow_succ]; ring

theorem succ_div' (hn : 2 ≤ n) (j : ℕ) :
    (j + 1) / n = j / n + if j % n = n - 1 then 1 else 0 := by
  have hmod : (j + 1) % n = if j % n = n - 1 then 0 else j % n + 1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega)]
    have := Nat.mod_lt j (show 0 < n by omega)
    split_ifs with h
    · rw [h, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  split_ifs with h
  · rw [Nat.succ_div_of_dvd]
    rw [Nat.dvd_iff_mod_eq_zero, hmod, if_pos h]
  · rw [Nat.succ_div_of_not_dvd, add_zero]
    rw [Nat.dvd_iff_mod_eq_zero, hmod, if_neg h]
    omega

theorem ext_succ (hn : 2 ≤ n) (ω : ℝ) (v : Fin n → ℝ) (j : ℕ) :
    ω ^ (j / n) * (cf ω (j : Fin n) * v ((j : Fin n) + 1)) = ext ω v (j + 1) := by
  unfold ext cf
  rw [Fin.val_natCast, Nat.cast_succ, succ_div' hn]
  split_ifs <;> ring

theorem ext_pred (hn : 2 ≤ n) (ω : ℝ) (hω : ω * ω = 1) (v : Fin n → ℝ) (j : ℕ) :
    ω ^ ((j + 1) / n) * (cf ω (j : Fin n) * v (j : Fin n)) = ext ω v j := by
  unfold ext cf
  rw [Fin.val_natCast, succ_div' hn]
  split_ifs
  · rw [pow_succ]; linear_combination (ω ^ (j / n) * v (j : Fin n)) * hω
  · ring

/-- The eigenvalue equation along ℕ. -/
theorem hA (hn : 3 ≤ n) (w : Fin n → ℝ) (ω : ℝ) (hω : ω * ω = 1) (v : Fin n → ℝ) (j : ℕ) :
    ω ^ ((j + 1) / n) * (tlap w ω *ᵥ v) ((j + 1 : ℕ) : Fin n) =
      w ((j + 1 : ℕ) : Fin n) * (ext ω v (j + 1) - ext ω v (j + 1 + 1)) +
        w (j : Fin n) * (ext ω v (j + 1) - ext ω v j) := by
  rw [tlap_mulVec hn, show (((j + 1 : ℕ) : Fin n)) - 1 = (j : Fin n) by
      rw [Nat.cast_succ, add_sub_cancel_right],
    ← ext_succ (by omega) ω v (j + 1), ← ext_pred (by omega) ω hω v j]
  unfold ext
  ring

/-- The transfer matrix of one edge of weight x (row convention). -/
noncomputable def Mw (μ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - μ / x, -μ; 1 / x, 1]

/-- P k = M(w_1)·M(w_2)···M(w_k). -/
noncomputable def P (w : Fin n → ℝ) (μ : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((List.range k).map fun j => Mw μ (w ((j + 1 : ℕ) : Fin n))).prod

theorem P_zero (w : Fin n → ℝ) (μ : ℝ) : P w μ 0 = 1 := by simp [P]

theorem P_succ (w : Fin n → ℝ) (μ : ℝ) (k : ℕ) :
    P w μ (k + 1) = P w μ k * Mw μ (w ((k + 1 : ℕ) : Fin n)) := by
  simp [P, List.range_succ, List.prod_append]

theorem P_add_n (w : Fin n → ℝ) (μ : ℝ) (k : ℕ) : P w μ (n + k) = P w μ n * P w μ k := by
  induction k with
  | zero => rw [add_zero, P_zero, mul_one]
  | succ k ih =>
    rw [← add_assoc, P_succ, ih, P_succ, mul_assoc,
      show (n + k + 1 : ℕ) = (k + 1) + n by ring, cast_add_n]

/-- The state map v ↦ (v₁, w₀(v₁ − v₀)). -/
def Φ (w : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v 1, w 0 * (v 1 - v 0)]
  map_add' a b := by ext i; fin_cases i <;> simp; ring
  map_smul' c a := by ext i; fin_cases i <;> simp; ring

theorem vecMul_Mw (μ : ℝ) (s : Fin 2 → ℝ) (x : ℝ) :
    s ᵥ* Mw μ x = ![s 0 * (1 - μ / x) + s 1 * (1 / x), s 0 * (-μ) + s 1] := by
  ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two, Mw]

/-- The state (u_{j+1}, f_j) of a vector. -/
def st (w : Fin n → ℝ) (ω : ℝ) (v : Fin n → ℝ) (j : ℕ) : Fin 2 → ℝ :=
  ![ext ω v (j + 1), w (j : Fin n) * (ext ω v (j + 1) - ext ω v j)]

section Transfer
variable (hn : 3 ≤ n) (w : Fin n → ℝ) (hw : ∀ e, w e ≠ 0) (ω : ℝ) (hω : ω * ω = 1) (μ : ℝ)
include hn hw hω

theorem st_succ (v : Fin n → ℝ) (hv : tlap w ω *ᵥ v = μ • v) (j : ℕ) :
    st w ω v (j + 1) = st w ω v j ᵥ* Mw μ (w ((j + 1 : ℕ) : Fin n)) := by
  have hE : μ * ext ω v (j + 1) = w ((j + 1 : ℕ) : Fin n) * (ext ω v (j + 1) - ext ω v (j + 1 + 1)) +
      w (j : Fin n) * (ext ω v (j + 1) - ext ω v j) := by
    rw [← hA hn w ω hω v j, hv]
    unfold ext
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hw1 := hw ((j + 1 : ℕ) : Fin n)
  rw [vecMul_Mw]
  have h0 : st w ω v j 0 = ext ω v (j + 1) := rfl
  have h1 : st w ω v j 1 = w (j : Fin n) * (ext ω v (j + 1) - ext ω v j) := rfl
  rw [h0, h1]
  ext i; fin_cases i
  · show ext ω v (j + 1 + 1) = _
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    field_simp
    linear_combination hE
  · show w ((j + 1 : ℕ) : Fin n) * (ext ω v (j + 1 + 1) - ext ω v (j + 1)) = _
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.head_cons]
    linear_combination hE

theorem st_P (v : Fin n → ℝ) (hv : tlap w ω *ᵥ v = μ • v) (k : ℕ) :
    st w ω v k = st w ω v 0 ᵥ* P w μ k := by
  induction k with
  | zero => rw [P_zero, vecMul_one]
  | succ k ih => rw [st_succ hn w hw ω hω μ v hv, ih, P_succ, vecMul_vecMul]

theorem st_zero (v : Fin n → ℝ) : st w ω v 0 = Φ w v := by
  have h1 : 1 / n = 0 := Nat.div_eq_of_lt (by omega)
  unfold st Φ ext
  simp [h1]

theorem st_fix (v : Fin n → ℝ) (hv : tlap w ω *ᵥ v = μ • v) :
    Φ w v ᵥ* P w μ n = ω • Φ w v := by
  rw [← st_zero hn w hw ω hω, ← st_P hn w hw ω hω μ v hv]
  have e1 : ext ω v (n + 1) = ω * ext ω v 1 := by rw [show n + 1 = 1 + n by ring, ext_add_n]
  have e2 : ext ω v n = ω * ext ω v 0 := by have := ext_add_n ω v 0; rwa [zero_add] at this
  have e3 : w ((n : ℕ) : Fin n) = w ((0 : ℕ) : Fin n) := by
    have := cast_add_n (n := n) 0; rw [zero_add] at this; rw [this]
  unfold st
  rw [e1, e2, e3]
  ext i; fin_cases i <;> simp <;> ring

theorem Φ_inj (v : Fin n → ℝ) (hv : tlap w ω *ᵥ v = μ • v) (h0 : Φ w v = 0) : v = 0 := by
  have hst : ∀ k, st w ω v k = 0 := by
    intro k; rw [st_P hn w hw ω hω μ v hv, st_zero hn w hw ω hω, h0, zero_vecMul]
  funext i
  have h := congrFun (hst (i.val + n - 1)) 0
  unfold st ext at h
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h
  rw [show i.val + n - 1 + 1 = i.val + n by omega, Nat.add_div_right _ (NeZero.pos n),
    Nat.div_eq_of_lt i.isLt, cast_add_n, Fin.cast_val_eq_self, zero_add, pow_one] at h
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  simpa [hω0] using h

theorem exists_eigen (s : Fin 2 → ℝ) (hs : s ᵥ* P w μ n = ω • s) :
    ∃ v, tlap w ω *ᵥ v = μ • v ∧ Φ w v = s := by
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  obtain ⟨b, hb⟩ : ∃ b : ℕ → Fin 2 → ℝ, ∀ k, b k = s ᵥ* P w μ k := ⟨_, fun _ => rfl⟩
  have hb_succ : ∀ k, b (k + 1) = ![b k 0 * (1 - μ / w ((k + 1 : ℕ) : Fin n)) +
      b k 1 * (1 / w ((k + 1 : ℕ) : Fin n)), b k 0 * (-μ) + b k 1] := by
    intro k; rw [hb, hb, P_succ, ← vecMul_vecMul, vecMul_Mw]
  have hb_n : ∀ k, b (n + k) = ω • b k := by
    intro k; rw [hb, hb, P_add_n, ← vecMul_vecMul, hs, smul_vecMul]
  obtain ⟨A, hA0, hAs⟩ : ∃ A : ℕ → ℝ, A 0 = ω * b (n - 1) 0 ∧ ∀ k, A (k + 1) = b k 0 :=
    ⟨fun j => Nat.casesOn j (ω * b (n - 1) 0) (fun k => b k 0), rfl, fun _ => rfl⟩
  have hAn : A n = b (n - 1) 0 := by rw [← hAs]; congr 1; omega
  have hAper : ∀ j, A (j + n) = ω * A j := by
    intro j
    rcases j with _ | k
    · rw [zero_add, hA0, hAn, ← mul_assoc, hω, one_mul]
    · rw [show k + 1 + n = (k + n) + 1 by ring, hAs, hAs, add_comm k n, hb_n, Pi.smul_apply,
        smul_eq_mul]
  have hApow : ∀ r Q, A (r + n * Q) = ω ^ Q * A r := by
    intro r Q
    induction Q with
    | zero => simp
    | succ Q ih => rw [Nat.mul_succ, ← add_assoc, hAper, ih, pow_succ]; ring
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, ∀ i, v i = A i.val := ⟨_, fun _ => rfl⟩
  have hext : ∀ j, ext ω v j = A j := by
    intro j
    unfold ext
    rw [hv, Fin.val_natCast]
    conv_rhs => rw [← Nat.mod_add_div j n, hApow]
  have hw0 : ∀ k : ℕ, w (k : Fin n) ≠ 0 := fun k => hw _
  have hφ : ∀ k, b k 1 = w (k : Fin n) * (A (k + 1) - A k) := by
    intro k
    rcases k with _ | k
    · have h1 := hb_succ (n - 1)
      rw [show n - 1 + 1 = n by omega] at h1
      have h2 := hb_n 0
      rw [add_zero] at h2
      rw [h2] at h1
      have e0 := congrFun h1 0
      have e1 := congrFun h1 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at e0 e1
      have hwn : w ((n : ℕ) : Fin n) = w ((0 : ℕ) : Fin n) := by
        have := cast_add_n (n := n) 0; rw [zero_add] at this; rw [this]
      rw [hwn] at e0
      have hwz := hw0 0
      rw [hAs, hA0]
      simp only [Nat.cast_zero] at e0 hwz ⊢
      have e0w : ω * w 0 * b 0 0 = b (n - 1) 0 * (w 0 - μ) + b (n - 1) 1 := by
        calc ω * w 0 * b 0 0 = (ω * b 0 0) * w 0 := by ring
          _ = (b (n - 1) 0 * (1 - μ / w 0) + b (n - 1) 1 * (1 / w 0)) * w 0 := by rw [e0]
          _ = _ := by field_simp
      linear_combination ω * e1 - ω * e0w - (b 0 1 - w 0 * b 0 0) * hω
    · rw [hAs, hAs, hb_succ k]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have := hw0 (k + 1)
      field_simp
      ring
  have claim : ∀ j, w ((j + 1 : ℕ) : Fin n) * (A (j + 1) - A (j + 1 + 1)) +
      w (j : Fin n) * (A (j + 1) - A j) = μ * A (j + 1) := by
    intro j
    have e1 := hφ (j + 1)
    have e2 := hφ j
    have e3 := congrFun (hb_succ j) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at e3
    linear_combination e1 - e2 - e3 - μ * hAs j
  refine ⟨v, ?_, ?_⟩
  · funext i
    have hj := hA hn w ω hω v (i.val + n - 1)
    rw [hext, hext, hext, claim] at hj
    have hA1 : A (i.val + n - 1 + 1) =
        ω ^ ((i.val + n - 1 + 1) / n) * v ((i.val + n - 1 + 1 : ℕ) : Fin n) := (hext _).symm
    rw [hA1] at hj
    have hpow : ω ^ ((i.val + n - 1 + 1) / n) ≠ 0 := pow_ne_zero _ hω0
    have hcast : ((i.val + n - 1 + 1 : ℕ) : Fin n) = i := by
      rw [show i.val + n - 1 + 1 = i.val + n by omega, cast_add_n, Fin.cast_val_eq_self]
    rw [hcast] at hj
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_left_cancel₀ hpow (by rw [hj]; ring)
  · have h1 : ((1 : Fin n)).val = 1 := by
      have := Fin.val_natCast 1 n; rw [Nat.cast_one] at this; rw [this, Nat.mod_eq_of_lt (by omega)]
    have h0 : ((0 : Fin n)).val = 0 := by
      have := Fin.val_natCast 0 n; rw [Nat.cast_zero] at this; rw [this, Nat.zero_mod]
    have hv1 : v 1 = A 1 := by rw [hv, h1]
    have hv0 : v 0 = A 0 := by rw [hv, h0]
    have hφ0 := hφ 0
    simp only [Nat.cast_zero, zero_add] at hφ0
    have hb0 : b 0 = s := by rw [hb, P_zero, vecMul_one]
    ext i; fin_cases i
    · show v 1 = s 0
      rw [hv1, hAs, hb0]
    · show w 0 * (v 1 - v 0) = s 1
      rw [hv1, hv0, ← hφ0, hb0]

end Transfer

/-! ### Dimensions of eigenspaces -/

/-- The eigenspace of `tlap w ω` at μ. -/
noncomputable abbrev ES (w : Fin n → ℝ) (ω μ : ℝ) : Submodule ℝ (Fin n → ℝ) :=
  Module.End.eigenspace (toLin' (tlap w ω)) μ

theorem mem_ES (w : Fin n → ℝ) (ω μ : ℝ) (v : Fin n → ℝ) :
    v ∈ ES w ω μ ↔ tlap w ω *ᵥ v = μ • v := by
  rw [Module.End.mem_eigenspace_iff, toLin'_apply]

section Dim
variable (hn : 3 ≤ n) (w : Fin n → ℝ) (hw : ∀ e, w e ≠ 0) (ω : ℝ) (hω : ω * ω = 1) (μ : ℝ)
include hn hw hω

theorem inj_ES : Function.Injective ((Φ w).comp (ES w ω μ).subtype) := by
  intro x y hxy
  have hx := (mem_ES w ω μ x.1).mp x.2
  have hy := (mem_ES w ω μ y.1).mp y.2
  apply Subtype.ext
  have hd : tlap w ω *ᵥ (x.1 - y.1) = μ • (x.1 - y.1) := by rw [mulVec_sub, hx, hy, smul_sub]
  have h0 : Φ w (x.1 - y.1) = 0 := by
    rw [map_sub]; exact sub_eq_zero.mpr hxy
  exact sub_eq_zero.mp (Φ_inj hn w hw ω hω μ _ hd h0)

theorem finrank_ES_le : Module.finrank ℝ (ES w ω μ) ≤ 2 := by
  have := LinearMap.finrank_le_finrank_of_injective (inj_ES hn w hw ω hω μ)
  simpa using this

theorem P_of_finrank (h2 : Module.finrank ℝ (ES w ω μ) = 2) : P w μ n = ω • 1 := by
  have hsurj : Function.Surjective ((Φ w).comp (ES w ω μ).subtype) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using h2)).mp
      (inj_ES hn w hw ω hω μ)
  have hrow : ∀ s : Fin 2 → ℝ, s ᵥ* P w μ n = ω • s := by
    intro s
    obtain ⟨x, hx⟩ := hsurj s
    have := st_fix hn w hw ω hω μ x.1 ((mem_ES w ω μ x.1).mp x.2)
    simp only [LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply] at hx
    rwa [hx] at this
  ext i j
  have := congrFun (hrow (Pi.single i 1)) j
  have hl : (Pi.single i 1 ᵥ* P w μ n) j = P w μ n i j := by
    simp [vecMul, dotProduct, Pi.single_apply]
  rw [hl] at this
  rw [this, Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem finrank_of_P (hP : P w μ n = ω • 1) : 2 ≤ Module.finrank ℝ (ES w ω μ) := by
  have hsurj : Function.Surjective ((Φ w).comp (ES w ω μ).subtype) := by
    intro s
    obtain ⟨v, hv, hvs⟩ := exists_eigen hn w hw ω hω μ s (by rw [hP, vecMul_smul, vecMul_one])
    exact ⟨⟨v, (mem_ES w ω μ v).mpr hv⟩, hvs⟩
  have h := LinearMap.finrank_range_le ((Φ w).comp (ES w ω μ).subtype)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at h
  exact h

theorem state_of_eigen (v : Fin n → ℝ) (hv0 : v ≠ 0) (hv : tlap w ω *ᵥ v = μ • v) :
    ∃ s : Fin 2 → ℝ, s ≠ 0 ∧ s ᵥ* P w μ n = ω • s :=
  ⟨Φ w v, fun h => hv0 (Φ_inj hn w hw ω hω μ v hv h), st_fix hn w hw ω hω μ v hv⟩

end Dim

end Cycle

/-! ## The spectral theorem: dimension of eigenspaces -/

section Spectral
open Unitary
variable {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsHermitian)

theorem rank_sub_eig (μ : ℝ) :
    (A - μ • 1).rank = Fintype.card {i // hA.eigenvalues i ≠ μ} := by
  have e : A - μ • 1 = conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (diagonal (fun i => hA.eigenvalues i - μ)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [show (μ • 1 : Matrix (Fin m) (Fin m) ℝ) =
      conjStarAlgAut ℝ _ hA.eigenvectorUnitary (μ • 1) by rw [map_smul, map_one], ← map_sub]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [diagonal, h, Matrix.one_apply]
  rw [e, conjStarAlgAut_apply, ← coe_star]
  simp [-isUnit_iff_ne_zero, -coe_star, rank_diagonal, sub_ne_zero]

theorem finrank_eig (μ : ℝ) : Module.finrank ℝ (Module.End.eigenspace (toLin' A) μ) =
    Fintype.card {i // hA.eigenvalues i = μ} := by
  have e1 : Module.End.eigenspace (toLin' A) μ = LinearMap.ker (mulVecLin (A - μ • 1)) := by
    ext v
    rw [Module.End.mem_eigenspace_iff, toLin'_apply, LinearMap.mem_ker, mulVecLin_apply,
      sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  have e2 := LinearMap.finrank_range_add_finrank_ker (mulVecLin (A - μ • 1))
  have e3 : Module.finrank ℝ (LinearMap.range (mulVecLin (A - μ • 1))) = (A - μ • 1).rank := rfl
  have e4 := Fintype.card_subtype_compl (fun i => hA.eigenvalues i = μ)
  have e5 := Fintype.card_subtype_le (fun i => hA.eigenvalues i = μ)
  rw [e1]
  rw [e3, rank_sub_eig A hA μ, Module.finrank_fin_fun] at e2
  simp only [Fintype.card_fin] at e4 e5
  have e6 : Fintype.card {i // hA.eigenvalues i ≠ μ} = Fintype.card {x // ¬ hA.eigenvalues x = μ} :=
    rfl
  omega

theorem eigset_eq : {μ : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v} =
    Set.range hA.eigenvalues := by
  ext μ
  have key : (∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v) ↔
      0 < Module.finrank ℝ (Module.End.eigenspace (toLin' A) μ) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    constructor
    · rintro ⟨v, hv0, hv⟩
      exact ⟨⟨v, by rw [Module.End.mem_eigenspace_iff, toLin'_apply]; exact hv⟩,
        fun h => hv0 (congrArg Subtype.val h)⟩
    · rintro ⟨⟨v, hv⟩, hv0⟩
      rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hv
      exact ⟨v, fun h => hv0 (Subtype.ext h), hv⟩
  simp only [Set.mem_setOf_eq, Set.mem_range]
  rw [key, finrank_eig A hA μ, Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨i, hi⟩⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨⟨i, hi⟩⟩

end Spectral

end A401899


open Matrix Finset Fin.NatCast

namespace A401899

/-! ## 2×2 matrix algebra -/

theorem CH2 (A : Matrix (Fin 2) (Fin 2) ℝ) : A * A = A.trace • A - A.det • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring

theorem inv2 (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det = 1) : (A.trace • 1 - A) * A = 1 := by
  rw [sub_mul, smul_mul_assoc, one_mul, CH2, h, one_smul]; abel

theorem inv2' (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det = 1) : A * (A.trace • 1 - A) = 1 := by
  rw [mul_sub, mul_smul_comm, mul_one, CH2, h, one_smul]; abel

theorem polar (N X : Matrix (Fin 2) (Fin 2) ℝ) (h : N.trace = 0) :
    N * X + X * N = X.trace • N + (N * X).trace • 1 := by
  rw [trace_fin_two] at h
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two]
  all_goals first
    | linear_combination (-X 1 1) * h
    | linear_combination (X 0 1) * h
    | linear_combination (X 1 0) * h
    | linear_combination (-X 0 0) * h

/-- The Markov-type invariant of trace triples. -/
def J (x y z : ℝ) : ℝ := x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 4

/-- **Codex §3**: if U²V² = I with V = X⁻¹UX and tr U ≠ 0, then J(x, z, t) = 0 or x = z = 0. -/
theorem obstruction (X Z U V : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.det = 1) (hU : U.det = 1)
    (hV : V.det = 1) (hZ : U = Z * X) (hXV : X * V = U * X) (htV : V.trace = U.trace)
    (hQ : U * U * V * V = 1) (ht : U.trace ≠ 0) :
    J X.trace Z.trace U.trace = 0 ∨ (X.trace = 0 ∧ Z.trace = 0) := by
  obtain ⟨t, htdef⟩ : ∃ t, t = U.trace := ⟨_, rfl⟩
  rw [← htdef] at ht htV ⊢
  have hU2 : U * U = t • U - 1 := by rw [CH2, hU, one_smul, htdef]
  have hV2 : V * V = t • V - 1 := by rw [CH2, hV, one_smul, htV]
  have h1 : (t • U - 1) * (t • V - 1) = 1 := by rw [← hU2, ← hV2, ← mul_assoc]; exact hQ
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, mul_one, one_mul, mul_one] at h1
  have h2 : t • (t • (U * V) - U - V) = 0 := by linear_combination (norm := module) h1
  have hA : t • (U * V) = U + V := by
    rcases smul_eq_zero.mp h2 with h | h
    · exact absurd h ht
    · linear_combination (norm := module) h
  have hUi : (t • 1 - U) * U = 1 := by have := inv2 U hU; rwa [← htdef] at this
  have h3 : t • V = 1 + (t • 1 - U) * V := by
    have := congrArg (fun M => (t • 1 - U) * M) hA
    simp only [mul_smul_comm, ← mul_assoc, hUi, one_mul, mul_add] at this
    exact this
  have hUV : U * V = 1 := by
    have : U * V = t • V - (t • 1 - U) * V := by rw [sub_mul, smul_mul_assoc, one_mul]; abel
    rw [this, h3]; abel
  have hVi : V = t • 1 - U := by
    calc V = ((t • 1 - U) * U) * V := by rw [hUi, one_mul]
      _ = (t • 1 - U) * (U * V) := by rw [mul_assoc]
      _ = t • 1 - U := by rw [hUV, mul_one]
  have hsum : U * X + X * U = t • X := by
    have h := hXV
    rw [hVi, mul_sub, mul_smul_comm, mul_one] at h
    linear_combination (norm := module) -h
  have htrN : (U - (t / 2) • 1).trace = 0 := by
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, ← htdef]
    simp only [Nat.cast_ofNat, smul_eq_mul]; ring
  have hN : (U - (t / 2) • 1) * X + X * (U - (t / 2) • 1) = 0 := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    linear_combination (norm := module) hsum
  have hpol := polar (U - (t / 2) • 1) X htrN
  rw [hN] at hpol
  have hc : ((U - (t / 2) • 1) * X).trace = 0 := by
    have := congrArg Matrix.trace hpol
    rw [trace_zero, trace_add, trace_smul, trace_smul, htrN, trace_one, Fintype.card_fin] at this
    simp at this
    linarith
  rw [hc, zero_smul, add_zero] at hpol
  have hXi : X * (X.trace • 1 - X) = 1 := inv2' X hX
  have hZ' : Z = U * (X.trace • 1 - X) := by rw [hZ, mul_assoc, hXi, mul_one]
  by_cases hN0 : U - (t / 2) • 1 = 0
  · left
    have hUs : U = (t / 2) • 1 := sub_eq_zero.mp hN0
    have hdet : (t / 2) ^ 2 = 1 := by
      have := hU; rw [hUs, det_smul, det_one, Fintype.card_fin, mul_one] at this; exact this
    have ht2 : t ^ 2 = 4 := by linear_combination 4 * hdet
    have hz : Z.trace = t / 2 * X.trace := by
      rw [hZ', hUs, smul_mul_assoc, one_mul, trace_smul, trace_sub, trace_smul, trace_one,
        Fintype.card_fin]
      simp only [Nat.cast_ofNat, smul_eq_mul]; ring
    rw [hz]; unfold J
    linear_combination (1 - X.trace ^ 2 / 4) * ht2
  · right
    have hx : X.trace = 0 := by
      rcases smul_eq_zero.mp hpol.symm with h | h
      · exact h
      · exact absurd h hN0
    refine ⟨hx, ?_⟩
    have hUX : (U * X).trace = ((U - (t / 2) • 1) * X).trace + t / 2 * X.trace := by
      rw [sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul]; simp
    rw [hZ', hx, zero_smul, zero_sub, mul_neg, trace_neg, hUX, hc, hx]; simp

theorem tr_neg_two (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det = 1) (s : Fin 2 → ℝ) (hs0 : s ≠ 0)
    (hs : s ᵥ* A = -s) : A.trace = -2 := by
  have h1 : s ᵥ* (A * A) = s := by rw [← vecMul_vecMul, hs, neg_vecMul, hs, neg_neg]
  rw [CH2, hA, one_smul, vecMul_sub, vecMul_smul, vecMul_one, hs] at h1
  have h2 : (A.trace + 2) • s = 0 := by linear_combination (norm := module) -h1
  rcases smul_eq_zero.mp h2 with h | h
  · linarith
  · exact absurd h hs0

/-! ## The Fibonacci word A003849 -/

/-- The substitution 0 ↦ 01, 1 ↦ 0. -/
def sub (l : List ℕ) : List ℕ := l.flatMap fun a => if a = 0 then [0, 1] else [0]

/-- A003849: the infinite Fibonacci word, the fixed point of `sub` starting with 0. -/
def A003849 (i : ℕ) : ℕ := (sub^[i + 1] [0]).getD i 0

/-- W 1 = B, W 2 = A, W (j+1) = W j ++ W (j−1). -/
def W : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [0]
  | j + 3 => W (j + 2) ++ W (j + 1)

theorem sub_append (a b : List ℕ) : sub (a ++ b) = sub a ++ sub b := by
  simp [sub, List.flatMap_append]

theorem sub_W (j : ℕ) : sub (W (j + 1)) = W (j + 2) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      show sub (W (j + 2) ++ W (j + 1)) = W (j + 3) ++ W (j + 2)
      rw [sub_append, ih (j + 1) (by omega), ih j (by omega)]

theorem iter_W (m : ℕ) : sub^[m] [0] = W (m + 2) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, sub_W (m + 1)]

theorem len_W (j : ℕ) : (W j).length = Nat.fib j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | j + 3 =>
      show (W (j + 2) ++ W (j + 1)).length = _
      rw [List.length_append, ih (j + 2) (by omega), ih (j + 1) (by omega),
        show j + 3 = (j + 1) + 2 by ring, Nat.fib_add_two (n := j + 1), show j + 1 + 1 = j + 2 by ring]
      ring

theorem W_prefix_le (j m : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m) : W j <+: W m := by
  induction m, hjm using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m hm ih =>
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
    exact ih.trans (List.prefix_append (W (i + 2)) (W (i + 1)))

theorem prefix_getD {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

theorem fib_ge (i : ℕ) : i + 1 ≤ Nat.fib (i + 2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i + 1 + 2 = (i + 1) + 2 by ring, Nat.fib_add_two]
    have := Nat.fib_pos.mpr (show 0 < i + 1 by omega)
    rw [show i + 1 + 1 = i + 2 by ring]; omega

theorem A003849_eq (i m : ℕ) (hm : 2 ≤ m) (hi : i < Nat.fib m) : A003849 i = (W m).getD i 0 := by
  unfold A003849
  rw [iter_W]
  have hf : i < Nat.fib (i + 1 + 2) := by
    have := fib_ge (i + 1); omega
  rcases le_total m (i + 1 + 2) with h | h
  · rw [prefix_getD (W_prefix_le m _ hm h) (by rw [len_W]; exact hi)]
  · rw [prefix_getD (W_prefix_le _ m (by omega) h) (by rw [len_W]; exact hf)]

theorem letters (N m : ℕ) (hm : 2 ≤ m) (hN : N ≤ Nat.fib m) :
    (List.range N).map A003849 = (W m).take N := by
  apply List.ext_getElem
  · simp [len_W]; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    simp only [List.length_map, List.length_range] at h1
    rw [A003849_eq i m hm (by omega), List.getD_eq_getElem _ _ (by rw [len_W]; omega)]

/-! ## Words of transfer matrices -/

/-- Edge weight: 1 for letter 0 (A), 2 for letter 1 (B). -/
noncomputable def wt (a : ℕ) : ℝ := if a = 0 then 1 else 2

theorem wt_ne (a : ℕ) : wt a ≠ 0 := by unfold wt; split_ifs <;> norm_num

noncomputable def Mword (μ : ℝ) (l : List ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (l.map fun a => Mw μ (wt a)).prod

theorem Mword_append (μ : ℝ) (a b : List ℕ) : Mword μ (a ++ b) = Mword μ a * Mword μ b := by
  simp [Mword, List.prod_append]

theorem Mword_cons (μ : ℝ) (a : ℕ) (l : List ℕ) : Mword μ (a :: l) = Mw μ (wt a) * Mword μ l := by
  simp [Mword]

theorem det_Mw (μ x : ℝ) (hx : x ≠ 0) : (Mw μ x).det = 1 := by
  simp [Mw, det_fin_two]; field_simp; ring

theorem det_Mword (μ : ℝ) (l : List ℕ) : (Mword μ l).det = 1 := by
  induction l with
  | nil => simp [Mword]
  | cons a l ih => rw [Mword_cons, det_mul, det_Mw μ _ (wt_ne a), ih, one_mul]

theorem Mword_zero (l : List ℕ) : Mword 0 l = !![1, 0; (l.map fun a => 1 / wt a).sum, 1] := by
  induction l with
  | nil => simp [Mword, Matrix.one_fin_two]
  | cons a l ih =>
    rw [Mword_cons, ih]
    simp [Mw, Matrix.mul_fin_two]

/-- The transfer product of a weight function given by letters f(0), f(1), …. -/
theorem P_word (N : ℕ) [NeZero N] (f : ℕ → ℕ) (μ : ℝ) :
    P (fun e : Fin N => wt (f e.val)) μ N =
        Mword μ ((List.range (N - 1)).map fun j => f (j + 1)) * Mw μ (wt (f 0)) ∧
      Mword μ ((List.range N).map f) =
        Mw μ (wt (f 0)) * Mword μ ((List.range (N - 1)).map fun j => f (j + 1)) := by
  have hN := NeZero.pos N
  have hk : ∀ k, k ≤ N - 1 → P (fun e : Fin N => wt (f e.val)) μ k =
      Mword μ ((List.range k).map fun j => f (j + 1)) := by
    intro k hk
    induction k with
    | zero => simp [P_zero, Mword]
    | succ k ih =>
      rw [P_succ, ih (by omega), List.range_succ, List.map_append, Mword_append]
      simp only [List.map_cons, List.map_nil, Mword, List.prod_cons, List.prod_nil, mul_one]
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  constructor
  · obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hP := P_succ (fun e : Fin N => wt (f e.val)) μ (N - 1)
    rw [show N - 1 + 1 = N by omega] at hP
    rw [hP, hk (N - 1) le_rfl]
    congr 2
    rw [Fin.val_natCast, Nat.mod_self]
  · obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [hM, List.range_succ_eq_map, List.map_cons, Mword_cons, Nat.add_sub_cancel, List.map_map]
    rfl

/-! ## Traces of the Fibonacci words -/

section Traces
variable (μ : ℝ)

noncomputable def tW (j : ℕ) : ℝ := (Mword μ (W j)).trace

theorem Mword_W3 (j : ℕ) : Mword μ (W (j + 3)) = Mword μ (W (j + 2)) * Mword μ (W (j + 1)) := by
  show Mword μ (W (j + 2) ++ W (j + 1)) = _
  rw [Mword_append]

theorem tW_rec (j : ℕ) : tW μ (j + 4) = tW μ (j + 2) * tW μ (j + 3) - tW μ (j + 1) := by
  unfold tW
  have h4 : Mword μ (W (j + 4)) = Mword μ (W (j + 2)) * Mword μ (W (j + 1)) * Mword μ (W (j + 2)) := by
    rw [show j + 4 = (j + 1) + 3 by ring, Mword_W3, show j + 1 + 2 = j + 3 by ring, Mword_W3]
  rw [h4, Mword_W3, trace_mul_comm, ← mul_assoc, CH2, det_Mword, one_smul, sub_mul, one_mul,
    smul_mul_assoc, trace_sub, trace_smul, smul_eq_mul]

theorem tW_base : tW μ 1 = 2 - μ / 2 ∧ tW μ 2 = 2 - μ ∧ tW μ 3 = (2 - μ / 2) * (2 - μ) - 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [tW, W, Mword, wt, Mw, trace_fin_two]; ring
  · simp [tW, W, Mword, wt, Mw, trace_fin_two]; ring
  · rw [tW, show (3 : ℕ) = 0 + 3 by rfl, Mword_W3]
    simp [W, Mword, wt, Mw, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem J_inv (j : ℕ) : J (tW μ (j + 1)) (tW μ (j + 2)) (tW μ (j + 3)) = μ ^ 2 / 4 := by
  induction j with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := tW_base μ
    simp only [zero_add]; rw [h1, h2, h3]; unfold J; ring
  | succ j ih =>
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring,
      show j + 1 + 3 = j + 4 by ring, tW_rec]
    unfold J at ih ⊢
    linear_combination ih

/-- No consecutive trace triple contains two zeros. -/
def TZ (x y z : ℝ) : Prop := (x = 0 ∧ y = 0) ∨ (x = 0 ∧ z = 0) ∨ (y = 0 ∧ z = 0)

theorem no_TZ (j : ℕ) : ¬ TZ (tW μ (j + 1)) (tW μ (j + 2)) (tW μ (j + 3)) := by
  induction j with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := tW_base μ
    simp only [zero_add]; rw [h1, h2, h3]
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · linarith
    · rw [ha, zero_mul] at hb; norm_num at hb
    · rw [ha, mul_zero] at hb; norm_num at hb
  | succ j ih =>
    intro h
    apply ih
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring,
      show j + 1 + 3 = j + 4 by ring, tW_rec] at h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
    · rw [ha, zero_mul, zero_sub, neg_eq_zero] at hb; exact Or.inl ⟨hb, ha⟩
    · rw [ha, mul_zero, zero_sub, neg_eq_zero] at hb; exact Or.inr (Or.inl ⟨hb, ha⟩)

end Traces

/-! ## The quarter decomposition (Codex §1) and the two key equivalences -/

theorem tr_cyc (X Y : Matrix (Fin 2) (Fin 2) ℝ) : (Y * X * X).trace = (X * Y * X).trace := by
  rw [trace_mul_comm, ← mul_assoc]

section Quarter
variable (r : ℕ)

theorem U_eq (μ : ℝ) : Mword μ (W (r + 4)) =
    Mword μ (W (r + 2)) * Mword μ (W (r + 1)) * Mword μ (W (r + 2)) := by
  have e : W (r + 4) = W (r + 2) ++ W (r + 1) ++ W (r + 2) := rfl
  rw [e, Mword_append, Mword_append]

/-- V = Y X X with X = W(r+2), Y = W(r+1). -/
def Vw : List ℕ := W (r + 1) ++ W (r + 2) ++ W (r + 2)

theorem W_dec : W (r + 7) = W (r + 4) ++ W (r + 4) ++ Vw r ++ Vw r ++ W (r + 1) := by
  have e7 : W (r + 7) = W (r + 6) ++ W (r + 5) := rfl
  have e6 : W (r + 6) = W (r + 5) ++ W (r + 4) := rfl
  have e5 : W (r + 5) = W (r + 4) ++ W (r + 3) := rfl
  have e4 : W (r + 4) = W (r + 3) ++ W (r + 2) := rfl
  have e3 : W (r + 3) = W (r + 2) ++ W (r + 1) := rfl
  rw [e7, e6, e5, e4, e3, Vw]
  simp only [List.append_assoc]

theorem len_q : (W (r + 4) ++ W (r + 4) ++ Vw r ++ Vw r).length = 4 * Nat.fib (r + 4) := by
  simp only [List.length_append, Vw, len_W]
  have a4 : Nat.fib (r + 4) = Nat.fib (r + 2) + Nat.fib (r + 3) := Nat.fib_add_two
  have a3 : Nat.fib (r + 3) = Nat.fib (r + 1) + Nat.fib (r + 2) := Nat.fib_add_two
  omega

theorem letters_main :
    (List.range (4 * Nat.fib (r + 4))).map A003849 = W (r + 4) ++ W (r + 4) ++ Vw r ++ Vw r := by
  rw [letters _ (r + 7) (by omega) (by rw [← len_W (r + 7), W_dec, List.length_append, len_q]; omega),
    W_dec, List.take_left' (len_q r)]

theorem letters_anti :
    (List.range (2 * Nat.fib (r + 4))).map (fun t => A003849 (t % Nat.fib (r + 4))) =
      W (r + 4) ++ W (r + 4) := by
  have hq := Nat.fib_pos.mpr (show 0 < r + 4 by omega)
  apply List.ext_getElem
  · simp [len_W]; ring
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hi : i < Nat.fib (r + 4)
    · rw [List.getElem_append_left (by rw [len_W]; exact hi), Nat.mod_eq_of_lt hi,
        A003849_eq i (r + 4) (by omega) hi, List.getD_eq_getElem _ _ (by rw [len_W]; exact hi)]
    · rw [List.getElem_append_right (by rw [len_W]; omega)]
      have hm : i % Nat.fib (r + 4) = i - Nat.fib (r + 4) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [len_W]
      rw [hm, A003849_eq _ (r + 4) (by omega) (by omega),
        List.getD_eq_getElem _ _ (by rw [len_W]; omega)]

theorem Q_eq (μ : ℝ) : Mword μ (W (r + 4) ++ W (r + 4) ++ Vw r ++ Vw r) =
    Mword μ (W (r + 4)) * Mword μ (W (r + 4)) * Mword μ (Vw r) * Mword μ (Vw r) := by
  simp only [Mword_append]

theorem t_zero_Q (μ : ℝ) (ht : tW μ (r + 4) = 0) :
    Mword μ (W (r + 4) ++ W (r + 4) ++ Vw r ++ Vw r) = 1 := by
  have hU2 := CH2 (Mword μ (W (r + 4)))
  rw [det_Mword, one_smul, show (Mword μ (W (r + 4))).trace = tW μ (r + 4) from rfl, ht, zero_smul,
    zero_sub] at hU2
  have htV : (Mword μ (Vw r)).trace = tW μ (r + 4) := by
    unfold tW Vw
    rw [Mword_append, Mword_append, U_eq, tr_cyc]
  have hV2 := CH2 (Mword μ (Vw r))
  rw [det_Mword, one_smul, htV, ht, zero_smul, zero_sub] at hV2
  rw [Q_eq, hU2, mul_assoc, hV2]; simp

theorem Q_t_zero (μ : ℝ) (hμ : μ ≠ 0) (hQ : Mword μ (W (r + 4) ++ W (r + 4) ++ Vw r ++ Vw r) = 1) :
    tW μ (r + 4) = 0 := by
  by_contra ht
  set X := Mword μ (W (r + 2))
  set Y := Mword μ (W (r + 1))
  have hZ : Mword μ (W (r + 3)) = X * Y := by rw [show r + 3 = r + 0 + 3 by ring, Mword_W3]
  have hU : Mword μ (W (r + 4)) = Mword μ (W (r + 3)) * X := by
    rw [show r + 4 = (r + 1) + 3 by ring, Mword_W3]
  have hV : Mword μ (Vw r) = Y * X * X := by unfold Vw; rw [Mword_append, Mword_append]
  have hob := obstruction X (Mword μ (W (r + 3))) (Mword μ (W (r + 4))) (Mword μ (Vw r))
    (det_Mword _ _) (det_Mword _ _) (det_Mword _ _) hU
    (by rw [hV, hU, hZ]; simp only [mul_assoc])
    (by rw [hV, hU, hZ, tr_cyc])
    (by rw [Q_eq] at hQ; exact hQ) ht
  have hJ := J_inv μ (r + 1)
  have hT := no_TZ μ (r + 1)
  rw [show r + 1 + 1 = r + 2 by ring, show r + 1 + 2 = r + 3 by ring,
    show r + 1 + 3 = r + 4 by ring] at hJ hT
  rcases hob with h | h
  · have : μ ^ 2 / 4 = 0 := by rw [← hJ]; exact h
    have : μ = 0 := by nlinarith [sq_nonneg μ]
    exact hμ this
  · exact hT (Or.inl h)

theorem Q_zero_ne : Mword 0 (W (r + 4) ++ W (r + 4) ++ Vw r ++ Vw r) ≠ 1 := by
  intro h
  rw [Mword_zero] at h
  have h10 := congrFun (congrFun h 1) 0
  simp at h10
  have hpos : 0 < ((W (r + 4) ++ W (r + 4) ++ Vw r ++ Vw r).map fun a => 1 / wt a).sum := by
    apply List.sum_pos
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      unfold wt; split_ifs <;> norm_num
    · simp only [ne_eq, List.map_eq_nil_iff]
      intro he
      have hl := congrArg List.length he
      rw [len_q] at hl
      have hf := Nat.fib_pos.mpr (show 0 < r + 4 by omega)
      simp only [List.length_nil] at hl; omega
  simp only [List.map_append, List.sum_append, one_div] at hpos
  linarith

end Quarter

end A401899

open Matrix Finset Fin.NatCast

namespace A401899

/-! ## The definition of A401899 (as in the entry) -/

/-- The Laplacian of the weighted n-cycle: edge {e, e+1 mod n} has weight 1 or 2 according as
letter e of the Fibonacci word A003849 is 0 or 1; built edge by edge as in the entry's programs. -/
noncomputable def lap (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ e : Fin n, wt (A003849 e.val) • (single e e 1 + single (finRotate n e) (finRotate n e) 1 -
    single e (finRotate n e) 1 - single (finRotate n e) e 1)

/-- A401899(n): the number of distinct eigenvalues of `lap n`. -/
noncomputable def a401899 (n : ℕ) : ℕ :=
  Set.ncard {μ : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ lap n *ᵥ v = μ • v}

theorem lap_eq (n : ℕ) [NeZero n] : lap n = tlap (fun e : Fin n => wt (A003849 e.val)) 1 := by
  unfold lap tlap cf
  apply sum_congr rfl
  intro e _
  simp only [finRotate_apply, ite_self, one_smul]

theorem count_aux (S : Finset ℝ) (c : ℝ → ℕ) (N : ℕ) (hsum : ∑ μ ∈ S, c μ = N)
    (h12 : ∀ μ ∈ S, c μ = 1 ∨ c μ = 2) :
    S.card + (S.filter fun μ => c μ = 2).card = N := by
  rw [← hsum, ← Finset.sum_filter_add_sum_filter_not S (fun μ => c μ = 2)]
  have e1 : ∑ μ ∈ S.filter (fun μ => c μ = 2), c μ = 2 * (S.filter fun μ => c μ = 2).card := by
    rw [sum_congr rfl (fun μ hμ => (mem_filter.mp hμ).2), sum_const, smul_eq_mul, mul_comm]
  have e2 : ∀ μ ∈ S.filter (fun μ => ¬ c μ = 2), c μ = 1 := by
    intro μ hμ
    have := mem_filter.mp hμ
    rcases h12 μ this.1 with h | h
    · exact h
    · exact absurd h this.2
  have e2' : ∑ μ ∈ S.filter (fun μ => ¬ c μ = 2), c μ = (S.filter fun μ => ¬ c μ = 2).card := by
    rw [sum_congr rfl e2, sum_const, smul_eq_mul, mul_one]
  have e3 := Finset.card_filter_add_card_filter_not (s := S) (fun μ => c μ = 2)
  omega

theorem det_P {n : ℕ} [NeZero n] (w : Fin n → ℝ) (hw : ∀ e, w e ≠ 0) (μ : ℝ) (k : ℕ) :
    (P w μ k).det = 1 := by
  induction k with
  | zero => rw [P_zero, det_one]
  | succ k ih => rw [P_succ, det_mul, ih, det_Mw μ _ (hw _), one_mul]

section Main
variable (r : ℕ)

theorem main_P [NeZero (4 * Nat.fib (r + 4))] (μ : ℝ) :
    P (fun e : Fin (4 * Nat.fib (r + 4)) => wt (A003849 e.val)) μ (4 * Nat.fib (r + 4)) = 1 ↔
      Mword μ (W (r + 4) ++ W (r + 4) ++ Vw r ++ Vw r) = 1 := by
  obtain ⟨h1, h2⟩ := P_word (4 * Nat.fib (r + 4)) A003849 μ
  rw [letters_main] at h2
  rw [h1, h2, mul_eq_one_comm]

theorem anti_P [NeZero (2 * Nat.fib (r + 4))] (μ : ℝ) :
    ∃ R M0 : Matrix (Fin 2) (Fin 2) ℝ,
      P (fun e : Fin (2 * Nat.fib (r + 4)) => wt (A003849 (e.val % Nat.fib (r + 4)))) μ
        (2 * Nat.fib (r + 4)) = R * M0 ∧
      Mword μ (W (r + 4)) * Mword μ (W (r + 4)) = M0 * R := by
  obtain ⟨h1, h2⟩ := P_word (2 * Nat.fib (r + 4)) (fun t => A003849 (t % Nat.fib (r + 4))) μ
  rw [letters_anti, Mword_append] at h2
  exact ⟨_, _, h1, h2⟩

theorem main_two (hq : 3 ≤ Nat.fib (r + 4)) [NeZero (4 * Nat.fib (r + 4))] (μ : ℝ) :
    Module.finrank ℝ (ES (fun e : Fin (4 * Nat.fib (r + 4)) => wt (A003849 e.val)) 1 μ) = 2 ↔
      tW μ (r + 4) = 0 := by
  have hn : 3 ≤ 4 * Nat.fib (r + 4) := by omega
  have hw : ∀ e : Fin (4 * Nat.fib (r + 4)), wt (A003849 e.val) ≠ 0 := fun e => wt_ne _
  have hω : (1 : ℝ) * 1 = 1 := by norm_num
  constructor
  · intro h2
    have hP := P_of_finrank hn _ hw 1 hω μ h2
    rw [one_smul] at hP
    have hQ := (main_P r μ).mp hP
    by_cases hμ : μ = 0
    · subst hμ; exact absurd hQ (Q_zero_ne r)
    · exact Q_t_zero r μ hμ hQ
  · intro ht
    have hP := (main_P r μ).mpr (t_zero_Q r μ ht)
    have h1 := finrank_of_P hn _ hw 1 hω μ (by rw [hP, one_smul])
    have h2 := finrank_ES_le hn _ hw 1 hω μ
    omega

theorem anti_iff (hq : 3 ≤ Nat.fib (r + 4)) [NeZero (2 * Nat.fib (r + 4))] (μ : ℝ) :
    (0 < Module.finrank ℝ
        (ES (fun e : Fin (2 * Nat.fib (r + 4)) => wt (A003849 (e.val % Nat.fib (r + 4)))) (-1) μ) ↔
      tW μ (r + 4) = 0) ∧
    (tW μ (r + 4) = 0 → Module.finrank ℝ
        (ES (fun e : Fin (2 * Nat.fib (r + 4)) => wt (A003849 (e.val % Nat.fib (r + 4)))) (-1) μ) = 2) := by
  have hn : 3 ≤ 2 * Nat.fib (r + 4) := by omega
  have hw : ∀ e : Fin (2 * Nat.fib (r + 4)), wt (A003849 (e.val % Nat.fib (r + 4))) ≠ 0 :=
    fun e => wt_ne _
  have hω : (-1 : ℝ) * (-1) = 1 := by norm_num
  obtain ⟨R, M0, hP, hUU⟩ := anti_P r μ
  have hdetU := det_Mword μ (W (r + 4))
  have hU2 := CH2 (Mword μ (W (r + 4)))
  rw [hdetU, one_smul, show (Mword μ (W (r + 4))).trace = tW μ (r + 4) from rfl] at hU2
  have two : tW μ (r + 4) = 0 → Module.finrank ℝ
      (ES (fun e : Fin (2 * Nat.fib (r + 4)) => wt (A003849 (e.val % Nat.fib (r + 4)))) (-1) μ) = 2 := by
    intro ht
    rw [ht, zero_smul, zero_sub] at hU2
    have hM : M0 * -R = 1 := by rw [mul_neg, ← hUU, hU2, neg_neg]
    have hM' : -R * M0 = 1 := mul_eq_one_comm.mp hM
    have hPm : P (fun e : Fin (2 * Nat.fib (r + 4)) => wt (A003849 (e.val % Nat.fib (r + 4)))) μ
        (2 * Nat.fib (r + 4)) = (-1 : ℝ) • 1 := by
      rw [hP, neg_one_smul, ← hM', neg_mul, neg_neg]
    have h1 := finrank_of_P hn _ hw (-1) hω μ hPm
    have h2 := finrank_ES_le hn _ hw (-1) hω μ
    omega
  refine ⟨⟨fun hpos => ?_, fun ht => by rw [two ht]; norm_num⟩, two⟩
  obtain ⟨⟨v, hv⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hv' := (mem_ES _ _ _ v).mp hv
  obtain ⟨s, hs0, hs⟩ := state_of_eigen hn _ hw (-1) hω μ v (fun h => hv0 (Subtype.ext h)) hv'
  rw [neg_one_smul] at hs
  have hdetP := det_P _ hw μ (2 * Nat.fib (r + 4))
  have htr := tr_neg_two _ hdetP s hs0 hs
  rw [hP, trace_mul_comm, ← hUU, hU2, trace_sub, trace_smul, trace_one, Fintype.card_fin,
    smul_eq_mul] at htr
  change tW μ (r + 4) * tW μ (r + 4) - _ = -2 at htr
  have : tW μ (r + 4) * tW μ (r + 4) = 0 := by push_cast at htr; linarith
  exact mul_self_eq_zero.mp this

end Main

/-- **Foltz's conjecture in A401899**: a(4·F(k)) = 3·F(k) for k ≥ 4. -/
theorem oeis_A401899 (k : ℕ) (hk : 4 ≤ k) : a401899 (4 * Nat.fib k) = 3 * Nat.fib k := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 4 := ⟨k - 4, by omega⟩
  have hq3 : 3 ≤ Nat.fib (r + 4) := by
    have h := Nat.fib_mono (show 4 ≤ r + 4 by omega)
    have h4 : Nat.fib 4 = 3 := by decide
    omega
  haveI : NeZero (4 * Nat.fib (r + 4)) := ⟨by omega⟩
  haveI : NeZero (2 * Nat.fib (r + 4)) := ⟨by omega⟩
  have hM := tlap_symm (fun e : Fin (4 * Nat.fib (r + 4)) => wt (A003849 e.val)) 1
  have hA := tlap_symm
    (fun e : Fin (2 * Nat.fib (r + 4)) => wt (A003849 (e.val % Nat.fib (r + 4)))) (-1)
  have hset : a401899 (4 * Nat.fib (r + 4)) = (univ.image hM.eigenvalues).card := by
    unfold a401899
    rw [lap_eq, eigset_eq _ hM,
      show Set.range hM.eigenvalues = ↑(univ.image hM.eigenvalues) by simp, Set.ncard_coe_finset]
  rw [hset]
  -- the main cycle
  have memS : ∀ μ, μ ∈ univ.image hM.eigenvalues ↔
      0 < Module.finrank ℝ (ES (fun e : Fin (4 * Nat.fib (r + 4)) => wt (A003849 e.val)) 1 μ) := by
    intro μ
    rw [finrank_eig _ hM, Fintype.card_pos_iff, mem_image]
    constructor
    · rintro ⟨i, _, hi⟩; exact ⟨⟨i, hi⟩⟩
    · rintro ⟨⟨i, hi⟩⟩; exact ⟨i, mem_univ _, hi⟩
  have hsumM : ∑ μ ∈ univ.image hM.eigenvalues,
      Module.finrank ℝ (ES (fun e : Fin (4 * Nat.fib (r + 4)) => wt (A003849 e.val)) 1 μ) =
        4 * Nat.fib (r + 4) := by
    have := Finset.card_eq_sum_card_image hM.eigenvalues univ
    rw [card_univ, Fintype.card_fin] at this
    refine Eq.trans ?_ this.symm
    apply sum_congr rfl
    intro μ _
    rw [finrank_eig _ hM, Fintype.card_subtype]
  have hn4 : 3 ≤ 4 * Nat.fib (r + 4) := by omega
  have hc := count_aux _ _ _ hsumM (fun μ hμ => by
    have h1 := (memS μ).mp hμ
    have h2 := finrank_ES_le hn4 (fun e : Fin (4 * Nat.fib (r + 4)) => wt (A003849 e.val))
      (fun e => wt_ne _) 1 (by norm_num) μ
    omega)
  -- the antiperiodic cycle
  have memS' : ∀ μ, μ ∈ univ.image hA.eigenvalues ↔ tW μ (r + 4) = 0 := by
    intro μ
    rw [← (anti_iff r hq3 μ).1, finrank_eig _ hA, Fintype.card_pos_iff, mem_image]
    constructor
    · rintro ⟨i, _, hi⟩; exact ⟨⟨i, hi⟩⟩
    · rintro ⟨⟨i, hi⟩⟩; exact ⟨i, mem_univ _, hi⟩
  have hS2 : ((univ.image hM.eigenvalues).filter fun μ => Module.finrank ℝ
      (ES (fun e : Fin (4 * Nat.fib (r + 4)) => wt (A003849 e.val)) 1 μ) = 2) =
        univ.image hA.eigenvalues := by
    ext μ
    rw [mem_filter, memS', memS, main_two r hq3 μ]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [(main_two r hq3 μ).mpr h]; norm_num, h⟩
  have hsumA := Finset.card_eq_sum_card_image hA.eigenvalues univ
  rw [card_univ, Fintype.card_fin] at hsumA
  have hcardA : (univ.image hA.eigenvalues).card = Nat.fib (r + 4) := by
    have : ∑ μ ∈ univ.image hA.eigenvalues, (univ.filter fun x => hA.eigenvalues x = μ).card =
        ∑ μ ∈ univ.image hA.eigenvalues, 2 := by
      apply sum_congr rfl
      intro μ hμ
      rw [← Fintype.card_subtype, ← finrank_eig _ hA]
      exact (anti_iff r hq3 μ).2 ((memS' μ).mp hμ)
    rw [this, sum_const, smul_eq_mul] at hsumA
    omega
  rw [hS2, hcardA] at hc
  omega

end A401899


#print axioms A401899.oeis_A401899
