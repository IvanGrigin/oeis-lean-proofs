/-
OEIS A401673, Theorems 1 and 2 of research/A401673/opus-a/PROOF.md:
  `T_top    : T n (n ^ 2) = 1`                         (every n);
  `T_second : 1 ≤ n → T n (n ^ 2 - 1) = n ^ 2 * (n + 1)`.

Model. The board is `Cell n = Fin (2n) × Fin (2n)`. A tiling by dominoes (cells sharing a side)
and diagonal domicules (cells sharing only a corner) is encoded by the permutation σ of the cells
that exchanges the two cells of every piece: σ is an involution and every c is adjacent to σ c
(`IsTiling`). This is the standard bijection between partitions into pairs and fixed-point-free
involutions (σ c ≠ c holds automatically, a cell is not adjacent to itself); the bijection itself
is not formalized. A tiling has exactly 2k diagonal domicules iff exactly 4k cells c satisfy
`Diag c (σ c)`; `T n k` counts such σ. This matches the definition of A401673 under that encoding.
-/
import Mathlib

open Classical Finset

namespace A401673


abbrev Cell (n : ℕ) := Fin (2 * n) × Fin (2 * n)

/-- The cells share only a corner. -/
def Diag {n : ℕ} (c d : Cell n) : Prop :=
  (c.1.val + 1 = d.1.val ∨ d.1.val + 1 = c.1.val) ∧ (c.2.val + 1 = d.2.val ∨ d.2.val + 1 = c.2.val)

/-- The cells share a side. -/
def Side {n : ℕ} (c d : Cell n) : Prop :=
  (c.1 = d.1 ∧ (c.2.val + 1 = d.2.val ∨ d.2.val + 1 = c.2.val)) ∨
  (c.2 = d.2 ∧ (c.1.val + 1 = d.1.val ∨ d.1.val + 1 = c.1.val))

/-- σ exchanges the two cells of each piece of a tiling by dominoes and diagonal domicules. -/
def IsTiling {n : ℕ} (σ : Equiv.Perm (Cell n)) : Prop :=
  ∀ c, σ (σ c) = c ∧ (Side c (σ c) ∨ Diag c (σ c))

/-- T(n,k): tilings of the 2n × 2n board with exactly 2k diagonal domicules (4k cells). -/
noncomputable def T (n k : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Cell n) //
    IsTiling σ ∧ (univ.filter (fun c => Diag c (σ c))).card = 2 * (2 * k)}

/-! ### The tiling by crossing diagonals in every 2 × 2 block -/

def flip {n : ℕ} (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩

theorem flip_val {n : ℕ} (i : Fin (2 * n)) :
    (flip i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := rfl

theorem flip_flip {n : ℕ} (i : Fin (2 * n)) : flip (flip i) = i := by
  apply Fin.ext
  rw [flip_val, flip_val]
  split_ifs <;> omega

def s0fun {n : ℕ} (c : Cell n) : Cell n := (flip c.1, flip c.2)

theorem s0fun_inv {n : ℕ} : Function.Involutive (s0fun (n := n)) := by
  intro c; simp [s0fun, flip_flip]

def σ0 {n : ℕ} : Equiv.Perm (Cell n) := Function.Involutive.toPerm s0fun s0fun_inv

theorem σ0_apply {n : ℕ} (c : Cell n) : σ0 c = (flip c.1, flip c.2) := rfl

theorem diag_σ0 {n : ℕ} (c : Cell n) : Diag c (σ0 c) := by
  unfold Diag
  rw [σ0_apply, flip_val, flip_val]
  constructor <;> split_ifs <;> omega

theorem cell_ext {n : ℕ} {c d : Cell n} (h1 : c.1.val = d.1.val) (h2 : c.2.val = d.2.val) : c = d :=
  Prod.ext (Fin.ext h1) (Fin.ext h2)

/-! ### Uniqueness -/

section Unique

variable {n : ℕ} (σ : Equiv.Perm (Cell n)) (hσ : ∀ c, σ (σ c) = c ∧ Diag c (σ c))
include hσ

/-- Inner measure: odd columns are handled right to left, even columns left to right. -/
def tj (c : Cell n) : ℕ := if c.2.val % 2 = 1 then 2 * n - c.2.val else c.2.val

theorem odd_rows (a : ℕ) : ∀ c : Cell n, c.1.val % 2 = 1 → 2 * n - c.1.val = a → σ c = σ0 c := by
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  suffices H : ∀ b, ∀ c : Cell n, c.1.val % 2 = 1 → 2 * n - c.1.val = a → tj c = b → σ c = σ0 c by
    intro c h1 h2; exact H _ c h1 h2 rfl
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ihb =>
  intro c hodd ha hb
  have hd := (hσ c).2
  have hc1 := c.1.isLt
  have hc2 := c.2.isLt
  have hd1 := (σ c).1.isLt
  have hd2 := (σ c).2.isLt
  unfold Diag at hd
  obtain ⟨hr, hcol⟩ := hd
  rcases hr with hr | hr
  · -- σ c lies in row i+1: impossible
    exfalso
    let f : Cell n := (⟨c.1.val + 2, by omega⟩, flip (σ c).2)
    have hf : σ f = σ0 f := iha (2 * n - (c.1.val + 2)) (by omega) f (by simp [f]; omega) rfl
    have hf2 : σ0 f = σ c := by
      rw [σ0_apply]
      apply cell_ext
      · simp only [f, flip_val]; split_ifs <;> omega
      · simp only [f, flip_flip]
    have := σ.injective (hf.trans (hf2))
    have := congrArg (fun x => x.1.val) this
    simp [f] at this
  · -- σ c lies in row i-1
    by_cases hfl : (σ c).2.val = (flip c.2).val
    · rw [σ0_apply]
      apply cell_ext
      · rw [flip_val]; split_ifs <;> omega
      · exact hfl
    · exfalso
      rw [flip_val] at hfl
      by_cases hpar : c.2.val % 2 = 1
      · -- odd column, σ c = (i-1, j+1)
        have hcol' : c.2.val + 1 = (σ c).2.val := by
          rw [if_neg (by omega)] at hfl; omega
        let f : Cell n := (c.1, ⟨c.2.val + 2, by omega⟩)
        have hf : σ f = σ0 f :=
          ihb (2 * n - (c.2.val + 2)) (by simp only [tj, if_pos hpar] at hb; omega) f hodd ha
            (by simp only [tj, f]; rw [if_pos (by omega)])
        have hf2 : σ0 f = σ c := by
          rw [σ0_apply]
          apply cell_ext
          · simp only [f, flip_val]; split_ifs <;> omega
          · simp only [f, flip_val]; split_ifs <;> omega
        have := σ.injective (hf.trans hf2)
        have := congrArg (fun x => x.2.val) this
        simp [f] at this
      · -- even column, σ c = (i-1, j-1)
        have hcol' : (σ c).2.val + 1 = c.2.val := by
          rw [if_pos (by omega)] at hfl; omega
        let f : Cell n := (c.1, ⟨c.2.val - 2, by omega⟩)
        have hf : σ f = σ0 f :=
          ihb (c.2.val - 2) (by simp only [tj, if_neg hpar] at hb; omega) f hodd ha
            (by simp only [tj, f]; rw [if_neg (by omega)])
        have hf2 : σ0 f = σ c := by
          rw [σ0_apply]
          apply cell_ext
          · simp only [f, flip_val]; split_ifs <;> omega
          · simp only [f, flip_val]; split_ifs <;> omega
        have := σ.injective (hf.trans hf2)
        have := congrArg (fun x => x.2.val) this
        simp [f] at this
        omega

theorem unique_all (c : Cell n) : σ c = σ0 c := by
  by_cases hodd : c.1.val % 2 = 1
  · exact odd_rows σ hσ _ c hodd rfl
  · have hd := (hσ c).2
    unfold Diag at hd
    have hodd' : (σ c).1.val % 2 = 1 := by omega
    have h1 : σ (σ c) = σ0 (σ c) := odd_rows σ hσ _ (σ c) hodd' rfl
    rw [(hσ c).1] at h1
    -- c = σ0 (σ c), so σ0 c = σ c
    have h2 : σ0 c = σ c := (congrArg σ0 h1).trans (s0fun_inv (σ c))
    exact h2.symm

end Unique

/-! ### T(n, n²) = 1 -/

theorem card_cells (n : ℕ) : (univ : Finset (Cell n)).card = 2 * (2 * n ^ 2) := by
  rw [card_univ, Fintype.card_prod, Fintype.card_fin]; ring

theorem T_top (n : ℕ) : T n (n ^ 2) = 1 := by
  unfold T
  rw [Fintype.card_eq_one_iff]
  have hall : ∀ σ : Equiv.Perm (Cell n),
      (univ.filter (fun c => Diag c (σ c))).card = 2 * (2 * n ^ 2) ↔ ∀ c, Diag c (σ c) := by
    intro σ
    rw [← card_cells n, Finset.card_filter_eq_iff]
    simp
  refine ⟨⟨σ0, ?_, ?_⟩, ?_⟩
  · intro c
    exact ⟨s0fun_inv c, Or.inr (diag_σ0 c)⟩
  · exact (hall σ0).2 diag_σ0
  · rintro ⟨σ, ht, hc⟩
    apply Subtype.ext
    apply Equiv.ext
    intro c
    exact unique_all σ (fun c => ⟨(ht c).1, (hall σ).1 hc c⟩) c


/-! ## Theorem 2: T(n, n² − 1) = n²(n+1)

Exactly 4 cells are not diagonally paired (two dominoes). Quadrant counting shows that the two
dominoes form the configuration of PROOF.md (both horizontal in one column block, or both vertical
in one row block), and a sweep shows that the rest of the tiling is then forced. -/

section Second

variable {n : ℕ}

theorem diag_symm {c d : Cell n} (h : Diag c d) : Diag d c := by
  unfold Diag at *; omega

theorem side_vals {c d : Cell n} (h : Side c d) :
    (c.1.val = d.1.val ∧ (c.2.val + 1 = d.2.val ∨ d.2.val + 1 = c.2.val)) ∨
    (c.2.val = d.2.val ∧ (c.1.val + 1 = d.1.val ∨ d.1.val + 1 = c.1.val)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congrArg Fin.val h1, h2⟩
  · exact Or.inr ⟨congrArg Fin.val h1, h2⟩

theorem nd_side {σ : Equiv.Perm (Cell n)} (hσ : IsTiling σ) {x : Cell n} (h : ¬ Diag x (σ x)) :
    Side x (σ x) := ((hσ x).2).resolve_right h

theorem nd_closed {σ : Equiv.Perm (Cell n)} (hσ : IsTiling σ) {x : Cell n} (h : ¬ Diag x (σ x)) :
    ¬ Diag (σ x) (σ (σ x)) := by
  rw [(hσ x).1]; exact fun h' => h (diag_symm h')

/-! ### Symmetries of the board -/

structure Sym (φ : Cell n → Cell n) : Prop where
  inv : Function.Involutive φ
  diag : ∀ c d, Diag (φ c) (φ d) ↔ Diag c d
  side : ∀ c d, Side (φ c) (φ d) ↔ Side c d

def cj (φ : Cell n → Cell n) (hφ : Function.Involutive φ) (σ : Equiv.Perm (Cell n)) :
    Equiv.Perm (Cell n) :=
  Function.Involutive.toPerm φ hφ * σ * Function.Involutive.toPerm φ hφ

theorem cj_apply (φ : Cell n → Cell n) (hφ : Function.Involutive φ) (σ : Equiv.Perm (Cell n))
    (x : Cell n) : cj φ hφ σ x = φ (σ (φ x)) := rfl

theorem cj_cj (φ : Cell n → Cell n) (hφ : Function.Involutive φ) (σ : Equiv.Perm (Cell n)) :
    cj φ hφ (cj φ hφ σ) = σ := by
  have hi : ∀ y, φ (φ y) = y := hφ
  apply Equiv.ext
  intro x
  show φ (φ (σ (φ (φ x)))) = σ x
  rw [hi, hi]

theorem cj_tiling {φ : Cell n → Cell n} (hS : Sym φ) {σ : Equiv.Perm (Cell n)} (hσ : IsTiling σ) :
    IsTiling (cj φ hS.inv σ) := by
  have hi : ∀ y, φ (φ y) = y := hS.inv
  intro x
  refine ⟨?_, ?_⟩
  · show φ (σ (φ (φ (σ (φ x))))) = x
    rw [hi (σ (φ x)), (hσ (φ x)).1, hi x]
  · have h := (hσ (φ x)).2
    rw [← hS.side (φ x) (σ (φ x)), ← hS.diag (φ x) (σ (φ x)), hi x] at h
    exact h

theorem cj_diag {φ : Cell n → Cell n} (hS : Sym φ) (σ : Equiv.Perm (Cell n)) (x : Cell n) :
    Diag x (cj φ hS.inv σ x) ↔ Diag (φ x) (σ (φ x)) := by
  have hi : ∀ y, φ (φ y) = y := hS.inv
  rw [cj_apply, ← hS.diag x, hi]

theorem cj_card_nd {φ : Cell n → Cell n} (hS : Sym φ) (σ : Equiv.Perm (Cell n)) :
    (univ.filter fun x => ¬ Diag x (cj φ hS.inv σ x)).card =
      (univ.filter fun x => ¬ Diag x (σ x)).card := by
  have hi : ∀ y, φ (φ y) = y := hS.inv
  apply Finset.card_nbij' φ φ
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_univ, true_and, mem_filter] at hx ⊢
    rwa [cj_diag hS] at hx
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_univ, true_and, mem_filter] at hx ⊢
    rw [cj_diag hS, hi]; exact hx
  · intro x _; exact hi x
  · intro x _; exact hi x

def phR (c : Cell n) : Cell n := (c.1, c.2.rev)
def phRot (c : Cell n) : Cell n := (c.1.rev, c.2.rev)
def phT (c : Cell n) : Cell n := (c.2, c.1)

theorem sym_phR : Sym (phR (n := n)) where
  inv := fun c => by simp [phR]
  diag := fun c d => by
    simp only [Diag, phR, Fin.val_rev]
    have := c.2.isLt; have := d.2.isLt
    constructor <;> intro h <;> omega
  side := fun c d => by
    simp only [Side, phR, Fin.ext_iff, Fin.val_rev]
    have := c.2.isLt; have := d.2.isLt
    constructor <;> intro h <;> omega

theorem sym_phRot : Sym (phRot (n := n)) where
  inv := fun c => by simp [phRot]
  diag := fun c d => by
    simp only [Diag, phRot, Fin.val_rev]
    have := c.1.isLt; have := d.1.isLt; have := c.2.isLt; have := d.2.isLt
    constructor <;> intro h <;> omega
  side := fun c d => by
    simp only [Side, phRot, Fin.ext_iff, Fin.val_rev]
    have := c.1.isLt; have := d.1.isLt; have := c.2.isLt; have := d.2.isLt
    constructor <;> intro h <;> omega

theorem sym_phT : Sym (phT (n := n)) where
  inv := fun c => by simp [phT]
  diag := fun c d => by
    simp only [Diag, phT]
    constructor <;> intro h <;> omega
  side := fun c d => by
    simp only [Side, phT, Fin.ext_iff]
    constructor <;> intro h <;> omega

/-! ### Necessity by quadrant counting -/

/-- If an even-even cell x is in a domino, some odd-odd cell strictly up-right of x is too. -/
theorem nec {σ : Equiv.Perm (Cell n)} (hσ : IsTiling σ) (x : Cell n) (hx1 : x.1.val % 2 = 0)
    (hx2 : x.2.val % 2 = 0) (hnd : ¬ Diag x (σ x)) :
    ∃ y : Cell n, ¬ Diag y (σ y) ∧ y.1.val % 2 = 1 ∧ y.2.val % 2 = 1 ∧
      x.1.val < y.1.val ∧ x.2.val < y.2.val := by
  by_contra hno
  push_neg at hno
  set A := univ.filter (fun y : Cell n => y.1.val % 2 = 1 ∧ y.2.val % 2 = 1 ∧
    x.1.val < y.1.val ∧ x.2.val < y.2.val) with hA
  set B := univ.filter (fun y : Cell n => y.1.val % 2 = 0 ∧ y.2.val % 2 = 0 ∧
    x.1.val ≤ y.1.val ∧ x.2.val ≤ y.2.val) with hB
  have hAB : A.card = B.card := by
    apply Finset.card_nbij'
      (fun y : Cell n => ((⟨y.1.val - 1, by have := y.1.isLt; omega⟩ : Fin (2 * n)),
        (⟨y.2.val - 1, by have := y.2.isLt; omega⟩ : Fin (2 * n))))
      (fun y : Cell n =>
        ((⟨if y.1.val + 1 < 2 * n then y.1.val + 1 else y.1.val,
            by have := y.1.isLt; split_ifs <;> omega⟩ : Fin (2 * n)),
         (⟨if y.2.val + 1 < 2 * n then y.2.val + 1 else y.2.val,
            by have := y.2.isLt; split_ifs <;> omega⟩ : Fin (2 * n))))
    · intro y hy
      simp only [hA, hB, Finset.coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hy ⊢
      omega
    · intro y hy
      simp only [hA, hB, Finset.coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hy ⊢
      have := y.1.isLt; have := y.2.isLt
      split_ifs <;> omega
    · intro y hy
      simp only [hA, Finset.coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hy
      apply cell_ext
      · dsimp only; split_ifs <;> omega
      · dsimp only; split_ifs <;> omega
    · intro y hy
      simp only [hB, Finset.coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hy
      have := y.1.isLt; have := y.2.isLt
      apply cell_ext
      · dsimp only; split_ifs <;> omega
      · dsimp only; split_ifs <;> omega
  have hxB : x ∈ B := by
    simp only [hB, mem_filter, mem_univ, true_and]; omega
  have hmap : ∀ y ∈ A, σ y ∈ B.erase x := by
    intro y hy
    simp only [hA, mem_filter, mem_univ, true_and] at hy
    have hd : Diag y (σ y) := by
      by_contra h
      have := hno y h hy.1 hy.2.1 hy.2.2.1
      omega
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · intro he
      apply hnd
      have h2 : σ x = y := by rw [← he, (hσ y).1]
      rw [h2]
      rw [he] at hd
      exact diag_symm hd
    · have hdv := hd
      unfold Diag at hdv
      simp only [hB, mem_filter, mem_univ, true_and]
      omega
  have hle := Finset.card_le_card_of_injOn σ hmap σ.injective.injOn
  rw [Finset.card_erase_of_mem hxB] at hle
  have : 0 < B.card := Finset.card_pos.mpr ⟨x, hxB⟩
  omega

theorem nec_rot {σ : Equiv.Perm (Cell n)} (hσ : IsTiling σ) (y : Cell n) (hy1 : y.1.val % 2 = 1)
    (hy2 : y.2.val % 2 = 1) (hnd : ¬ Diag y (σ y)) :
    ∃ x : Cell n, ¬ Diag x (σ x) ∧ x.1.val % 2 = 0 ∧ x.2.val % 2 = 0 ∧
      x.1.val < y.1.val ∧ x.2.val < y.2.val := by
  have hi : ∀ c : Cell n, phRot (phRot c) = c := sym_phRot.inv
  have ht := cj_tiling sym_phRot hσ
  have h1 := y.1.isLt; have h2 := y.2.isLt
  obtain ⟨z, hz, hz1, hz2, hz3, hz4⟩ := nec ht (phRot y)
    (by simp only [phRot, Fin.val_rev]; omega) (by simp only [phRot, Fin.val_rev]; omega)
    (by rw [cj_diag sym_phRot, hi]; exact hnd)
  rw [cj_diag sym_phRot] at hz
  have := z.1.isLt; have := z.2.isLt
  refine ⟨phRot z, hz, ?_, ?_, ?_, ?_⟩ <;>
    simp only [phRot, Fin.val_rev] at hz1 hz2 hz3 hz4 ⊢ <;> omega

/-! ### The black and the white dominoes -/

theorem black_struct {σ : Equiv.Perm (Cell n)} (hσ : IsTiling σ)
    (h4 : (univ.filter fun x => ¬ Diag x (σ x)).card = 4) :
    ∃ p s : Cell n, p.1.val % 2 = 0 ∧ p.2.val % 2 = 0 ∧ s.1.val % 2 = 1 ∧ s.2.val % 2 = 1 ∧
      p.1.val < s.1.val ∧ p.2.val < s.2.val ∧ ¬ Diag p (σ p) ∧ ¬ Diag s (σ s) ∧
      ∀ x : Cell n, x.1.val % 2 = x.2.val % 2 → ¬ Diag x (σ x) → x = p ∨ x = s := by
  set ND := univ.filter fun x : Cell n => ¬ Diag x (σ x) with hND
  set NB := ND.filter fun x : Cell n => x.1.val % 2 = x.2.val % 2 with hNB
  set NW := ND.filter fun x : Cell n => ¬ (x.1.val % 2 = x.2.val % 2) with hNW
  have hsum : NB.card + NW.card = 4 := by
    rw [hNB, hNW, Finset.card_filter_add_card_filter_not]; exact h4
  have heq : NB.card = NW.card := by
    apply Finset.card_nbij' σ σ
    · intro x hx
      simp only [hNB, hNW, hND, Finset.coe_filter, Set.mem_setOf_eq, mem_filter, mem_univ,
        true_and] at hx ⊢
      refine ⟨nd_closed hσ hx.1, ?_⟩
      have := side_vals (nd_side hσ hx.1); omega
    · intro x hx
      simp only [hNB, hNW, hND, Finset.coe_filter, Set.mem_setOf_eq, mem_filter, mem_univ,
        true_and] at hx ⊢
      refine ⟨nd_closed hσ hx.1, ?_⟩
      have := side_vals (nd_side hσ hx.1); omega
    · intro x _; exact (hσ x).1
    · intro x _; exact (hσ x).1
  have hNB2 : NB.card = 2 := by omega
  have hEE : ∃ p ∈ NB, p.1.val % 2 = 0 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < NB.card)
    by_cases h : x.1.val % 2 = 0
    · exact ⟨x, hx, h⟩
    · have hx' := hx
      simp only [hNB, hND, mem_filter, mem_univ, true_and] at hx'
      obtain ⟨y, hy, hy1, hy2, -, -⟩ := nec_rot hσ x (by omega) (by omega) hx'.1
      exact ⟨y, by simp only [hNB, hND, mem_filter, mem_univ, true_and]; exact ⟨hy, by omega⟩, hy1⟩
  obtain ⟨p, hp, hp1⟩ := hEE
  simp only [hNB, hND, mem_filter, mem_univ, true_and] at hp
  obtain ⟨s, hs, hs1, hs2, hs3, hs4⟩ := nec hσ p hp1 (by omega) hp.1
  have hsub : ({p, s} : Finset (Cell n)) ⊆ NB := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    simp only [hNB, hND, mem_filter, mem_univ, true_and]
    rcases hy with rfl | rfl
    · exact hp
    · exact ⟨hs, by omega⟩
  have hps : p ≠ s := by intro h; rw [h] at hp1; omega
  have hcard : ({p, s} : Finset (Cell n)).card = 2 := Finset.card_pair hps
  have hNBeq := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨p, s, hp1, by omega, hs1, hs2, hs3, hs4, hp.1, hs, ?_⟩
  intro x hx1 hx2
  have hx : x ∈ NB := by
    simp only [hNB, hND, mem_filter, mem_univ, true_and]; exact ⟨hx2, hx1⟩
  rw [← hNBeq] at hx
  simpa using hx

theorem white_struct {σ : Equiv.Perm (Cell n)} (hσ : IsTiling σ)
    (h4 : (univ.filter fun x => ¬ Diag x (σ x)).card = 4) :
    ∃ p s : Cell n, p.1.val % 2 = 0 ∧ p.2.val % 2 = 1 ∧ s.1.val % 2 = 1 ∧ s.2.val % 2 = 0 ∧
      p.1.val < s.1.val ∧ s.2.val < p.2.val ∧ ¬ Diag p (σ p) ∧ ¬ Diag s (σ s) ∧
      ∀ x : Cell n, x.1.val % 2 ≠ x.2.val % 2 → ¬ Diag x (σ x) → x = p ∨ x = s := by
  have hi : ∀ c : Cell n, phR (phR c) = c := sym_phR.inv
  obtain ⟨p, s, hp1, hp2, hs1, hs2, h1, h2, hpn, hsn, hall⟩ :=
    black_struct (cj_tiling sym_phR hσ) (by rw [cj_card_nd sym_phR]; exact h4)
  rw [cj_diag sym_phR] at hpn hsn
  have hb1 := p.2.isLt; have hb2 := s.2.isLt
  have hW : ∀ x : Cell n, x.1.val % 2 ≠ x.2.val % 2 → ¬ Diag x (σ x) → x = phR p ∨ x = phR s := by
    intro x hx1 hx2
    have hxl := x.2.isLt
    have := hall (phR x) (by simp only [phR, Fin.val_rev]; omega) (by rw [cj_diag sym_phR, hi]; exact hx2)
    rcases this with h | h
    · left; rw [← h, hi]
    · right; rw [← h, hi]
  refine ⟨phR p, phR s, ?_, ?_, ?_, ?_, ?_, ?_, hpn, hsn, hW⟩ <;>
    simp only [phR, Fin.val_rev] <;> omega

/-! ### The configuration of the two dominoes -/

def flipv (j : ℕ) : ℕ := if j % 2 = 0 then j + 1 else j - 1

/-- Two horizontal dominoes in column block b, in rows 2a and 2c+1 (a ≤ c). -/
def HType (σ : Equiv.Perm (Cell n)) (a b c : ℕ) : Prop :=
  a ≤ c ∧ c < n ∧ b < n ∧
  (∀ x : Cell n, ¬ Diag x (σ x) → x.2.val / 2 = b ∧ (x.1.val = 2 * a ∨ x.1.val = 2 * c + 1)) ∧
  (∀ x : Cell n, x.2.val / 2 = b → (x.1.val = 2 * a ∨ x.1.val = 2 * c + 1) →
    (σ x).1.val = x.1.val ∧ (σ x).2.val = flipv x.2.val)

theorem classify {σ : Equiv.Perm (Cell n)} (hσ : IsTiling σ)
    (h4 : (univ.filter fun x => ¬ Diag x (σ x)).card = 4) :
    (∃ a b c, HType σ a b c) ∨ (∃ a b c, HType (cj phT sym_phT.inv σ) a b c) := by
  obtain ⟨p, s, hp1, hp2, hs1, hs2, hps1, hps2, hpn, hsn, hB⟩ := black_struct hσ h4
  obtain ⟨q, r, hq1, hq2, hr1, hr2, hqr1, hqr2, hqn, hrn, hW⟩ := white_struct hσ h4
  have hsp := side_vals (nd_side hσ hpn)
  have hss := side_vals (nd_side hσ hsn)
  have hip : σ (σ p) = p := (hσ p).1
  have his : σ (σ s) = s := (hσ s).1
  have hσp : σ p = q ∨ σ p = r := hW (σ p) (by omega) (nd_closed hσ hpn)
  have hσs : σ s = q ∨ σ s = r := hW (σ s) (by omega) (nd_closed hσ hsn)
  have hne : σ p ≠ σ s := fun h => by have := σ.injective h; rw [this] at hp1; omega
  have l1 := p.1.isLt; have l2 := p.2.isLt; have l3 := s.1.isLt; have l4 := s.2.isLt
  have l5 := q.1.isLt; have l6 := q.2.isLt; have l7 := r.1.isLt; have l8 := r.2.isLt
  rcases hσp with h1 | h1
  · have h2 : σ s = r := hσs.resolve_left (fun h => hne (h1.trans h.symm))
    have hq : σ q = p := by rw [← h1, hip]
    have hr : σ r = s := by rw [← h2, his]
    rw [h1] at hsp; rw [h2] at hss
    have hv : q.1.val = p.1.val ∧ q.2.val = p.2.val + 1 ∧ s.2.val = p.2.val + 1 ∧
        r.1.val = s.1.val ∧ r.2.val = p.2.val := by omega
    left
    refine ⟨p.1.val / 2, p.2.val / 2, s.1.val / 2, by omega, by omega, by omega, ?_, ?_⟩
    · intro x hx
      by_cases hc : x.1.val % 2 = x.2.val % 2
      · rcases hB x hc hx with h | h <;> rw [h] <;> omega
      · rcases hW x hc hx with h | h <;> rw [h] <;> omega
    · intro x hx1 hx2
      have hxl := x.2.isLt
      have key : x = p ∨ x = q ∨ x = s ∨ x = r := by
        rcases hx2 with h | h
        · by_cases h' : x.2.val % 2 = 0
          · exact Or.inl (cell_ext (by omega) (by omega))
          · exact Or.inr (Or.inl (cell_ext (by omega) (by omega)))
        · by_cases h' : x.2.val % 2 = 1
          · exact Or.inr (Or.inr (Or.inl (cell_ext (by omega) (by omega))))
          · exact Or.inr (Or.inr (Or.inr (cell_ext (by omega) (by omega))))
      unfold flipv
      rcases key with h | h | h | h <;> rw [h]
      · rw [h1]; split_ifs <;> omega
      · rw [hq]; split_ifs <;> omega
      · rw [h2]; split_ifs <;> omega
      · rw [hr]; split_ifs <;> omega
  · have h2 : σ s = q := hσs.resolve_right (fun h => hne (h1.trans h.symm))
    have hr : σ r = p := by rw [← h1, hip]
    have hq : σ q = s := by rw [← h2, his]
    rw [h1] at hsp; rw [h2] at hss
    have hv : r.2.val = p.2.val ∧ r.1.val = p.1.val + 1 ∧ s.1.val = p.1.val + 1 ∧
        q.2.val = s.2.val ∧ q.1.val = p.1.val := by omega
    right
    refine ⟨p.2.val / 2, p.1.val / 2, s.2.val / 2, by omega, by omega, by omega, ?_, ?_⟩
    · intro x hx
      rw [cj_diag sym_phT] at hx
      have hx1 : (phT x).1.val = x.2.val := rfl
      have hx2 : (phT x).2.val = x.1.val := rfl
      by_cases hc : (phT x).1.val % 2 = (phT x).2.val % 2
      · rcases hB (phT x) hc hx with h | h <;> rw [h] at hx1 hx2 <;> omega
      · rcases hW (phT x) hc hx with h | h <;> rw [h] at hx1 hx2 <;> omega
    · intro x hx1 hx2
      have hxl := x.1.isLt; have hxl2 := x.2.isLt
      have key : phT x = p ∨ phT x = r ∨ phT x = q ∨ phT x = s := by
        rcases hx2 with h | h
        · by_cases h' : x.2.val % 2 = 0
          · exact Or.inl (cell_ext (show x.2.val = _ by omega) (show x.1.val = _ by omega))
          · exact Or.inr (Or.inl (cell_ext (show x.2.val = _ by omega) (show x.1.val = _ by omega)))
        · by_cases h' : x.2.val % 2 = 0
          · exact Or.inr (Or.inr (Or.inl
              (cell_ext (show x.2.val = _ by omega) (show x.1.val = _ by omega))))
          · exact Or.inr (Or.inr (Or.inr
              (cell_ext (show x.2.val = _ by omega) (show x.1.val = _ by omega))))
      show (σ (phT x)).2.val = x.1.val ∧ (σ (phT x)).1.val = flipv x.2.val
      unfold flipv
      rcases key with h | h | h | h
      · have e1 : x.2.val = p.1.val := congrArg (fun y : Cell n => y.1.val) h
        have e2 : x.1.val = p.2.val := congrArg (fun y : Cell n => y.2.val) h
        rw [h, h1]; split_ifs <;> omega
      · have e1 : x.2.val = r.1.val := congrArg (fun y : Cell n => y.1.val) h
        have e2 : x.1.val = r.2.val := congrArg (fun y : Cell n => y.2.val) h
        rw [h, hr]; split_ifs <;> omega
      · have e1 : x.2.val = q.1.val := congrArg (fun y : Cell n => y.1.val) h
        have e2 : x.1.val = q.2.val := congrArg (fun y : Cell n => y.2.val) h
        rw [h, hq]; split_ifs <;> omega
      · have e1 : x.2.val = s.1.val := congrArg (fun y : Cell n => y.1.val) h
        have e2 : x.1.val = s.2.val := congrArg (fun y : Cell n => y.2.val) h
        rw [h, h2]; split_ifs <;> omega

/-! ### The explicit tiling with two horizontal dominoes -/

def tiv (a b c n i j : ℕ) : ℕ :=
  if j / 2 = b ∧ 2 * a ≤ i ∧ i ≤ 2 * c + 1 ∧ c < n then
    (if i = 2 * a ∨ i = 2 * c + 1 then i else if i % 2 = 1 then i + 1 else i - 1)
  else (if i % 2 = 0 then i + 1 else i - 1)

theorem tiv_lt (a b c : ℕ) {i : ℕ} (j : ℕ) (hi : i < 2 * n) : tiv a b c n i j < 2 * n := by
  unfold tiv; split_ifs <;> omega

def tauF (a b c : ℕ) (x : Cell n) : Cell n :=
  (⟨tiv a b c n x.1.val x.2.val, tiv_lt a b c x.2.val x.1.isLt⟩, flip x.2)

theorem tauF_inv (a b c : ℕ) : Function.Involutive (tauF (n := n) a b c) := by
  intro x
  apply cell_ext
  · simp only [tauF, flip_val]
    unfold tiv
    have := x.1.isLt
    split_ifs <;> omega
  · simp only [tauF, flip_flip]

def tauH (a b c : ℕ) : Equiv.Perm (Cell n) :=
  Function.Involutive.toPerm (tauF a b c) (tauF_inv a b c)

theorem tauH_1 (a b c : ℕ) (x : Cell n) : (tauH a b c x).1.val = tiv a b c n x.1.val x.2.val := rfl

theorem tauH_2 (a b c : ℕ) (x : Cell n) : (tauH a b c x).2.val = flipv x.2.val := rfl

theorem tauH_inv (a b c : ℕ) (x : Cell n) : tauH a b c (tauH a b c x) = x := tauF_inv a b c x

theorem tauH_tiling (a b c : ℕ) : IsTiling (tauH (n := n) a b c) := by
  intro x
  refine ⟨tauH_inv a b c x, ?_⟩
  have h1 := x.1.isLt
  by_cases h : tiv a b c n x.1.val x.2.val = x.1.val
  · left
    left
    refine ⟨Fin.ext (by rw [tauH_1]; omega), ?_⟩
    rw [tauH_2]; unfold flipv; split_ifs <;> omega
  · right
    unfold Diag
    rw [tauH_1, tauH_2]
    unfold flipv
    unfold tiv at h ⊢
    split_ifs at h ⊢ <;> omega

theorem HType_tau {a b c : ℕ} (hac : a ≤ c) (hc : c < n) (hb : b < n) :
    HType (tauH (n := n) a b c) a b c := by
  refine ⟨hac, hc, hb, ?_, ?_⟩
  · intro x hx
    have := x.1.isLt
    unfold Diag at hx
    rw [tauH_1, tauH_2] at hx
    unfold tiv flipv at hx
    split_ifs at hx <;> omega
  · intro x h1 h2
    rw [tauH_1, tauH_2]
    refine ⟨?_, rfl⟩
    unfold tiv
    rw [if_pos ⟨h1, by omega, by omega, hc⟩, if_pos h2]

theorem tau_OO (a b c : ℕ) (hc : c < n) (x : Cell n) (X Y : ℕ) (hx1 : x.1.val = 2 * X + 1)
    (hx2 : x.2.val = 2 * Y + 1) (hs : ¬ (X = c ∧ Y = b)) :
    (tauH a b c x).2.val = 2 * Y ∧
      ((Y = b ∧ a ≤ X ∧ X < c ∧ (tauH a b c x).1.val = 2 * X + 2) ∨
       (¬ (Y = b ∧ a ≤ X ∧ X < c) ∧ (tauH a b c x).1.val = 2 * X)) := by
  rw [tauH_1, tauH_2]
  unfold tiv flipv
  split_ifs <;> omega

theorem tau_EE (a b c : ℕ) (hc : c < n) (z : Cell n) (X Y : ℕ) (hz1 : z.1.val = 2 * X)
    (hz2 : z.2.val = 2 * Y) (hp : ¬ (X = a ∧ Y = b)) :
    (tauH a b c z).2.val = 2 * Y + 1 ∧
      ((Y = b ∧ a < X ∧ X ≤ c ∧ (tauH a b c z).1.val = 2 * X - 1) ∨
       (¬ (Y = b ∧ a < X ∧ X ≤ c) ∧ (tauH a b c z).1.val = 2 * X + 1)) := by
  rw [tauH_1, tauH_2]
  unfold tiv flipv
  split_ifs <;> omega

/-! ### The sweep: the black part is forced -/

def rk (a b c n X Y : ℕ) : ℕ :=
  if Y ≠ b then n - 1 - X else if c < X then n - 1 - X
  else if X < a then n - 1 - c + (a - 1 - X) else n - 1 - c + X

theorem rk_spec (a b c n X Y : ℕ) :
    (Y ≠ b ∧ rk a b c n X Y = n - 1 - X) ∨ (Y = b ∧ c < X ∧ rk a b c n X Y = n - 1 - X) ∨
    (Y = b ∧ X ≤ c ∧ X < a ∧ rk a b c n X Y = n - 1 - c + (a - 1 - X)) ∨
    (Y = b ∧ X ≤ c ∧ a ≤ X ∧ rk a b c n X Y = n - 1 - c + X) := by
  unfold rk; split_ifs <;> omega


theorem sweep_arith (a b c n X Y z1 z2 t1 t2 w1 w2 : ℕ) (hc : c < n)
    (hX : 2 * X + 1 < 2 * n) (hY : 2 * Y + 1 < 2 * n) (hs : ¬ (X = c ∧ Y = b))
    (hz1 : z1 = 2 * X ∨ z1 = 2 * X + 2) (hz2 : z2 = 2 * Y ∨ z2 = 2 * Y + 2)
    (hzl1 : z1 < 2 * n) (hzl2 : z2 < 2 * n) (hzp : ¬ (z1 / 2 = a ∧ z2 / 2 = b))
    (htx : t2 = 2 * Y ∧ ((Y = b ∧ a ≤ X ∧ X < c ∧ t1 = 2 * X + 2) ∨
      (¬ (Y = b ∧ a ≤ X ∧ X < c) ∧ t1 = 2 * X)))
    (htz : w2 = 2 * (z2 / 2) + 1 ∧ ((z2 / 2 = b ∧ a < z1 / 2 ∧ z1 / 2 ≤ c ∧ w1 = 2 * (z1 / 2) - 1) ∨
      (¬ (z2 / 2 = b ∧ a < z1 / 2 ∧ z1 / 2 ≤ c) ∧ w1 = 2 * (z1 / 2) + 1)))
    (hne : ¬ (z1 = t1 ∧ z2 = t2)) :
    (w2 / 2 = Y ∧ rk a b c n (w1 / 2) (w2 / 2) < rk a b c n X Y) ∨
    (w2 / 2 ≠ Y ∧ n - w2 / 2 < n - Y) := by
  obtain ⟨ht2, ht⟩ := htx
  obtain ⟨hw2, hz⟩ := htz
  rcases hz2 with rfl | rfl
  · left
    have e : 2 * Y / 2 = Y := by omega
    rw [e] at hz hzp hw2
    have hw : w2 / 2 = Y := by omega
    refine ⟨hw, ?_⟩
    rw [hw]
    rcases hz1 with rfl | rfl
    · have e1 : 2 * X / 2 = X := by omega
      rw [e1] at hz hzp
      unfold rk
      rcases ht with ⟨h1, h2, h3, h4⟩ | ⟨h1, h4⟩ <;>
        rcases hz with ⟨g1, g2, g3, g4⟩ | ⟨g1, g4⟩ <;> split_ifs <;> omega
    · have e1 : (2 * X + 2) / 2 = X + 1 := by omega
      rw [e1] at hz hzp
      unfold rk
      rcases ht with ⟨h1, h2, h3, h4⟩ | ⟨h1, h4⟩ <;>
        rcases hz with ⟨g1, g2, g3, g4⟩ | ⟨g1, g4⟩ <;> split_ifs <;> omega
  · right
    constructor <;> omega

theorem sweep {σ : Equiv.Perm (Cell n)} (hσ : IsTiling σ) {a b c : ℕ} (hH : HType σ a b c) :
    ∀ A R : ℕ, ∀ x : Cell n, ∀ X Y : ℕ, x.1.val = 2 * X + 1 → x.2.val = 2 * Y + 1 →
      ¬ (X = c ∧ Y = b) → n - Y = A → rk a b c n X Y = R → σ x = tauH a b c x := by
  obtain ⟨hac, hc, hb, hND, hDom⟩ := hH
  intro A
  induction A using Nat.strong_induction_on with
  | _ A ihA =>
  intro R
  induction R using Nat.strong_induction_on with
  | _ R ihR =>
  intro x X Y hx1 hx2 hs hA hR
  have hxl1 := x.1.isLt; have hxl2 := x.2.isLt
  have hd : Diag x (σ x) := by
    by_contra h
    obtain ⟨h1, h2⟩ := hND x h
    omega
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z, z = σ x := ⟨_, rfl⟩
  have hzz : σ z = x := by rw [hz]; exact (hσ x).1
  have hdv : (x.1.val + 1 = z.1.val ∨ z.1.val + 1 = x.1.val) ∧
      (x.2.val + 1 = z.2.val ∨ z.2.val + 1 = x.2.val) := by rw [hz]; exact hd
  have hzl1 := z.1.isLt; have hzl2 := z.2.isLt
  have hz1 : z.1.val = 2 * X ∨ z.1.val = 2 * X + 2 := by omega
  have hz2 : z.2.val = 2 * Y ∨ z.2.val = 2 * Y + 2 := by omega
  have hXl : 2 * X + 1 < 2 * n := by omega
  have hYl : 2 * Y + 1 < 2 * n := by omega
  have hzp : ¬ (z.1.val / 2 = a ∧ z.2.val / 2 = b) := by
    intro h
    have := (hDom z (by omega) (Or.inl (by omega))).1
    rw [hzz] at this
    omega
  have htx := tau_OO a b c hc x X Y hx1 hx2 hs
  have htz := tau_EE a b c hc z (z.1.val / 2) (z.2.val / 2) (by omega) (by omega) hzp
  obtain ⟨w, hw⟩ : ∃ w, w = tauH a b c z := ⟨_, rfl⟩
  have hww : tauH a b c w = z := by rw [hw]; exact tauH_inv a b c z
  rw [← hw] at htz
  have hne' : ¬ (z.1.val = (tauH a b c x).1.val ∧ z.2.val = (tauH a b c x).2.val) :=
    fun h => hne (by rw [← hz]; exact cell_ext h.1 h.2)
  have hwl1 := w.1.isLt; have hwl2 := w.2.isLt
  have hwo : w.1.val = 2 * (w.1.val / 2) + 1 ∧ w.2.val = 2 * (w.2.val / 2) + 1 := by omega
  have hws : ¬ (w.1.val / 2 = c ∧ w.2.val / 2 = b) := by omega
  have hk := sweep_arith a b c n X Y z.1.val z.2.val (tauH a b c x).1.val (tauH a b c x).2.val
    w.1.val w.2.val hc hXl hYl hs hz1 hz2 hzl1 hzl2 hzp htx htz hne'
  have hsw : σ w = tauH a b c w := by
    rcases hk with ⟨hY, hlt⟩ | ⟨hY, hlt⟩
    · exact ihR (rk a b c n (w.1.val / 2) (w.2.val / 2)) (by omega) w _ _ hwo.1 hwo.2 hws
        (by omega) rfl
    · exact ihA (n - w.2.val / 2) (by omega) _ w _ _ hwo.1 hwo.2 hws rfl rfl
  rw [hww] at hsw
  have hwx : w = x := σ.injective (hsw.trans hz)
  exact hne (by rw [← hwx, hww, hsw])

/-! ### Uniqueness -/

theorem HType_R {σ : Equiv.Perm (Cell n)} {a b c : ℕ} (hH : HType σ a b c) :
    HType (cj phR sym_phR.inv σ) a (n - 1 - b) c := by
  obtain ⟨hac, hc, hb, hND, hDom⟩ := hH
  refine ⟨hac, hc, by omega, ?_, ?_⟩
  · intro x hx
    rw [cj_diag sym_phR] at hx
    have h := hND _ hx
    simp only [phR, Fin.val_rev] at h
    have := x.2.isLt
    omega
  · intro x h1 h2
    have hx2 := x.2.isLt
    have h := hDom (phR x) (by simp only [phR, Fin.val_rev]; omega) (by simp only [phR]; exact h2)
    rw [cj_apply]
    have := (σ (phR x)).2.isLt
    simp only [phR, Fin.val_rev] at h this ⊢
    unfold flipv at h ⊢
    split_ifs at h ⊢ <;> omega

theorem tau_R (a b c : ℕ) (hb : b < n) :
    cj phR sym_phR.inv (tauH (n := n) a b c) = tauH a (n - 1 - b) c := by
  apply Equiv.ext
  intro x
  have := x.2.isLt
  apply cell_ext
  · rw [cj_apply]
    simp only [phR, tauH_1, Fin.val_rev]
    unfold tiv
    split_ifs <;> omega
  · rw [cj_apply]
    simp only [phR, tauH_2, Fin.val_rev]
    unfold flipv
    split_ifs <;> omega

theorem uniq {σ : Equiv.Perm (Cell n)} (hσ : IsTiling σ) {a b c : ℕ} (hH : HType σ a b c) :
    σ = tauH a b c := by
  have hH' := hH
  obtain ⟨hac, hc, hb, hND, hDom⟩ := hH'
  have hT := HType_tau (n := n) hac hc hb
  have hOO : ∀ x : Cell n, x.1.val % 2 = 1 → x.2.val % 2 = 1 →
      ¬ (x.1.val = 2 * c + 1 ∧ x.2.val = 2 * b + 1) → σ x = tauH a b c x := by
    intro x h1 h2 h3
    exact sweep hσ hH _ _ x (x.1.val / 2) (x.2.val / 2) (by omega) (by omega) (by omega) rfl rfl
  have hOE : ∀ x : Cell n, x.1.val % 2 = 1 → x.2.val % 2 = 0 →
      ¬ (x.1.val = 2 * c + 1 ∧ x.2.val = 2 * b) → σ x = tauH a b c x := by
    intro x h1 h2 h3
    have hx2 := x.2.isLt
    have hs := sweep (cj_tiling sym_phR hσ) (HType_R hH) _ _ (phR x) (x.1.val / 2)
      ((phR x).2.val / 2) (by simp only [phR]; omega) (by simp only [phR, Fin.val_rev]; omega)
      (by simp only [phR, Fin.val_rev]; omega) rfl rfl
    rw [← tau_R a b c hb, cj_apply, cj_apply] at hs
    have hi : ∀ y : Cell n, phR (phR y) = y := sym_phR.inv
    rw [hi] at hs
    exact sym_phR.inv.injective hs
  have hDomEq : ∀ x : Cell n, x.2.val / 2 = b → (x.1.val = 2 * a ∨ x.1.val = 2 * c + 1) →
      σ x = tauH a b c x := by
    intro x h1 h2
    have e1 := hDom x h1 h2
    have e2 := hT.2.2.2.2 x h1 h2
    exact cell_ext (e1.1.trans e2.1.symm) (e1.2.trans e2.2.symm)
  have hgen : ∀ x : Cell n, σ (tauH a b c x) = tauH a b c (tauH a b c x) →
      σ x = tauH a b c x := by
    intro x h
    rw [tauH_inv] at h
    calc σ x = σ (σ (tauH a b c x)) := by rw [h]
      _ = tauH a b c x := (hσ _).1
  apply Equiv.ext
  intro x
  have hxl1 := x.1.isLt; have hxl2 := x.2.isLt
  by_cases hd : x.2.val / 2 = b ∧ (x.1.val = 2 * a ∨ x.1.val = 2 * c + 1)
  · exact hDomEq x hd.1 hd.2
  · rcases Nat.mod_two_eq_zero_or_one x.1.val with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one x.2.val with h2 | h2
    · apply hgen
      apply hOO
      · rw [tauH_1]; unfold tiv; split_ifs <;> omega
      · rw [tauH_2]; unfold flipv; split_ifs <;> omega
      · rw [tauH_1, tauH_2]; unfold tiv flipv; split_ifs <;> omega
    · apply hgen
      apply hOE
      · rw [tauH_1]; unfold tiv; split_ifs <;> omega
      · rw [tauH_2]; unfold flipv; split_ifs <;> omega
      · rw [tauH_1, tauH_2]; unfold tiv flipv; split_ifs <;> omega
    · exact hOE x h1 h2 (by omega)
    · exact hOO x h1 h2 (by omega)

/-! ### Distinctness -/

theorem HType_unique {σ : Equiv.Perm (Cell n)} {a b c a' b' c' : ℕ} (h : HType σ a b c)
    (h' : HType σ a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨hac, hc, hb, hND, hDom⟩ := h
  obtain ⟨-, -, -, hND', -⟩ := h'
  have hp := hDom (⟨2 * a, by omega⟩, ⟨2 * b, by omega⟩) (show 2 * b / 2 = b by omega) (Or.inl rfl)
  have hs := hDom (⟨2 * c + 1, by omega⟩, ⟨2 * b + 1, by omega⟩) (show (2 * b + 1) / 2 = b by omega)
    (Or.inr rfl)
  have np : ¬ Diag ((⟨2 * a, by omega⟩, ⟨2 * b, by omega⟩) : Cell n)
      (σ (⟨2 * a, by omega⟩, ⟨2 * b, by omega⟩)) := by
    intro hd; unfold Diag at hd; dsimp only at hd hp; omega
  have ns : ¬ Diag ((⟨2 * c + 1, by omega⟩, ⟨2 * b + 1, by omega⟩) : Cell n)
      (σ (⟨2 * c + 1, by omega⟩, ⟨2 * b + 1, by omega⟩)) := by
    intro hd; unfold Diag at hd; dsimp only at hd hs; omega
  have e1 := hND' _ np
  have e2 := hND' _ ns
  dsimp only at e1 e2
  omega

theorem HType_not_both {σ : Equiv.Perm (Cell n)} {a b c a' b' c' : ℕ} (h : HType σ a b c)
    (h' : HType (cj phT sym_phT.inv σ) a' b' c') : False := by
  obtain ⟨hac, hc, hb, hND, hDom⟩ := h
  obtain ⟨-, -, -, hND', hDom'⟩ := h'
  set p : Cell n := (⟨2 * a, by omega⟩, ⟨2 * b, by omega⟩) with hpdef
  have hp := hDom p (show 2 * b / 2 = b by omega) (Or.inl rfl)
  have np : ¬ Diag p (σ p) := by
    intro hd; unfold Diag at hd; omega
  have hi : ∀ y : Cell n, phT (phT y) = y := sym_phT.inv
  have nq : ¬ Diag (phT p) (cj phT sym_phT.inv σ (phT p)) := by
    rw [cj_diag sym_phT, hi]; exact np
  have e1 := hND' _ nq
  have e1' : (phT p).2.val / 2 = b' ∧ ((phT p).1.val = 2 * a' ∨ (phT p).1.val = 2 * c' + 1) := e1
  have hq := hDom' (phT p) e1'.1 e1'.2
  rw [cj_apply, hi] at hq
  have h3 : (phT (σ p)).1.val = (σ p).2.val := rfl
  have h4 : (phT p).1.val = p.2.val := rfl
  rw [h3, h4] at hq
  unfold flipv at hp
  have : p.2.val = 2 * b := rfl
  split_ifs at hp <;> omega

/-! ### Counting -/

theorem nd_tau_card {a b c : ℕ} (hac : a ≤ c) (hc : c < n) (hb : b < n) :
    (univ.filter fun x => ¬ Diag x (tauH (n := n) a b c x)).card = 4 := by
  have hT := HType_tau (n := n) hac hc hb
  have key : ∀ x : Cell n, ¬ Diag x (tauH a b c x) ↔
      (x.2.val / 2 = b ∧ (x.1.val = 2 * a ∨ x.1.val = 2 * c + 1)) := by
    intro x
    constructor
    · exact hT.2.2.2.1 x
    · intro h hd
      have := hT.2.2.2.2 x h.1 h.2
      unfold Diag at hd
      omega
  have hu : (univ : Finset (Fin 2 × Fin 2)).card = 4 := by simp
  rw [← hu]
  symm
  apply Finset.card_nbij'
    (fun u : Fin 2 × Fin 2 => ((⟨if u.1.val = 0 then 2 * a else 2 * c + 1,
        by split_ifs <;> omega⟩ : Fin (2 * n)),
      (⟨2 * b + u.2.val, by have := u.2.isLt; omega⟩ : Fin (2 * n))))
    (fun x : Cell n => ((⟨if x.1.val = 2 * a then 0 else 1, by split_ifs <;> omega⟩ : Fin 2),
      (⟨x.2.val % 2, by omega⟩ : Fin 2)))
  · intro u _
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_univ, true_and]
    rw [key]
    have := u.2.isLt
    dsimp only
    split_ifs <;> omega
  · intro x _
    simp
  · intro u _
    have h1 := u.1.isLt; have h2 := u.2.isLt
    apply Prod.ext
    · apply Fin.ext; dsimp only; split_ifs <;> omega
    · apply Fin.ext; dsimp only; omega
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hx
    obtain ⟨hk1, hk2⟩ := (key x).1 hx
    have := x.2.isLt
    apply cell_ext
    · dsimp only
      rcases hk2 with h | h
      · simp [h]
      · have hne2 : 2 * c + 1 ≠ 2 * a := by omega
        simp [h, hne2]
    · show 2 * b + x.2.val % 2 = x.2.val
      omega

theorem count_le (m k : ℕ) : (∑ c ∈ range m, if k ≤ c then 1 else 0) = m - k := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; split_ifs <;> omega

theorem gauss' (m : ℕ) : (∑ k ∈ range m, (m - k)) * 2 = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Finset.sum_congr rfl (fun k hk => show m + 1 - k = (m - k) + 1 by
      simp only [Finset.mem_range] at hk; omega), sum_add_distrib, sum_const, card_range,
      smul_eq_mul, mul_one]
    have : m + 1 - m = 1 := by omega
    rw [this]
    nlinarith [ih]

theorem card_Q2 : ((univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2)).card * 2 =
    n * (n + 1) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ a : Fin n, (∑ c : Fin n, if a ≤ c then 1 else 0) = n - a.val := by
    intro a
    rw [show (∑ c : Fin n, if a ≤ c then 1 else 0) =
        ∑ c : Fin n, (fun k : ℕ => if a.val ≤ k then 1 else 0) c.val from
      Finset.sum_congr rfl (fun c _ => by
        show (if a ≤ c then 1 else 0) = (if a.val ≤ c.val then 1 else 0)
        by_cases h : a ≤ c
        · rw [if_pos h, if_pos (show a.val ≤ c.val from h)]
        · rw [if_neg h, if_neg (show ¬ a.val ≤ c.val from h)])]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if a.val ≤ k then 1 else 0) n, count_le]
  rw [Finset.sum_congr rfl (fun a _ => h a), Fin.sum_univ_eq_sum_range (fun k => n - k) n, gauss']

/-- The parameters: orientation, column (row) block b, rows (columns) a ≤ c. -/
noncomputable def Fpar (t : Bool × Fin n × (Fin n × Fin n)) : Equiv.Perm (Cell n) :=
  if t.1 then tauH t.2.2.1.val t.2.1.val t.2.2.2.val
  else cj phT sym_phT.inv (tauH t.2.2.1.val t.2.1.val t.2.2.2.val)

theorem T_second (n : ℕ) (hn : 1 ≤ n) : T n (n ^ 2 - 1) = n ^ 2 * (n + 1) := by
  unfold T
  rw [Fintype.card_subtype]
  have hGc : ∀ σ : Equiv.Perm (Cell n),
      (univ.filter fun c => Diag c (σ c)).card = 2 * (2 * (n ^ 2 - 1)) ↔
        (univ.filter fun c => ¬ Diag c (σ c)).card = 4 := by
    intro σ
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Cell n)))
      (fun c => Diag c (σ c))
    rw [card_cells] at h
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    constructor <;> intro h' <;> omega
  set Pm := (univ : Finset Bool) ×ˢ (univ : Finset (Fin n)) ×ˢ
    ((univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≤ p.2) with hPm
  have hPc : Pm.card = n ^ 2 * (n + 1) := by
    rw [hPm, Finset.card_product, Finset.card_product, card_univ, card_univ, Fintype.card_bool,
      Fintype.card_fin]
    have h2 := card_Q2 (n := n)
    nlinarith [h2]
  rw [← hPc]
  symm
  apply Finset.card_bij (fun t _ => Fpar t)
  · rintro ⟨h, b, a, c⟩ ht
    simp only [hPm, mem_product, mem_univ, mem_filter, true_and] at ht
    have hac : a.val ≤ c.val := ht
    simp only [mem_filter, mem_univ, true_and]
    rw [hGc]
    cases h
    · simp only [Fpar, Bool.false_eq_true, if_false]
      exact ⟨cj_tiling sym_phT (tauH_tiling _ _ _),
        by rw [cj_card_nd sym_phT]; exact nd_tau_card hac c.isLt b.isLt⟩
    · simp only [Fpar, if_true]
      exact ⟨tauH_tiling _ _ _, nd_tau_card hac c.isLt b.isLt⟩
  · rintro ⟨h, b, a, c⟩ ht ⟨h', b', a', c'⟩ ht' he
    simp only [hPm, mem_product, mem_univ, mem_filter, true_and] at ht ht'
    have hac : a.val ≤ c.val := ht
    have hac' : a'.val ≤ c'.val := ht'
    have T1 := HType_tau (n := n) hac c.isLt b.isLt
    have T2 := HType_tau (n := n) hac' c'.isLt b'.isLt
    have fin : a.val = a'.val ∧ b.val = b'.val ∧ c.val = c'.val → h = h' →
        (h, b, a, c) = (h', b', a', c') := by
      rintro ⟨e1, e2, e3⟩ e4
      rw [Fin.ext e1, Fin.ext e2, Fin.ext e3, e4]
    cases h <;> cases h' <;> simp only [Fpar, Bool.false_eq_true, if_false, if_true] at he
    · have he2 := congrArg (cj phT sym_phT.inv) he
      rw [cj_cj, cj_cj] at he2
      rw [he2] at T1
      exact fin (HType_unique T1 T2) rfl
    · rw [← he] at T2
      exact (HType_not_both T2 (by rw [cj_cj]; exact T1)).elim
    · rw [he] at T1
      exact (HType_not_both T1 (by rw [cj_cj]; exact T2)).elim
    · rw [he] at T1
      exact fin (HType_unique T1 T2) rfl
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    rw [hGc] at hσ
    rcases classify hσ.1 hσ.2 with ⟨a, b, c, hH⟩ | ⟨a, b, c, hH⟩
    · have hH' := hH
      obtain ⟨hac, hc, hb, -, -⟩ := hH'
      refine ⟨(true, ⟨b, hb⟩, ⟨a, by omega⟩, ⟨c, hc⟩), ?_, ?_⟩
      · simp only [hPm, mem_product, mem_univ, mem_filter, true_and]
        exact hac
      · simp only [Fpar, if_true]
        exact (uniq hσ.1 hH).symm
    · have hH' := hH
      obtain ⟨hac, hc, hb, -, -⟩ := hH'
      refine ⟨(false, ⟨b, hb⟩, ⟨a, by omega⟩, ⟨c, hc⟩), ?_, ?_⟩
      · simp only [hPm, mem_product, mem_univ, mem_filter, true_and]
        exact hac
      · simp only [Fpar, Bool.false_eq_true, if_false]
        rw [← uniq (cj_tiling sym_phT hσ.1) hH, cj_cj]

end Second

end A401673

#print axioms A401673.T_top
#print axioms A401673.T_second
