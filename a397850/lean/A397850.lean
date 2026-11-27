import Mathlib

/-!
# OEIS A397850: a(n) > 0 for n ≥ 11

A397850(n) counts the tilings of the 4 × n rectangle by straight trominoes and S/Z-tetrominoes
(rotations and reflections allowed).  We prove that such a tiling exists for every `n ≥ 11`
(proof by Codex: explicit tilings of widths 11 and 13, and 4 × 3 blocks of horizontal trominoes).

A placed piece is a kind together with the row and column of the top-left corner of its bounding
box; `cells` lists its cells `(row, column)`.  A tiling of width `n` is a list of placed pieces
whose cells all lie in the board `{0,…,3} × {0,…,n-1}` and such that every cell of the board
belongs to exactly one piece.
-/

namespace A397850

/-- The six orientations: two of the straight tromino and four of the S/Z-tetromino. -/
inductive Kind
  | H | V | S | Z | SV | ZV
  deriving DecidableEq

/-- Cells of a piece of the given kind whose bounding box has top-left corner `(r, c)`. -/
def cells : Kind → ℕ → ℕ → List (ℕ × ℕ)
  | .H, r, c => [(r, c), (r, c + 1), (r, c + 2)]
  | .V, r, c => [(r, c), (r + 1, c), (r + 2, c)]
  | .S, r, c => [(r, c), (r, c + 1), (r + 1, c + 1), (r + 1, c + 2)]
  | .Z, r, c => [(r, c + 1), (r, c + 2), (r + 1, c), (r + 1, c + 1)]
  | .SV, r, c => [(r, c), (r + 1, c), (r + 1, c + 1), (r + 2, c + 1)]
  | .ZV, r, c => [(r, c + 1), (r + 1, c), (r + 1, c + 1), (r + 2, c)]

abbrev Piece := Kind × ℕ × ℕ

/-- `L` is a tiling of the 4 × n rectangle. -/
def IsTiling (n : ℕ) (L : List Piece) : Prop :=
  (∀ p ∈ L, ∀ x ∈ cells p.1 p.2.1 p.2.2, x.1 < 4 ∧ x.2 < n) ∧
    ∀ r, r < 4 → ∀ c, c < n →
      L.countP (fun p => decide ((r, c) ∈ cells p.1 p.2.1 p.2.2)) = 1

instance (n : ℕ) (L : List Piece) : Decidable (IsTiling n L) := by
  unfold IsTiling
  infer_instance

/-- Width 11 (13 pieces). -/
def T11 : List Piece :=
  [(.H, 0, 0), (.ZV, 0, 2), (.H, 0, 4), (.Z, 0, 6), (.V, 0, 9), (.V, 0, 10),
   (.V, 1, 0), (.V, 1, 1), (.S, 1, 4), (.ZV, 1, 7), (.Z, 2, 2), (.H, 3, 4), (.H, 3, 8)]

/-- Width 12: four 4 × 3 blocks of horizontal trominoes. -/
def T12 : List Piece :=
  [(.H, 0, 0), (.H, 1, 0), (.H, 2, 0), (.H, 3, 0), (.H, 0, 3), (.H, 1, 3), (.H, 2, 3), (.H, 3, 3),
   (.H, 0, 6), (.H, 1, 6), (.H, 2, 6), (.H, 3, 6), (.H, 0, 9), (.H, 1, 9), (.H, 2, 9), (.H, 3, 9)]

/-- Width 13 (16 pieces). -/
def T13 : List Piece :=
  [(.H, 0, 0), (.Z, 0, 2), (.H, 0, 5), (.H, 0, 8), (.V, 0, 11), (.V, 0, 12),
   (.V, 1, 0), (.V, 1, 1), (.S, 1, 4), (.S, 1, 6), (.H, 1, 8), (.H, 2, 2), (.Z, 2, 8),
   (.H, 3, 2), (.H, 3, 5), (.H, 3, 10)]

set_option maxRecDepth 100000 in
theorem tiling11 : IsTiling 11 T11 := by decide

set_option maxRecDepth 100000 in
theorem tiling12 : IsTiling 12 T12 := by decide

set_option maxRecDepth 100000 in
theorem tiling13 : IsTiling 13 T13 := by decide

/-- A 4 × 3 block of horizontal trominoes in columns `n, n+1, n+2`. -/
def block (n : ℕ) : List Piece := [(.H, 0, n), (.H, 1, n), (.H, 2, n), (.H, 3, n)]

theorem extend {n : ℕ} {L : List Piece} (h : IsTiling n L) : IsTiling (n + 3) (L ++ block n) := by
  refine ⟨?_, ?_⟩
  · intro p hp x hx
    rcases List.mem_append.mp hp with hp | hp
    · have := h.1 p hp x hx
      exact ⟨this.1, by omega⟩
    · simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        rcases hx with rfl | rfl | rfl <;> exact ⟨by norm_num, by omega⟩
  · intro r hr c hc
    rw [List.countP_append]
    by_cases hcn : c < n
    · rw [h.2 r hr c hcn]
      have h1 : c ≠ n := by omega
      have h2 : c ≠ n + 1 := by omega
      have h3 : c ≠ n + 2 := by omega
      simp [block, cells, h1, h2, h3]
    · have h0 : L.countP (fun p => decide ((r, c) ∈ cells p.1 p.2.1 p.2.2)) = 0 := by
        rw [List.countP_eq_zero]
        intro p hp hmem
        have := (h.1 p hp (r, c) (of_decide_eq_true hmem)).2
        exact hcn this
      rw [h0]
      obtain ⟨d, hd, rfl⟩ : ∃ d, d < 3 ∧ c = n + d := ⟨c - n, by omega, by omega⟩
      interval_cases r <;> interval_cases d <;> simp [block, cells]

theorem exists_step (b : ℕ) (hb : ∃ L, IsTiling b L) : ∀ k, ∃ L, IsTiling (b + 3 * k) L := by
  intro k
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨L ++ block (b + 3 * k), by
      have := extend hL
      rwa [show b + 3 * k + 3 = b + 3 * (k + 1) by ring] at this⟩

/-- **A397850.** For every `n ≥ 11` the 4 × n rectangle can be tiled by straight trominoes and
S/Z-tetrominoes. -/
theorem main (n : ℕ) (hn : 11 ≤ n) : ∃ L, IsTiling n L := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 11 + r + 3 * k :=
    ⟨(n - 11) / 3, (n - 11) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · exact exists_step 11 ⟨T11, tiling11⟩ k
  · exact exists_step 12 ⟨T12, tiling12⟩ k
  · exact exists_step 13 ⟨T13, tiling13⟩ k

end A397850

#print axioms A397850.main
