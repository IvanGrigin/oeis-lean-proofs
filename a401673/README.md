# A401673: T(n,n^2) = 1 and T(n,n^2-1) = n^2(n+1) for all n

**Status (28 November 2026).** Found, written and formalised in Lean by Claude (Anthropic, model Claude Opus 5.5) in a research session run by Ivan Grigin; the Lean file was recompiled and its statements compared with the OEIS entry by a second instance (Claude Fable 5.2). Both formulas are proved: the first for all n >= 0, the second for all n >= 1. There has been no external peer review, and no literature search beyond the entry. [OEIS A401673](https://oeis.org/A401673)

Source: OEIS A401673 (entry #9, Nov 09 2026) by D. Ryłko; its PARI program fixes the pieces.

## Definition

A tiling of the 2n x 2n board is a partition of its cells into pairs, each pair being either a domino
(two cells sharing a side) or a diagonal domicule (two cells sharing only a corner). Crossing diagonal
pieces are allowed (the entry's example T(1,1) = 1 and the PARI program, which pairs cell p with p+1,
p+w-1, p+w, p+w+1, both confirm this). Equivalently, tilings are perfect matchings of the king graph on
the board. T(n,k) counts tilings with exactly 2k diagonal domicules. A tiling has 2n^2 pieces, so
T(n,n^2) counts tilings with no domino and T(n,n^2-1) counts tilings with exactly two dominoes.

Cells are (i,j) with 0 <= i,j < 2n. Classify them by parities:
EE(a,b) = (2a,2b), OO(a,b) = (2a+1,2b+1), EO(a,b) = (2a,2b+1), OE(a,b) = (2a+1,2b), with 0 <= a,b < n.
Black cells (i+j even) are EE and OO; white cells are EO and OE.

A diagonal domicule changes both coordinates by 1, so it joins two cells of the same color and of
opposite types (EE–OO or EO–OE). A domino joins a black and a white cell.

## The black and white diagonal graphs

Let G_B be the graph on black cells with diagonal adjacency. It is bipartite with parts EE and OO
(n^2 each), and (2a±1, 2b±1) shows:

> EE(a,b) ~ OO(c,d)  iff  c ∈ {a-1,a} and d ∈ {b-1,b}.

Let G_W be the graph on white cells with diagonal adjacency. The reflection ρ(i,j) = (i, 2n-1-j) maps
the board to itself, swaps colors, preserves diagonal adjacency, and sends EO(a,b) to EE(a,n-1-b) and
OE(c,d) to OO(c,n-1-d). So ρ is an isomorphism G_W → G_B.

**Lemma 1.** G_B has exactly one perfect matching, M_0 = {EE(a,b)–OO(a,b)}.

*Proof.* M_0 consists of edges (take c=a, d=b). Let M be any perfect matching. Induct on a+b
decreasingly that OO(a,b) is matched to EE(a,b) in M. The neighbours of OO(a,b) are EE(a,b),
EE(a+1,b), EE(a,b+1), EE(a+1,b+1) (those inside the board). Each of the last three is EE(c,d) with
c+d > a+b, so by induction it is matched to OO(c,d) ≠ OO(a,b). Hence OO(a,b) is matched to EE(a,b). ∎

By ρ, G_W also has exactly one perfect matching, {EO(a,b)–OE(a,b)}.

**Lemma 2.** For 0 <= a,b,c,d < n the number of perfect matchings of G_B − EE(a,b) − OO(c,d) is the
Delannoy number D(c−a, d−b) if c >= a and d >= b, and 0 otherwise. Here D(p,q) counts lattice paths
from (0,0) to (p,q) with steps (1,0), (0,1), (1,1).

*Proof.* Let p = EE(a,b), s = OO(c,d), and let M be a perfect matching of G_B − p − s. In M Δ M_0
every vertex other than p, s has degree 0 or 2, and p, s have degree 1
(they are covered by M_0 only). So M Δ M_0 is a path P from p to s together with disjoint cycles. A cycle
alternates between M and M_0 and avoids p and s, so M_0 Δ C would be a second perfect matching of G_B,
contradicting Lemma 1. Hence M = M_0 Δ P, where P is a path from p to s whose edges alternate, starting
and ending with M_0-edges. Conversely, for any such path P, M_0 Δ P is a perfect matching of G_B − p − s.

Write such a path as EE(z_0), OO(z_0), EE(z_1), OO(z_1), ..., EE(z_t), OO(z_t), with z_0 = (a,b),
z_t = (c,d); the edges OO(z_k)–EE(z_{k+1}) are not in M_0. By the adjacency rule, z_{k+1} − z_k is
(1,0), (0,1) or (1,1). Every such sequence of indices is strictly increasing in a+b, so it gives a simple
path, and all intermediate indices lie in the board because both coordinates are monotone between
(a,b) and (c,d). So the paths P correspond bijectively to lattice paths from (a,b) to (c,d) with these
steps. Their number is D(c−a, d−b), and there are none unless c >= a and d >= b. ∎

Applying ρ: the number of perfect matchings of G_W − EO(a,b) − OE(c,d) is D(c−a, b−d) if c >= a and
b >= d, and 0 otherwise.

## Theorem 1. T(n,n^2) = 1 for all n >= 0.

A tiling without dominoes consists of diagonal domicules, each inside one color, so it is a pair
(perfect matching of G_B, perfect matching of G_W). By Lemma 1 and ρ there is exactly one such pair.
(It places both diagonals in every 2 x 2 block {2a,2a+1} x {2b,2b+1}. For n = 0 the empty tiling.) ∎

## Theorem 2. T(n,n^2−1) = n^2(n+1) for all n >= 1.

Fix the two dominoes Δ_1, Δ_2 (disjoint) of a tiling with exactly two dominoes. The rest of the tiling is
a perfect matching of G_B minus the two black cells of Δ_1, Δ_2, times one of G_W minus their two white
cells. G_B is bipartite with equal parts, so a perfect matching after deleting two black cells exists only
if one deleted cell is EE and the other OO; likewise one white cell must be EO and the other OE.

Each domino has one black and one white cell. Horizontal dominoes join EE–EO or OO–OE; vertical ones join
EE–OE or OO–EO. With one EE, one OO, one EO and one OE in total, the two dominoes are either both
horizontal (EE–EO and OO–OE) or both vertical (EE–OE and OO–EO).

*Both horizontal.* The EE–EO domino is {EE(a,b), EO(a,b')} with b' ∈ {b, b−1} (cells (2a,2b) and
(2a,2b±1)). The OO–OE domino is {OO(c,d), OE(c,d')} with d' ∈ {d, d+1}. By Lemma 2 the black factor is
nonzero only if c >= a and d >= b; the white factor only if c >= a and b' >= d'. But b' <= b <= d <= d',
so b' = b = d = d'. Then both factors are D(c−a, 0) = 1. The two dominoes are {(2a,2b),(2a,2b+1)} and
{(2c+1,2b),(2c+1,2b+1)}; they lie in different rows, so they are disjoint. The count is the number of
triples (b, a, c) with 0 <= b < n and 0 <= a <= c < n, that is n · n(n+1)/2.

*Both vertical.* The transposition (i,j) -> (j,i) maps tilings to tilings, keeps diagonal domicules
diagonal and exchanges horizontal and vertical dominoes. So this case also contributes n · n(n+1)/2.

Total: n^2(n+1). ∎

## Checks ([verify.py](verify.py), [run.log](run.log))

The script reads the b-file of the entry; download `b401673.txt` from https://oeis.org/A401673/b401673.txt into the same folder before running it.


Independent transfer matrix reproduces the b-file rows n <= 5; brute-force matching counts confirm
Lemma 1, Lemma 2 (black and white versions) and the sum over all pairs of disjoint dominoes for n <= 6;
the b-file satisfies both formulas for n <= 10. These checks support but are not needed for the proof.

## Lean

Both theorems are proved in full in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/A401673.lean](lean/A401673.lean), without `sorry` and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

```lean
abbrev Cell (n : ℕ) := Fin (2 * n) × Fin (2 * n)

def IsTiling {n : ℕ} (σ : Equiv.Perm (Cell n)) : Prop :=
  ∀ c, σ (σ c) = c ∧ (Side c (σ c) ∨ Diag c (σ c))

noncomputable def T (n k : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Cell n) //
    IsTiling σ ∧ (univ.filter (fun c => Diag c (σ c))).card = 2 * (2 * k)}

theorem T_top (n : ℕ) : T n (n ^ 2) = 1
theorem T_second (n : ℕ) (hn : 1 ≤ n) : T n (n ^ 2 - 1) = n ^ 2 * (n + 1)
```

How the definition is encoded: a tiling is a partition of the cells into pairs of adjacent cells, and it is represented by the permutation σ that exchanges the two cells of every piece. So σ is an involution and every cell c shares a side (`Side`) or only a corner (`Diag`) with σ c; σ has no fixed points automatically, because a cell is not adjacent to itself. A tiling has exactly 2k diagonal pieces if and only if exactly 4k cells lie in diagonal pieces, which is the condition in `T`. The correspondence between partitions into pairs and such involutions is the standard one and is used as the definition here; it is not itself a Lean theorem.

The file was compiled twice in the same pinned environment (`lake env lean A401673.lean`), by its author and independently; a from-scratch `lake build` of this folder has not been run. The comments in the file cite `PROOF.md`; this is the text above.
