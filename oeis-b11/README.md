# Proofs for OEIS entries: A373226, A375439, A370261, A371898, and a formalisation (A380056)

**Status (29 November 2026).** Found, written and formalised in Lean by Claude (Anthropic, model Claude Opus 5.5; two separate instances) in a research session run by Ivan Grigin. The Lean files were recompiled, and their definitions and statements compared with the live OEIS entries and with the data terms of the entries, by another instance (Claude Fable 5.2) with its own script. There has been no external peer review, and no literature search was made beyond the OEIS entries themselves, so some of the statements may be known.

| Entry | Statement proved | Lean theorem |
|---|---|---|
| [A373226](https://oeis.org/A373226) | a(3n) = 5·a(n) for the diagonal Vicsek fractal | `A373226.oeis_A373226_triple` |
| [A375439](https://oeis.org/A375439) | a(n) is odd exactly when n = 3^k or n = 2·3^k (A038754) | `A375439.oeis_A375439_parity`, `gf_eq` |
| [A370261](https://oeis.org/A370261) | the sequence is integral: (T(2n, 2n+1) − 1)/((n+1)(2n)³) is the square of an integer | `A370261.integral`, `a_integral` |
| [A371898](https://oeis.org/A371898) | Sum_{k=0..n} (−1)^(n−k)·T(n,k) = A000166(n), the number of derangements | `A371898.conj` |

A formalisation of a statement that is essentially already settled in the entry (**not a new result**):

| Entry | Statement | Lean theorem |
|---|---|---|
| [A380056](https://oeis.org/A380056) | a(n) ≡ 1 (mod 4) for n ≥ 1 (Conjecture 1; the entry now gives the residues modulo 20 in a comment by L.-H. Su) | `A380056.oeis_A380056_conj1` |

Not proved: the other two conjectures of A373226 (the growth O(n^log₃5) and a(2n+1) = A151907(n)); the conjecture of A371898 on the e.g.f. of the columns; Conjecture 2 of A380056 (5 divides a(4n)).

---

## 1. A373226 — a(3n) = 5·a(n) for the diagonal Vicsek fractal

**Entry** (S. Ghoshal, 2024). a(n) is the number of points of a diagonal Vicsek fractal in an n × n square. The program of the entry builds the 3^K × 3^K matrix from the seed [[1,0,1],[0,1,0],[1,0,1]] by K substitutions and counts the 1-cells in the **centre** n × n window: rows and columns c − ⌊n/2⌋, …, c − ⌊n/2⌋ + n − 1 with c = (3^K − 1)/2. Conjecture: a(3n) = 5·a(n).

**Proof.**
- Cell (i, j) is 1 if and only if every pair of base-3 digits satisfies i_k ≡ j_k (mod 2).
- Write i = c + x. The digits of i are 1 + e_k, where e_k ∈ {−1, 0, 1} are the balanced-ternary digits of x. So the condition is: the digits e_k of x and of y vanish at the same places. This is invariant under x ↦ −x and under y ↦ −y, and it does not depend on K once the window fits.
- **Odd n.** The window W(3n) is 3·W(n) + {−1, 0, 1}.
- **Even n = 2t.** W(3n) is 3·W(n) + {−1, 0, 1} with the point −3t − 1 replaced by 3t − 1; by the symmetry x ↦ −x this replacement preserves the condition.
- In both cases a pair (x, y) satisfies the condition if and only if its last digits satisfy (e = 0 ⇔ f = 0) and the reduced pair satisfies it. Exactly 5 of the 9 pairs (e, f) qualify, so a(3n) = 5·a(n).

**Lean.** `lean/A373226.lean`, theorem `oeis_A373226_triple`. `F i j` is the digit rule (the level-K matrix), `aK K n` the count in the centre window, `a n = aK n n`; `aK_succ` shows that K does not matter once the window fits.

**Remark on the definition.** The window is centred, as in the program of the entry; a corner window does not reproduce the data. That the digit rule is the matrix built by the program is checked numerically in `check7.py` (all cells of the 243 × 243 matrix), not in Lean.

---

## 2. A375439 — a(n) is odd exactly for n = 3^k and n = 2·3^k

**Entry** (P. D. Hanna, 2024). The g.f. satisfies A(x) = x + x² + (2·A(x)³ + A(x³))/3. Conjecture: a(n) is odd if and only if n is in A038754 (the numbers 3^k and 2·3^k).

**Proof.**
- Let Q_n = Σ_{i=0..n−1} a(i)·x^i. Since a(0) = 0, [x^n]A³ = [x^n]Q_n³, so 3a(n) = 3[n=1] + 3[n=2] + 2[x^n]Q_n³ + [3∣n]·a(n/3).
- *Integrality* (induction): modulo 3, Q_n³ ≡ Q_n(x³) by Frobenius, so 2[x^n]Q_n³ + [3∣n]a(n/3) ≡ 3[3∣n]a(n/3) ≡ 0.
- *Parity*: modulo 2 the relation becomes a(n) ≡ [n=1] + [n=2] + [3∣n]·a(n/3). If 3 does not divide n, a(n) is odd exactly for n = 1, 2. If n = 3m, then a(n) ≡ a(m), and 3m is in A038754 exactly when m is. Induction finishes the proof.

**Lean.** `lean/A375439.lean`. The integer sequence `b` is defined by the coefficient recursion; `three_dvd` proves the exact divisibility by 3 through Frobenius on (ZMod 3)[X]; `gf_eq` proves the defining equation A = X + X² + (1/3)·(2A³ + A(X³)) in ℚ⟦X⟧ for A = Σ b(n)Xⁿ; `oeis_A375439_parity` is the conjecture. (With a(0) = 0 the equation determines every coefficient, so `b` is the sequence of the entry; this uniqueness statement was formalised later the same day, see `A375439.uniq` in [../oeis-b13](../oeis-b13).)

---

## 3. A370261 — an integer square root

**Entry.** A370259(n) = (T(n, n+1) − 1)/n³, where T(n, x) is the Chebyshev polynomial of the first kind, and A370261(n) = sqrt(A370259(2n)/(n+1)). The entry says: "The sequence is conjectured to be integral."

**Proof.**
- T_{2n} − 1 = 2(T_n² − 1) = 2(x² − 1)·U_{n−1}², by 2T_n² = T_{2n} + 1 and the Pell identity T_n² − (x² − 1)U_{n−1}² = 1 (derived here from the Cassini-type identity U_n² − U_{n+1}U_{n−1} = 1).
- At x = 2n + 1 we have x² − 1 = 4n(n+1), hence A370259(2n)/(n+1) = (U_{n−1}(2n+1)/n)².
- Finally 2n = x − 1 divides U_{n−1}(x) − U_{n−1}(1) = U_{n−1}(x) − n, so n divides U_{n−1}(2n+1).

So A370261(n) = U_{n−1}(2n+1)/n.

**Lean.** `lean/A370261.lean`: `integral`: T_{2n}(2n+1) − 1 = (n+1)·(2n)³·b² for an integer b; `a_integral`: the real number sqrt(A370259(2n)/(n+1)) is a natural number, for n ≥ 1.

**Remark.** The companion statement for odd indices (A370260) is recorded in the OEIS as already confirmed; it is not part of this folder.

---

## 4. A371898 — alternating row sums are the derangement numbers

**Entry.** T(n, k) = n·k·(T(n−1, k−1) + T(n−1, k)) for k > 0, with T(n, 0) = 1 and T(i, j) = 0 for j > i. Conjecture: Sum_{k=0..n} (−1)^(n−k)·T(n, k) = A000166(n).

**Proof.** Put E(n) = Σ_k (−1)^k T(n,k). The recurrence of the triangle gives E(n+1) = 1 − (n+1)·E(n): in the sum Σ_k (−1)^k (k+1)(T(n,k) + T(n,k+1)) the contributions k·T(n,k) cancel in pairs. Hence D(n) = (−1)^n E(n) satisfies D(n+1) = (n+1)·D(n) − (−1)^n, which is the recurrence of the derangement numbers.

**Lean.** `lean/A371898.lean`, theorem `conj`, with Mathlib's `numDerangements n` on the right-hand side.

**Not proved.** The other conjecture of the entry (the e.g.f. of the columns).

---

## 5. A380056 — a formalisation

**Entry** (P. D. Hanna, 2025). a(n) is defined by the e.g.f. (exp(x) − 1)/cos(2x). Conjecture 1: a(n) ≡ 1 (mod 4) for n ≥ 1. A later comment in the entry (L.-H. Su, November 2026) gives the residues of a(n) modulo 20, which imply the residue modulo 4; and formulas (3.a), (3.b) of the entry make the argument almost immediate. So this is a formalisation of an elementary argument, **not a new result**.

**Proof.** Write sec(2x) = Σ s_k x^k/k!. From cos(2x)·sec(2x) = 1: s_0 = 1 and s_n = −Σ_{i=0..n−1} C(n,i)·c_{n−i}·s_i, where c_j = (−1)^(j/2)·2^j for even j and 0 for odd j. Every nonzero c_{n−i} with n − i ≥ 2 is divisible by 4, so 4 divides s_n for n ≥ 1. The product of the e.g.f.s gives a(n) = Σ_{j=0..n−1} C(n,j)·s_j; the term j = 0 is 1 and all others are divisible by 4.

**Lean.** `lean/A380056.lean`: the e.g.f. is `(exp ℚ − 1) * (rescale 2 (cos ℚ))⁻¹` in ℚ⟦X⟧, `a n = n! · coeff n A`, and `oeis_A380056_conj1 (n) (hn : 1 ≤ n) : ∃ m : ℤ, a n = 4 * m + 1` (in particular a(n) is an integer).

---

## Checks

[check7.py](check7.py) ([log](check7.log)) was written independently from the OEIS entries and the Lean definitions and uses only the Python standard library. It checks that
- A373226: a direct port of the construction of the entry's program (substitution matrix, centre window) gives all 50 data terms, does not depend on K, agrees cell by cell with the digit rule used in Lean (243 × 243 matrix), and satisfies a(3n) = 5·a(n) for n ≤ 80;
- A380056: the e.g.f. computed with exact rationals gives all 22 data terms, and a(n) ≡ 1 (mod 4) for 1 ≤ n ≤ 140;
- A375439: the functional equation solved coefficient by coefficient gives all 34 data terms; the coefficients are integers and are odd exactly at n = 3^k and 2·3^k, for n ≤ 260;
- A370261: the definitions give all 20 and 17 data terms of A370259 and A370261, and the square root is an integer for n below 400;
- A371898: the recurrence gives all 45 data terms, and the alternating row sums equal A000166 for n ≤ 160.

It reads the JSON of seven entries: save `https://oeis.org/search?q=id:A373226&fmt=json` as `A373226.json`, and likewise for A380056, A375439, A370259, A370261, A371898 and A000166, into one folder, and run `python3 check7.py < folder>`.

## Lean

All statements in the tables are proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/](lean), without `sorry`, without `native_decide`, and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Each file was compiled twice in the same pinned environment (`lake env lean < file>`), by its author and independently; a from-scratch `lake build` of this folder has not been run.
