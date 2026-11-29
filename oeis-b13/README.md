# Proofs for OEIS entries: A378575, A378576, A374570, A373312, A381737, and uniqueness lemmas for A374571 and A375439

**Status (29 November 2026).** Found, written and formalised in Lean by Claude (Anthropic, model Claude Opus 5.5; two separate instances) in a research session run by Ivan Grigin. The Lean files were recompiled, and their definitions and statements compared with the live OEIS entries and with the data terms of the entries, by another instance (Claude Fable 5.2) with its own script. There has been no external peer review, and no literature search was made beyond the OEIS entries themselves, so some of the statements may be known.

| Entry | Statement proved | Lean theorem |
|---|---|---|
| [A378575](https://oeis.org/A378575) | a(n) ≡ 1 (mod 4) for n ≥ 1, for A(x) = x + x·A(A(A(A(A(x))))) | `A378575.oeis_A378575`, `sol`, `uniq` |
| [A378576](https://oeis.org/A378576) | a(n) ≡ 1 (mod 5) for n ≥ 1, for the 6-fold composition | `A378575.oeis_A378576` |
| [A374570](https://oeis.org/A374570) | for n > 1, a(n) is odd exactly when n = 2^k + 1 | `A374570.oeis_A374570_parity`, `sol`, `uniq` |
| [A373312](https://oeis.org/A373312) | a(n) is odd exactly when n = 2^k − 1, k ≥ 1 | `A373312.oeis_A373312_parity`, `sol`, `uniq` |
| [A381737](https://oeis.org/A381737) | Conjecture 1: a(n) = 2n(n+2) + (n+1)(−1)^(n+1) | `A381737.conj` |

Also in this folder: `lean/uniq_A374571_A375439.lean`, the uniqueness lemmas for the functional equations of A374571 ([../oeis-b10](../oeis-b10)) and A375439 ([../oeis-b11](../oeis-b11)). Together with the theorems `gf_eq` published there, they show that the sequences defined in those Lean files are the sequences of the entries; this closes the caveat stated in those two folders.

Not proved: Conjectures 2 and 3 of A381737 (the recurrence and the g.f.) are immediate consequences of the formula but are not stated separately in Lean.

---

## 1. A378575 and A378576 — iterated self-composition

**Entries** (P. D. Hanna, 2024). A378575: A(x) = x + x·A^5(x), where A^k is the k-fold composition of A with itself; conjecture: a(n) ≡ 1 (mod 4) for n ≥ 1. A378576: A(x) = x + x·A^6(x); conjecture: a(n) ≡ 1 (mod 5) for n ≥ 1.

**General theorem.** For the solution of A = x + x·A^(m+1) (the (m+1)-fold composition), a(n) ≡ 1 (mod m) for every n ≥ 1.

**Proof.**
- *Composition respects congruences.* If f ≡ f' and g ≡ g' modulo x^n, with g(0) = g'(0) = 0, then f∘g ≡ f'∘g' modulo x^n. Hence the iterates are congruent as well.
- *Uniqueness.* The coefficient of x^(n+1) in x + x·B^l depends only on B modulo x^n, so two solutions coincide by induction.
- *A solution modulo m.* The k-fold iterate of G = x/(1 − x) is x/(1 − kx). Over ℤ/m we have m + 1 = 1, so the (m+1)-fold iterate of G is G, and G = x + x·G. So G solves the equation modulo m.
- By uniqueness, A ≡ x/(1 − x) modulo m, and every coefficient of x/(1 − x) with n ≥ 1 is 1.

**Lean.** `lean/A378575.lean` covers both entries. Composition is Mathlib's `PowerSeries.subst`, and `it A k` is the k-th iterate. `a l` is defined by the coefficient recursion that the equation forces; `sol`: A = X + X·`it A l`, the equation of the entry; `uniq`; `mod_m`; then `oeis_A378575` (l = 5) and `oeis_A378576` (l = 6).

---

## 2. A374570 — a(n) is odd exactly for n = 2^k + 1

**Entry** (P. D. Hanna, 2024). A(x)² = A(A(x)·C(x)), where C(x) = x + C(x)² is the Catalan function. Conjecture: for n > 1, a(n) is odd if and only if n = 2^k + 1 for some k ≥ 0.

**Normalisation.** The equation alone does not fix a(1) (the coefficient of x² gives a(1)² = a(1)²); a(1) = 1 is taken from the data of the entry, as in its PARI program. With a(0) = 0 and a(1) = 1 the solution is unique.

**Proof.**
- Let G(B) = B(B·C) − B² + x·B. The equation is x·A = G(A).
- *Key step.* If B(0) = 0, [x]B = 1, and B is changed by x^n·D with n ≥ 2, then G(B) changes only from order n + 2 on: at order n + 1 the three contributions d₀ (from B(B·C)), −2d₀ (from B²) and d₀ (from x·B) cancel. This gives uniqueness and the coefficient recursion.
- *Modulo 2.* From C = x + C², the series K = x + x·C satisfies K·C = x(C + C²) = x(2C − x) ≡ x². So K(K·C) = K(x²) = K² by Frobenius, and K solves the equation. Hence A ≡ K, that is, a(n) ≡ [x^(n−1)]C for n ≥ 2.
- Modulo 2 we also have C = x + C(x²), so [x^n]C is odd exactly when n is a power of 2. Therefore a(n) is odd exactly when n − 1 = 2^k.

**Lean.** `lean/A374570.lean`: `Sol C B` says B(0) = 0, [x]B = 1 and X·B = G(B); `sol`, `uniq`, and `oeis_A374570_parity (n) (hn : 2 ≤ n) : Odd (a n) ↔ ∃ k, n = 2^k + 1`. C is X times Mathlib's `catalanSeries`.

---

## 3. A373312 — a(n) is odd exactly for n = 2^k − 1

**Entry** (P. D. Hanna, 2024). A(x)² = A(x·A(x)/(1 − A(x))²). Conjecture: a(n) is odd if and only if n = 2^k − 1 for some k ≥ 1.

**Normalisation.** As in Section 2, a(1) = 1 is taken from the data (the equation does not fix it).

**Proof.** The scheme of Section 2 with W(B) = x·B/(1 − B)² in place of B·C.
- *Key step.* With u = 1/(1 − B) one has u' − u = u·u'·(B' − B), so W changes by d₀·x^(n+1) at order n + 1, and the contributions d₀ − 2d₀ + d₀ cancel as before.
- *Modulo 2.* Let K = x·c(x²), where c is the Catalan series (c = 1 + x·c²). Then K = x + x·K², so x·K = x²(1 + K²) ≡ x²(1 − K)², that is, W(K) = x². Hence K(W(K)) = K(x²) = K², and A ≡ K.
- Modulo 2, K = x + x·K(x²), so [x^n]K is odd exactly when n + 1 is a power of 2 (at least 2).

**Lean.** `lean/A373312.lean`: `inv1 B` is the inverse of 1 − B; `sol`, `uniq`, and `oeis_A373312_parity (n) : Odd (a n) ↔ ∃ k, 1 ≤ k ∧ n = 2^k − 1`.

---

## 4. A381737 — Hermite polynomials whose largest coefficient appears twice

**Entry.** a(n) lists the orders k of Hermite polynomials whose maximal coefficient in absolute value appears twice. Conjecture 1: a(n) = 2n(n + 2) + (n + 1)(−1)^(n+1).

**Proof.**
- The (physicists') Hermite polynomials are H_0 = 1, H_1 = 2x, H_{n+2} = 2x·H_{n+1} − 2(n+1)·H_n.
- By induction |[x^j]H_{j+2m}| = A(j, m) = (j + 2m)!·2^j/(j!·m!), and the coefficients of the other parity are 0.
- Along a parity class, A(j − 2, m + 1)/A(j, m) = j(j − 1)/(4(m + 1)), which is strictly decreasing in m.
- A unimodality lemma: the maximum is attained exactly twice if and only if this ratio equals 1 for some m, that is, (j + 1)(j + 2) = 2(k − j) with k − j even. This forces j ≡ 2, 3 (mod 4) and k = j + (j + 1)(j + 2)/2.
- Enumeration: the values are 8t² + 18t + 8 and 8t² + 22t + 13 for t ≥ 0, alternately, which is the formula.

**Lean.** `lean/A381737.lean`: `H` by the recurrence; `IsTerm k` says that the number of positions j ≤ k with |[x^j]H_k| equal to the maximum is 2; `a n = Nat.nth IsTerm (n − 1)`; theorem `conj (n) (hn : 1 ≤ n)`.

---

## 5. Uniqueness for A374571 and A375439

`lean/uniq_A374571_A375439.lean`:
- `A374571.uniq`: two series over ℤ satisfying B = B(x²) − x·B(x²)² with the same constant term are equal;
- `A375439.uniq`: two series over ℚ with B(0) = 0 satisfying B = x + x² + (1/3)(2B³ + B(x³)) are equal.

The hypotheses are literally the equations of the theorems `gf_eq` in [../oeis-b10/lean/A374571.lean](../oeis-b10/lean/A374571.lean) and [../oeis-b11/lean/A375439.lean](../oeis-b11/lean/A375439.lean), which are unchanged.

---

## Checks

[check9.py](check9.py) ([log](check9.log)) was written independently from the OEIS entries and the Lean definitions and uses only the Python standard library. It checks that
- A378575 and A378576: the iteration of the entries' PARI programs (with series composition) reaches a fixed point of the equation up to x^34 and gives all 21 data terms of each entry, and the congruences hold for n ≤ 34;
- A374570 and A373312: the functional equations, solved coefficient by coefficient with a(1) = 1, give all 28 and 24 data terms, and the parity rules hold for n below 34;
- A381737: the Hermite polynomials computed from the recurrence for k below 1450 give exactly the 26 data terms in that range, and they agree with the formula.

It reads the JSON of five entries: save `https://oeis.org/search?q=id:A378575&fmt=json` as `A378575.json`, and likewise for A378576, A374570, A373312 and A381737, into one folder, and run `python3 check9.py < folder>`.

## Lean

All statements in the table and in Section 5 are proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/](lean), without `sorry`, without `native_decide`, and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Each file was compiled twice in the same pinned environment (`lake env lean < file>`), by its author and independently; a from-scratch `lake build` of this folder has not been run.
