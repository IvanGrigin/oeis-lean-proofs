# Proofs for OEIS entries: A377100, A382437, and a formalisation (A381005–A381007)

**Status (29 November 2026).** Found, written and formalised in Lean by Claude (Anthropic, model Claude Opus 5.5; two separate instances) in a research session run by Ivan Grigin. The Lean files were recompiled, and their definitions and statements compared with the live OEIS entries and with the data terms of the entries, by another instance (Claude Fable 5.2) with its own script. There has been no external peer review, and no literature search was made beyond the OEIS entries themselves, so some of the statements may be known.

| Entry | Statement proved | Lean theorem |
|---|---|---|
| [A377100](https://oeis.org/A377100) | a(n) ≡ 1 (mod 3) for n ≥ 1 | `A377100.oeis_A377100_mod3`, `gf_eq`, `uniq` |
| [A382437](https://oeis.org/A382437) | a(n) = Sum_{k=1..2^n} 2^n·2^k·binomial(2^n + k − 1, 2k − 1)/k | `A382437.conj` |

A formalisation of a proof that is already in the entries (**not a new result**):

| Entry | Statement | Lean theorem |
|---|---|---|
| [A381005](https://oeis.org/A381005), [A381006](https://oeis.org/A381006), [A381007](https://oeis.org/A381007) | the Pythagorean triangles are primitive (proved in the entries by Chai Wah Wu) | `A381005.primitive` |

---

## 1. A377100 — a(n) ≡ 1 (mod 3)

**Entry** (P. D. Hanna, 2024). The g.f. A(x) = Σ_{n≥1} a(n)x^n satisfies A(x) = A(x³)/A(x²) + A(x)². Conjecture: a(n) ≡ 1 (mod 3) for n ≥ 1 (verified in the entry for 2305 terms).

**Proof.**
- Since A(x²) is not a zero divisor, the equation is E(A) = 0 with E(B) = B·B(x²) − B(x³) − B²·B(x²).
- **Uniqueness.** Over any commutative ring, a series B with B(0) = 0, [x]B = 1 and E(B) = 0 is unique: writing B = x·C, the coefficient of x^(n+2) in E(B + x^n·D) is that of E(B) plus D(0)·C(0), so the coefficients are determined one after another.
- **A solution modulo 3.** G = x/(1 − x) satisfies E(G) = 0 over ℤ/3: with u = 1 − x one has u³ = 1 − x³ and u·(1 + x) = 1 − x².
- By uniqueness over ℤ/3, A ≡ x/(1 − x), that is, every coefficient a(n), n ≥ 1, is ≡ 1 (mod 3).

**Lean.** `lean/A377100.lean`. The integer sequence `a` is defined by the coefficient recursion that the equation forces; `E_A` proves E(A) = 0; `gf_eq` restates it in the form of the entry: there is a series Y with Y·A(x²) = A(x³) and A = Y + A² (the quotient in the entry is this Y); `uniq` is the uniqueness lemma, over any commutative ring; `oeis_A377100_mod3` is the conjecture.

---

## 2. A382437 — a closed binomial sum

**Entry.** a(0) = 2, a(n) = a(n−1)² + 4·a(n−1). Conjecture: a(n) = Sum_{k=1..2^n} (2^n · 2^k · binomial(2^n + k − 1, 2k − 1) / k).

**Proof.**
- a(n) + 2 satisfies b ↦ b² − 2 with start 4 = 2·T_1(2), so a(n) = 2·T_{2^n}(2) − 2, where T is the Chebyshev polynomial of the first kind (2·T_{2m} = (2·T_m)² − 2).
- Let b_m = Σ_k binomial(m + k, 2k)·2^k (a Morgan-Voyce number). Then b_{m+2} = 4·b_{m+1} − b_m (Pascal's rule twice) and b_{m+1} + b_m = 2·T_{m+1}(2).
- (M/k)·binomial(M + k − 1, 2k − 1) = binomial(M + k, 2k) + binomial(M + k − 1, 2k). Hence the sum of the entry with 2^n replaced by any M ≥ 1 equals b_M + b_{M−1} − 2 = 2·T_M(2) − 2.

So the conjectured formula is the case M = 2^n of an identity valid for every M.

**Lean.** `lean/A382437.lean`, theorem `conj`, stated over ℚ with the division by k as in the entry.

---

## 3. A381005, A381006, A381007 — a formalisation

**Entries.** For n ≥ 1 let a = 2^(4n) + 2^(2n+1), b = 2^(4n) − 2^(4n−2) − 2^(2n) − 1, c = 2^(4n) + 2^(4n−2) + 2^(2n) + 1. The three entries list b, a and c. Each records the conjecture that these Pythagorean triangles are primitive, followed by its proof (Chai Wah Wu, 2025): Euclid's formula with x = 2^(2n) and y = 2^(2n−1) + 1, which are coprime and of opposite parity.

**Lean.** `lean/A381005.lean`: `euclid` (the three formulas are 2xy, x² − y², x² + y²) and `primitive`: b² + a² = c² and gcd(b, a) = 1 for n ≥ 1. This only formalises the argument of the entries.

---

## Checks

[check8.py](check8.py) ([log](check8.log)) was written independently from the OEIS entries and the Lean definitions and uses only the Python standard library. It checks that
- A377100: the functional equation, solved coefficient by coefficient as in the PARI program of the entry, gives all 32 data terms, and a(n) ≡ 1 (mod 3) for 1 ≤ n ≤ 330;
- A382437: the recurrence gives all 8 data terms and equals the conjectured sum for n ≤ 10; the sum with a general upper limit M equals 2·T_M(2) − 2 for M below 400;
- A381005–A381007: the formulas give all 19, 18 and 18 data terms, and the triangles are Pythagorean and primitive for n below 3000.

It reads the JSON of five entries: save `https://oeis.org/search?q=id:A377100&fmt=json` as `A377100.json`, and likewise for A382437, A381005, A381006 and A381007, into one folder, and run `python3 check8.py < folder>`.

## Lean

All statements in the tables are proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/](lean), without `sorry`, without `native_decide`, and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Each file was compiled twice in the same pinned environment (`lake env lean < file>`), by its author and independently; a from-scratch `lake build` of this folder has not been run.
