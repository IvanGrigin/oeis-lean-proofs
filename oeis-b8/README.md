# Proofs for OEIS entries: A395754, A395721, A394694, A395426

**Status (29 November 2026).** Found, written and formalised in Lean by Claude (Anthropic, model Claude Opus 5.5) in a research session run by Ivan Grigin. The Lean files were recompiled, and their definitions and statements compared with the live OEIS entries and with the data terms of the entries, by another instance (Claude Fable 5.2) with its own script. There has been no external peer review, and no literature search was made beyond the OEIS entries themselves, so some of the statements may be known. All three arguments are short and elementary.

| Entry | Statement proved | Lean theorem |
|---|---|---|
| [A395754](https://oeis.org/A395754) | a(n) = 0 when the n-th squarefree number A005117(n) is odd | `A395754.a_odd` |
| [A395721](https://oeis.org/A395721) | a(n) = −1 when A005117(n) is odd | `A395754.b_odd` |
| [A394694](https://oeis.org/A394694) | a(n) = d(n−1)/2 + e(n) for n ≥ 2, with e(n) = 1/2 if n−1 is a square, 1 if n−1 is pronic, 0 otherwise | `A394694.conj` |
| [A395426](https://oeis.org/A395426) | T(n,k) = 2^(nk) − 2^(n(k−1)) − 2^((n−1)k) + 2^((n−1)(k−1)) + 1 | `A395426.T_formula` |

The second conjecture in the comments of A394694 (a(n) + A033831(n−1) = A000005(n−1)) is not part of this folder; it was proved later the same day and is in [../oeis-b9](../oeis-b9).

---

## 1. A395754 and A395721 — odd squarefree m

**Entries.** Let m = A005117(n) be the n-th squarefree number and rad = A007947. A395754(n) is the number of k below m² such that rad(k) and rad(k+1) both divide m; A395721(n) is the largest such k, or −1 if there is none. Conjectures of the entries: for odd A005117(n), A395754(n) = 0 and A395721(n) = −1.

**Proof.** Of the two numbers k and k+1 one is even, its radical is even, and so it does not divide the odd number m. Hence there is no such k. This is the argument of A395896 in [../oeis-b6](../oeis-b6).

**Convention.** The count starts at k = 1, as in the examples and the data of the entries (a(1) = 0 in A395754).

**Lean.** `lean/A395754.lean`: `sqf n = Nat.nth Squarefree (n − 1)` is A005117(n); `S n` is the set of admissible k; `a n` its cardinality and `b n` its maximum or −1. Theorems `a_odd`, `b_odd`, with the hypothesis `Odd (sqf n)`.

---

## 2. A394694 — occurrences of n in the triangle i + (i−1)(j−1)

**Entry.** a(n) is the number of occurrences of n in the triangle A081493, T(i,j) = i + (i−1)(j−1) with 1 ≤ j ≤ i. The entry says: "Conjecturally: a(n) = A000005(n−1)/2 + e(n), where e(n) = 1/2 if n−1 is a perfect square, 1 if n−1 is pronic, and 0 otherwise."

**Proof.** Put N = n − 1 ≥ 1. Since i + (i−1)(j−1) = 1 + (i−1)j, the pairs (i, j) correspond to the divisors j of N with N/j + 1 ≥ j, that is, with j² ≤ N + j. Split the divisors of N into four classes: j² smaller than N; j² = N; N smaller than j² and j² ≤ N + j; j² larger than N + j. The map j ↦ N/j sends the first class bijectively onto the union of the last two. The second class has at most one element, and has one exactly when N is a square. The third class has at most one element, and has one exactly when N = (j−1)j is pronic. Counting gives 2a(n) = d(N) + [N is a square] + 2[N is pronic].

**Lean.** `lean/A394694.lean`, theorem `conj` (n ≥ 2), stated without fractions: `2 * a n = (n − 1).divisors.card + (1 if n − 1 is a square) + 2·(1 if n − 1 is pronic)`. The triangle is the one of A081493, with 1 ≤ j ≤ i.

**Second conjecture.** The comments of the entry contain a second conjecture, a(n) + A033831(n−1) = A000005(n−1), where A033831(n−1) is described there as the number of occurrences of n in A209297. Both statements are proved in [../oeis-b9](../oeis-b9) (file `A394694b.lean`).

---

## 3. A395426 — Braille patterns up to translation

**Entry.** T(n,k) is the number of distinct n × k Braille patterns (sets of dots in an n × k grid) up to translations, n ≥ k. The entry says: "It appears that `T(n,k) = 2^(n*k) - 2^(n*(k-1)) - 2^((n-1)*k) + 2^((n-1)*(k-1)) + 1`."

**Proof.** Translate each nonempty pattern so that its least row index and its least column index become 0. Two patterns are translates of each other exactly when these normal forms coincide. The normal forms are the empty pattern and the patterns meeting both row 0 and column 0. By inclusion–exclusion the number of the latter is 2^(nk) − 2^((n−1)k) − 2^(n(k−1)) + 2^((n−1)(k−1)).

**Lean.** `lean/A395426.lean`.
- The definition is literal: patterns are the subsets of G = [0,n) × [0,k) in ℤ², `Rel` says that one pattern is the image of the other under a translation by a vector of ℤ², and `T n k = Nat.card (Quot (Rel n k))`.
- Theorem `T_formula` holds for all n, k ≥ 1; the restriction n ≥ k of the triangle is not needed.

---

## Checks

[check4.py](check4.py) ([log](check4.log)) was written independently from the OEIS entries and the Lean definitions and uses only the Python standard library. It checks that
- the definitions of A395754 and A395721 reproduce all 87 and 69 data terms, and the set of admissible k is empty for every odd m in that range;
- the definition of A394694 reproduces all 105 data terms (and the formula of A081493 its 78 data terms), and the identity 2a(n) = d(n−1) + [square] + 2[pronic] holds for 2 ≤ n below 4000;
- the formula of A395426 gives all 26 data terms, and a brute-force count of the classes of subsets under translation (union–find, not the normal form of the proof) agrees with the formula for the 15 grids with n, k ≤ 4 and nk ≤ 12.

It reads the JSON of six entries: save `https://oeis.org/search?q=id:A395754&fmt=json` as `A395754.json`, and likewise for A395721, A005117, A394694, A081493 and A395426, into one folder, and run `python3 check4.py < folder>`.

## Lean

All statements in the table are proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/](lean), without `sorry`, without `native_decide`, and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Each file was compiled twice in the same pinned environment (`lake env lean < file>`), by its author and independently; a from-scratch `lake build` of this folder has not been run.
