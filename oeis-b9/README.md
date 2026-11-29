# Proofs for OEIS entries: A394431, A394694 (second conjecture), A387098, A391566/A391346

**Status (29 November 2026).** Found, written and formalised in Lean by Claude (Anthropic, model Claude Opus 5.5) in a research session run by Ivan Grigin. The Lean files were recompiled, and their definitions and statements compared with the live OEIS entries and with the data terms of the entries, by another instance (Claude Fable 5.2) with its own script. There has been no external peer review, and no literature search was made beyond the OEIS entries themselves, so some of the statements may be known. All four arguments are short and elementary.

| Entry | Statement proved | Lean theorem |
|---|---|---|
| [A394431](https://oeis.org/A394431) | a(n) = ceiling((n+1)/2) for n > 8 | `A394431.a_eq` |
| [A394694](https://oeis.org/A394694) | the second conjecture of the entry, a(n) + A033831(n−1) = A000005(n−1) for n ≥ 2, and the comment that n occurs A033831(n−1) times in the triangle A209297 | `A394694b.conj2`, `A394694b.occ_eq` |
| [A387098](https://oeis.org/A387098) | T(n,k) = 0 for n smaller than 4k, except T(1,1) = 1 | `A387098.T_zero` |
| [A391566](https://oeis.org/A391566), [A391346](https://oeis.org/A391346) | A391566(n) = 5·A391346(n) | `A391566.conj` |

---

## 1. A394431 — the smallest base with the largest digit sum

**Entry.** a(n) is the smallest base b, 1 smaller than b smaller than n, for which the sum of the digits of n in base b is the largest; a(1) = a(2) = 1. Conjecture (S. A. Irvine): a(n) = ceiling((n+1)/2) for n > 8.

**Proof.** Write s_b(n) for the digit sum.
- For b between n/2 and n (exclusive) the digits of n are (1, n−b), so s_b(n) = n − b + 1. The largest value is attained at b₀ = floor(n/2) + 1 and equals ceiling(n/2).
- For 2 ≤ b ≤ n/2 write n = qb + r. Then s_b(n) = r + s_b(q) ≤ r + q.
  - If b ≥ 4, or b = 3 and n ≥ 9 (so q ≥ 3), then 2(q + r) is smaller than n.
  - If b = 2, then s_2(q) ≤ q − 1, because q ≥ 2.
- In all these cases s_b(n) is smaller than ceiling(n/2). So the maximum is attained only at b₀ = floor((n+2)/2) = ceiling((n+1)/2).

**Lean.** `lean/A394431.lean`, theorem `a_eq (n) (hn : 8 < n) : a n = (n + 2) / 2`. The definition is the least element of the set of bases in the open interval (1, n) whose digit sum equals the supremum.

---

## 2. A394694 — the second conjecture and the comment on A209297

**Entry.** a(n) is the number of occurrences of n in the triangle A081493, T(i,j) = i + (i−1)(j−1), 1 ≤ j ≤ i. The first conjecture of the entry is proved in [../oeis-b8](../oeis-b8). The comments also say: "the number of occurrences of n in A209297 is A033831(n−1) for n >= 2" and "Also conjecturally: a(n) + A033831(n−1) = A000005(n−1) for n >= 2". Here A033831(m) is the number of divisors d of m with d ≥ 3 and m/d ≤ d − 2, and A209297 is the triangle T(n,k) = k·n + k − n, 1 ≤ k ≤ n.

**Proof.** Put m = n − 1.
- The divisors d of m with d ≥ 3 and m/d ≤ d − 2 are exactly the divisors j with j² larger than m + j. In [../oeis-b8](../oeis-b8) it is shown that a(n) counts the divisors j of m with j² ≤ m + j. So the conjecture is the partition of the divisors of m into these two classes.
- In A209297, T(r,k) = (k−1)(r+1) + 1 with 1 ≤ k ≤ r. The map (r, k) ↦ d = r + 1 is a bijection between the occurrences of n and the divisors d of n − 1 with d ≥ 3 and (n−1)/d ≤ d − 2.

**Lean.** `lean/A394694b.lean`: theorems `conj2` and `occ_eq`. The definition of `a` and the lemma `a_eq_div` are copied verbatim from [../oeis-b8/lean/A394694.lean](../oeis-b8/lean/A394694.lean), which is unchanged.

**Remark.** The entry A033831 contains a formula by M. Alekseyev (2023), a(n) = floor(A000005(n)/2) − [n is oblong], not marked as a conjecture. Together with the first conjecture of A394694 it implies the second one; here the second conjecture is proved directly from the definitions and that formula is not used.

---

## 3. A387098 — kings in every row and column

**Entry.** T(n,k) is the number of ways to place k non-attacking kings in each row and each column of an n × n board. Conjecture of the entry: T(n,k) = 0 for n smaller than 4k, except for T(1,1) = 1. (This is why the rows of the triangle stop at k = floor(n/4) + [n = 1].)

**Proof.**
- In two adjacent rows the occupied columns are 2k numbers in [0, n) that pairwise differ by at least 2. The map a ↦ floor(a/2) is injective on such a set, so 2·2k ≤ n + 1.
- If n = 4k − 1, the map a ↦ floor((a+1)/2) is injective on it as well, and both images are the whole interval [0, 2k). Comparing the sums gives Σ (a mod 2) = 0, so all occupied columns are even (counting from 0).
- Then column 1 is empty, which contradicts k ≥ 1. The case n = 1 (a single row) is treated separately.

**Lean.** `lean/A387098.lean`, theorem `T_zero` for 1 ≤ n, n smaller than 4k and (n, k) ≠ (1, 1). A placement is a set S of cells of [0,n)² with exactly k cells in every row and in every column and no two distinct cells at king distance ≤ 1 (`Valid`); `T n k` is the number of such sets. The packing lemma is `packing`.

---

## 4. A391566 and A391346 — Stern polynomials divisible by B(5,x)

**Entries.** The Stern polynomials are B(0) = 0, B(1) = 1, B(2n) = x·B(n), B(2n+1) = B(n) + B(n+1) (A125184). A391566 lists the numbers k such that B(k,x) is a multiple of B(5,x); A391346 lists the numbers k such that B(5k,x) is a multiple of B(5,x). Both entries give the formula A391566(n) = 5·A391346(n) marked "[Conjectured]".

**Proof.**
- B(5,x) = 2x + 1 is primitive, so by Gauss's lemma divisibility in ℚ[x] (the test of the PARI programs of the entries) is divisibility in ℤ[x].
- At x = 2 the recursion of the Stern polynomials is the recursion of the identity function, so B(k, 2) = k. If B(5) divides B(k), evaluating at 2 shows that 5 divides k.
- Hence A391566 = 5·A391346 as sets, and the n-th terms agree because k ↦ 5k is increasing. Both sets are infinite: B(5·2^j) = x^j·B(5).

**Lean.** `lean/A391566.lean`, theorem `conj (n) : A391566 n = 5 * A391346 n`, where the two sequences are `Nat.nth` of the predicates "k > 0 and B(5) divides B(k) in ℚ[x]" and "the same for 5k", with offset 1 as in the entries.

---

## Checks

[check5.py](check5.py) ([log](check5.log)) was written independently from the OEIS entries and the Lean definitions and uses only the Python standard library. It checks that
- the definition of A394431 reproduces all 71 data terms, and a(n) = ceiling((n+1)/2) for 8 below n below 2500;
- the definitions of A033831 and A209297 reproduce their data terms (105 and 69), and both statements of Section 2 hold for 2 ≤ n below 500;
- a direct row-by-row count of the king placements reproduces the data of A387098 for the rows n ≤ 9 (18 terms), and gives 0 for all 20 pairs with n smaller than 4k and k ≤ 3 other than (1, 1);
- the Stern polynomials computed from the recursion give exactly the 65 and 71 data terms of A391566 and A391346, B(k, 2) = k for k below 6000, and A391566(n) = 5·A391346(n) for all 318 members below 6000.

It reads the JSON of seven entries: save `https://oeis.org/search?q=id:A394431&fmt=json` as `A394431.json`, and likewise for A394694, A033831, A209297, A387098, A391566 and A391346, into one folder, and run `python3 check5.py < folder>`.

## Lean

All statements in the table are proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/](lean), without `sorry`, without `native_decide`, and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Each file was compiled twice in the same pinned environment (`lake env lean < file>`), by its author and independently; a from-scratch `lake build` of this folder has not been run.
