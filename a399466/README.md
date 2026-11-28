# A399466: T(n, A005942(n)) + n - 1 = A004759(n-2) for all n >= 3

**Status (28 November 2026).** The proof was found and written by a Claude Opus 5.5 instance (Anthropic) in a research session run by Ivan Grigin, and formalised in Lean by another Claude Opus 5.5 instance; the Lean file was recompiled and its statements compared with the OEIS entries by Claude Fable 5.2. The text below proves the formula for all n >= 3 assuming one statement from the literature, the factor complexity of the Thue–Morse word. The Lean file does not assume it: it proves the complexity theorem as well, so the formula is formally verified without any imported statement (see [Lean](#lean)). There has been no external peer review. [OEIS A399466](https://oeis.org/A399466)

Sources: OEIS A399466 (#15, R. Sigrist), A004759, A005942, A010060.

## Setting

t = t[0] t[1] ... = 0110100110010110... is the Thue–Morse word (A010060, offset 0), the fixed point of
μ: 0 -> 01, 1 -> 10. Overline denotes exchanging 0 and 1. For a >= 0 put h = 2^a, X = μ^a(0); then
μ^a(1) = X̄, and since t = μ^a(t), the prefix of t of length 8h is μ^a(01101001) =
X X̄ X̄ X X̄ X X X̄ (blocks 0..7 of length h). For a >= 1, X = Y Ȳ with Y = μ^{a-1}(0) of length h/2.

p(n) denotes the number of distinct factors of length n of t, and A005942(n) = p(n) (the definition of
A399466 makes row n have p(n) entries).

**Imported statement (complexity of t).** p(0..4) = 1, 2, 4, 6, 10 and for n >= 2:
p(2n) = p(n) + p(n+1), p(2n+1) = 2 p(n+1).
The factor complexity of t was determined by S. Brlek, *Enumeration of factors in the Thue–Morse word*,
Discrete Appl. Math. 24 (1989) 83–96, and by A. de Luca, S. Varricchio, *Some combinatorial properties of
the Thue–Morse sequence and a problem in semigroups*, Theoret. Comput. Sci. 63 (1989) 333–348.
**Caveat:** I use the formulation recorded in the name of OEIS A005942, which cites both papers. I did not
check it against the papers themselves. The one accessible secondary statement I read (J. M. Campbell,
J. Currie, N. Rampersad, arXiv:2509.16034, p. 4) gives the same recursion but says "for n >= 1", which
fails at n = 3; so its range is imprecise. I did not re-derive the statement. `verify.py` checks it
against brute-force factor counts for n <= 81. Only the inequality p(n) >= C(n) of Lemma 2 is actually
needed (the reverse inequality follows from Lemma 1).

**Consequence (proved here).** For n >= 3 let h = 2^r be the power of 2 with h < n <= 2h (h >= 2).
Then d(n) := p(n+1) - p(n) = 4 if n <= 3h/2, and d(n) = 2 if n > 3h/2.
*Proof.* From the recurrence, for n >= 2: d(2n) = 2p(n+1) - p(n) - p(n+1) = d(n) and
d(2n+1) = p(n+1) + p(n+2) - 2p(n+1) = d(n+1). Base: d(3) = 4 (h = 2, 3 <= 3) and d(4) = 2 (4 > 3).
For m >= 5 in (2h, 4h], write m = 2n or m = 2n+1 with n >= 2; then n, respectively n+1, lies in (h, 2h], and
it is <= 3h/2 iff m <= 3h. (For m = 2n: 2n <= 3h iff n <= 3h/2. For m = 2n+1: m <= 3h iff
n+1 <= (3h+1)/2 iff n+1 <= 3h/2, as 3h/2 is an integer.) Induction on m. ∎

## Reduction to first-occurrence ends

For e >= 0 let L(e) be the largest ℓ such that the suffix of length ℓ of t[0..e] also occurs in t ending
at a position e' < e. As in A399022 (shorter suffixes of a repeated suffix also repeat), for e >= n-1
the factor t[e-n+1..e] occurs for the first time ending at e iff L(e) < n, so

> row n of A399466 = {e - n + 1 : e >= n-1, L(e) < n},  p(n) = #{e >= n-1 : L(e) < n}.

## Lower bound for L

Define g(e) = L(e) for e < 8, where by direct inspection of t[0..7] = 01101001,
(L(0), ..., L(7)) = (0, 0, 1, 1, 2, 2, 1, 2). For e >= 8 let h = 2^a (a >= 1) with 4h <= e < 8h and

| e in | c | g(e) = e - c + 1 takes | earlier copy starts at |
|---|---|---|---|
| [4h, 5h) | 3h | h+1, ..., 2h | 0 |
| [5h, 6h) | 4h | h+1, ..., 2h | 2h |
| [6h, 13h/2) | 5h | h+1, ..., 3h/2 | 3h/2 |
| [13h/2, 7h) | 11h/2 | h+1, ..., 3h/2 | h |
| [7h, 8h) | 6h | h+1, ..., 2h | 0 |

**Lemma 1.** L(e) >= g(e) for all e >= 0.
*Proof.* For e < 8 by definition. For e >= 8 we show that t[c..e] occurs at the start listed, which is
< c, so it ends before e. Using the block decomposition X X̄ X̄ X X̄ X X X̄ and X = YȲ, X̄ = ȲY:
* c = 3h: t[3h, 5h) = X X̄ = t[0, 2h).
* c = 4h: t[4h, 6h) = X̄ X = t[2h, 4h).
* c = 5h: t[5h, 13h/2) = X Y = Y Ȳ Y; and t[3h/2, 3h) = (second half of X̄) X̄ = Y · Ȳ Y.
* c = 11h/2: t[11h/2, 7h) = Ȳ X = Ȳ Y Ȳ; and t[h, 5h/2) = X̄ · Ȳ = Ȳ Y Ȳ.
* c = 6h: t[6h, 8h) = X X̄ = t[0, 2h).
In each row t[c..e] is a prefix of the displayed word, which has length at least e - c + 1. ∎

## Counting

**Lemma 2.** For n >= 3, #{e >= n-1 : g(e) < n} = p(n).
*Proof.* Let mult(v) = #{e : g(e) = v}. From e < 8: mult(0) = 2, mult(1) = 3, mult(2) = 3. For
h = 2^a >= 2 the values on [4h, 8h) lie in [h+1, 2h] and, by the table, each v ∈ [h+1, 3h/2] is taken 5
times and each v ∈ (3h/2, 2h] 3 times. The ranges for different h are disjoint and cover all v >= 3, so
mult(v) is finite. Since g(e) <= e (c >= 1 in every row of the table, and L(e) <= e), all n-1 values
e < n-1 have g(e) < n. So C(n) := #{e >= n-1 : g(e) < n} = Σ_{v< n} mult(v) - (n-1). Then C(3) = 8 - 2 = 6
= p(3), and C(n+1) - C(n) = mult(n) - 1, which is 4 for n ∈ (h, 3h/2] and 2 for n ∈ (3h/2, 2h]; this is
d(n) by the Consequence. Hence C(n) = p(n) for all n >= 3. ∎

**Corollary.** For n >= 3, row n of A399466 = {e - n + 1 : e >= n-1, g(e) < n}.
*Proof.* By Lemma 1 the set {e >= n-1 : L(e) < n} is contained in {e >= n-1 : g(e) < n}; both have p(n)
elements (the reduction and Lemma 2). So they are equal. ∎

## Theorem. For n >= 3, T(n, p(n)) + n - 1 = A004759(n-2) = n - 2 + 6·2^floor(log2(n-2)).

*Proof.* T(n, p(n)), the last entry of row n, is E - n + 1 with E = max{e >= n-1 : g(e) < n}, so
T(n,p(n)) + n - 1 = E. A004759 (offset 1) lists increasingly the numbers whose binary expansion starts
with 111. For 2^m <= k < 2^{m+1}, the terms below 7·2^m are those with fewer bits: 1 + 2 + ... + 2^{m-1}
= 2^m - 1 of them. The terms with m+3 bits are 7·2^m, 7·2^m + 1, ..., 7·2^m + 2^m - 1 in order. So
A004759(k) = 7·2^m + (k - 2^m) = k + 6·2^floor(log2 k).

n = 3: values g(e) <= 2 occur only for e < 8 (all other values are >= 3), and g(7) = 2, so E = 7 =
A004759(1).

n >= 4: let H = 2^a with H <= n-2 < 2H (a >= 1). All e >= 8H have g(e) >= 2H+1 >= n. On [7H, 8H),
g(e) = e - 6H + 1 < n iff e <= n + 6H - 2, and n + 6H - 2 lies in [7H, 8H) because H+2 <= n <= 2H+1.
So E = n + 6H - 2 = A004759(n-2). ∎

## What is imported and what is proved

* Imported: the complexity recurrence attributed to Brlek / de Luca–Varricchio, in the form recorded in
  OEIS A005942 and not checked against the original papers (used only in the Consequence and Lemma 2).
* Proved here: the reduction, Lemma 1 (explicit occurrences), the counting identity, the exact rows and
  the formula for all n >= 3.

## Checks ([verify.py](verify.py), [run.log](run.log), about 40 s)

The script reads the b-file of the entry; download `b399466.txt` from https://oeis.org/A399466/b399466.txt into the same folder before running it.


The b-file splits exactly into rows n = 0..81 of lengths p(n), and these agree with brute-force first
occurrences. The five occurrences of Lemma 1 are checked for h = 2..256, L = g for e < 4096, the counting
identity and the {4,2} pattern for n <= 4096, the row formula and the theorem against the b-file for
3 <= n <= 81, and the maximum formula for n <= 4096. These checks support the proof; they are not part of
it.

## Lean

The formula is proved in full in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/A399466.lean](lean/A399466.lean), without `sorry` and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The definitions follow the entries:

- the Thue–Morse word (A010060) by A_0 = 0, A_{k+1} = A_k followed by its complement; `FirstOcc n i` says that the subword of length n at offset i does not occur at an earlier offset, and T(n, k) = `Nat.nth (FirstOcc n) (k - 1)`;
- `A005942` by the recurrence that is its name in the OEIS, with the initial terms 1, 2, 4, 6;
- `A004759 k = Nat.nth starts111 (k - 1)`, the k-th number whose binary expansion starts with 111.

```lean
theorem tm_complexity (n : ℕ) (hn : 3 ≤ n) : (Set.range (fac n)).ncard = A005942 n

theorem oeis_A399466_full (n : ℕ) (hn : 3 ≤ n) :
    Nat.nth (FirstOcc n) (A005942 n - 1) + n - 1 = A004759 (n - 2)
```

`tm_complexity` is the theorem of Brlek and of de Luca and Varricchio for n ≥ 3, proved in the file: the upper bound from Lemmas 1 and 2 of the text, the lower bound by exhibiting explicit right special subwords of each length. So the statement imported in the text is not an assumption of the formal proof. The file also keeps the earlier conditional forms (`oeis_A399466_of_lower`, `oeis_A399466`).

The file was compiled twice in the same pinned environment (`lake env lean A399466.lean`), by its author and independently; a from-scratch `lake build` of this folder has not been run. The comments in the file cite `PROOF.md`; this is the text above.
