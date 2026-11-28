# A399022: T(n,n) + n = A344953(n) for all n >= 1

**Status (28 November 2026).** The proof was found and written by a Claude Opus 5.5 instance (Anthropic) in a research session run by Ivan Grigin, and formalised in Lean by another Claude Opus 5.5 instance; the Lean file was recompiled and its statements compared with the OEIS entries by Claude Fable 5.2. Proved for all n >= 1. No result from the literature is used (the one classical fact needed, Beatty's theorem for φ, is proved below). There has been no external peer review. [OEIS A399022](https://oeis.org/A399022), [OEIS A344953](https://oeis.org/A344953)

Sources: OEIS A399022 (#20, R. Sigrist), A344953 (#8, C. Kimberling), A341258 (#21, C. Kimberling),
A003849. Fibonacci numbers: F_0 = 0, F_1 = 1, F_{m+1} = F_m + F_{m-1}. For n >= 1 let j(n) >= 2 be the
largest j with F_j <= n, so F_j <= n < F_{j+1}.

**Theorem.** For n >= 1, T(n,n) = F_{j+1} - 1 and A344953(n) = n + F_{j+1} - 1, where j = j(n).
In particular T(n,n) + n = A344953(n).

The two halves are independent: Part I is about A344953, Part II about the Fibonacci word.

## Part I. A344953(n) = n + F_{j(n)+1} - 1

**Definition (A341258).** s = A000201, s(i) = floor(iφ) (i >= 1), φ = (1+√5)/2, and t = A001950 is the
complement of s in the positive integers, listed increasingly.

**Lemma A0 (Beatty for φ).** t(i) = floor(iφ^2) = s(i) + i.
*Proof.* For N >= 0, #{i >= 1 : floor(iφ) <= N} = #{i : iφ < N+1} = floor((N+1)/φ), and likewise
#{i >= 1 : floor(iφ^2) <= N} = floor((N+1)/φ^2), since the quotients are irrational for N+1 >= 1. As
1/φ + 1/φ^2 = 1, the two irrational numbers sum to N+1, so their floors sum to N. Hence the combined
count of the two (strictly increasing) sequences up to N equals N for every N, so each positive integer
lies in exactly one of them. Thus {floor(iφ^2)} is the complement of s, listed increasingly, i.e. t(i) =
floor(iφ^2) = floor(iφ + i) = s(i) + i. ∎ w(1) = 0, w(2) = 1, and for n >= 3:
w(n) = 0 w(s'(n)) if n is in s, w(n) = 1 w(t'(n)) if n is in t, where s'(n) = #{i : s(i) <= n-1},
t'(n) = #{i : t(i) <= n-1}. Since s and t are strictly increasing, n = s(i) gives s'(n) = i-1, and
n = t(i) gives t'(n) = i-1. So for n >= 3, w(n) = x·w(i-1) with i-1 >= 1 (s(1) = 1, t(1) = 2 are the
base cases). A344953 lists, increasingly, the n with last letter of w(n) equal to 1.

Let Ω be that set. The last letter of w(n) for n >= 3 is the last letter of w(i-1). Hence
2 ∈ Ω, 1 ∉ Ω, and for every m >= 1: s(m+1) ∈ Ω ⟺ m ∈ Ω and t(m+1) ∈ Ω ⟺ m ∈ Ω.

**Blocks and gaps.** For k >= 1 let B_k = [F_{k+3}-1, F_{k+3}+F_k-2] (size F_k), and for k >= 0 let
G_k = [F_{k+3}+F_k-1, F_{k+4}-2] (size F_{k+1}). Then G_0 = {1}, B_1 = {2}, and
G_0, B_1, G_1, B_2, G_2, ... are consecutive intervals partitioning the positive integers
(the end of B_k plus 1 is the start of G_k; the end of G_k plus 1 is F_{k+4}-1, the start of B_{k+1}).
Let B = ∪_k B_k.

**Lemma A1.** For m >= 1: m ∈ B_k ⟹ s(m+1) ∈ B_{k+1} and t(m+1) ∈ B_{k+2};
m ∈ G_k ⟹ s(m+1) ∈ G_{k+1} and t(m+1) ∈ G_{k+2}.

*Proof.* Let ψ = (1-√5)/2 = -1/φ, so |ψ| < 0.62. From Binet's formula, F_m φ = F_{m+1} - ψ^m for
all m >= 0 (it holds for m = 0, 1 and both sides satisfy the Fibonacci recurrence). Note 1 + ψ^3 ∈ (0,1).
Four inequalities:

1. (k >= 1) s(F_{k+3}) = floor(F_{k+4} - ψ^{k+3}) >= F_{k+4} - 1.
2. (k >= 1) (F_{k+3}+F_k-1)φ = F_{k+4}+F_{k+1}-1 + (ψ - ψ^k(1+ψ^3)), using φ = 1 - ψ. The bracket is
   negative: for k = 1 it is -ψ^4 < 0; for k >= 2, |ψ^k(1+ψ^3)| <= ψ^2 < |ψ| and ψ < 0. So
   s(F_{k+3}+F_k-1) <= F_{k+4}+F_{k+1}-2.
3. (k >= 0) (F_{k+3}+F_k)φ = F_{k+4}+F_{k+1} - ψ^k(1+ψ^3) > F_{k+4}+F_{k+1} - 1, so
   s(F_{k+3}+F_k) >= F_{k+4}+F_{k+1}-1.
4. (k >= 0) (F_{k+4}-1)φ = F_{k+5} - ψ^{k+4} - φ < F_{k+5} - 1 (as |ψ^{k+4}| < 0.62 = φ - 1), so
   s(F_{k+4}-1) <= F_{k+5}-2.

s is increasing. If m ∈ B_k then m+1 ∈ [F_{k+3}, F_{k+3}+F_k-1], and by 1–2 s(m+1) ∈
[F_{k+4}-1, F_{k+4}+F_{k+1}-2] = B_{k+1}. If m ∈ G_k then m+1 ∈ [F_{k+3}+F_k, F_{k+4}-1], and by 3–4
s(m+1) ∈ [F_{k+4}+F_{k+1}-1, F_{k+5}-2] = G_{k+1}. For t(m+1) = s(m+1) + m + 1, add m+1 to the same
bounds: for m ∈ B_k, t(m+1) >= F_{k+4}-1+F_{k+3} = F_{k+5}-1 and t(m+1) <= F_{k+4}+F_{k+1}-2 +
F_{k+3}+F_k-1 = F_{k+5}+F_{k+2}-3, inside B_{k+2}; for m ∈ G_k, t(m+1) >= F_{k+4}+F_{k+1}-1 +
F_{k+3}+F_k = F_{k+5}+F_{k+2}-1 and t(m+1) <= F_{k+5}-2 + F_{k+4}-1 = F_{k+6}-3, inside G_{k+2}. ∎

**Lemma A2.** Ω = B.

*Proof.* Strong induction on n. n = 1 ∈ G_0, 1 ∉ Ω; n = 2 ∈ B_1, 2 ∈ Ω. For n >= 3 write
n = s(m+1) or n = t(m+1) with 1 <= m < n. Since blocks and gaps partition the positive integers,
Lemma A1 gives n ∈ B ⟺ m ∈ B ⟺ m ∈ Ω (induction) ⟺ n ∈ Ω. ∎

**Corollary.** B_k has F_k elements and B_1, ..., B_{k-1} have F_1+...+F_{k-1} = F_{k+1}-1 elements.
So the n-th element of Ω with F_{k+1} <= n <= F_{k+2}-1 is F_{k+3}-2 + (n - F_{k+1} + 1) =
n + F_{k+2} - 1. With j = k+1 this is A344953(n) = n + F_{j+1} - 1 for F_j <= n < F_{j+1}. ∎

(The complement of Ω is the union of the gaps, i.e. A133512, as the A133512 comment states.)

## Part II. T(n,n) = F_{j(n)+1} - 1

Let f = f[0] f[1] ... = 0100101001001... be the Fibonacci word, the fixed point of 0 -> 01, 1 -> 0
(A003849, offset 0). Let s_k be its prefix of length F_k (k >= 2): s_2 = 0, s_3 = 01, and
s_{k+1} = s_k s_{k-1} for k >= 3 (because s_k = σ^{k-2}(0) and σ^k(0) = σ^{k-1}(0)σ^{k-1}(1) =
σ^{k-1}(0)σ^{k-2}(0)).

**Reduction to first-occurrence ends.** For e >= 0 let L(e) be the largest ℓ such that the suffix of
length ℓ of f[0..e] also occurs in f ending at some position e' < e. If a suffix of length ℓ occurs
earlier, so do the shorter ones. So for e >= n-1, the factor f[e-n+1..e] occurs for the first time
ending at e iff L(e) < n. Distinct factors of length n correspond to their first-occurrence ends. Hence

> row n of A399022 = {e - n + 1 : e >= n-1, L(e) < n},  and  p(n) = #{e >= n-1 : L(e) < n},

where p(n) is the number of distinct factors of length n.

**Lemma B1 (near-commutation).** For k >= 3, s_k s_{k-1} and s_{k-1} s_k have the same prefix of
length F_{k+1} - 2. *Proof.* k = 3: 010 and 001 share "0". Step: s_{k+1}s_k = s_k (s_{k-1}s_k) and
s_k s_{k+1} = s_k (s_k s_{k-1}); apply the hypothesis after the common prefix s_k. ∎

**Lemma B2 (period).** For k >= 3, the prefix of f of length F_{k+2} - 2 has period F_k.
*Proof.* s_{k+2} = s_{k+1}s_k = s_k (s_{k-1}s_k), whose prefix of length F_{k+2}-2 equals, by B1, that
of s_k s_k s_{k-1}. The latter is a prefix of s_k s_k s_k because s_{k-1} is a prefix of s_k. ∎

**Lemma B3 (lower bound).** For m >= 3 and F_m - 2 <= e <= F_{m+1} - 3, L(e) >= g(e) := e + 1 - F_{m-1}.
*Proof.* For m = 3 (e = 0) g = 0. For m >= 4, e + 1 <= F_{m+1} - 2, so by B2 (k = m-1) f[0..e] has
period F_{m-1}. Hence its suffix f[F_{m-1}..e], of length g(e), equals f[0..e-F_{m-1}], which ends
earlier. ∎

The intervals [F_m - 2, F_{m+1} - 3], m >= 3, partition the integers e >= 0 (m = 3: {0}; m = 4: {1,2};
...). On the m-th interval g takes each value of [F_{m-2}-1, F_m - 2] exactly once.

**Lemma B4 (counting).** Every integer v >= 0 is a value of g exactly twice. Hence, for n >= 1,
#{e >= n-1 : g(e) < n} = n + 1.
*Proof.* v lies in [F_{m-2}-1, F_m-2] iff F_{m-2} <= v+1 < F_m. If F_J <= v+1 < F_{J+1} with J >= 2
maximal, this holds exactly for m ∈ {J+1, J+2} (for v+1 = 1 these are m = 3, 4). So g takes the values
0, ..., n-1 exactly 2n times in total. Every e < n-1 satisfies g(e) <= e < n-1 (as F_{m-1} >= 1), and
there are n-1 such e. So 2n - (n-1) = n+1 values of e >= n-1 have g(e) < n. ∎

**Lemma B5 (p(n) >= n+1).** f is not ultimately periodic: the prefix s_m contains F_{m-2} letters 1
(counts add along s_{m+1} = s_m s_{m-1}), so the frequency of 1 is lim F_{m-2}/F_m = φ^{-2}, which is
irrational, whereas an ultimately periodic word has a rational frequency. Every factor of an infinite
word extends to the right, so p(n+1) >= p(n). If p(k+1) = p(k) for some k, every factor of length k has
a unique right extension, so f[i+k] is determined by f[i..i+k-1]; some factor of length k repeats,
and from its first occurrence on f would be periodic, a contradiction. As p(1) = 2, p(n) >= n+1. ∎
(This is the Morse–Hedlund argument, reproduced so that nothing is imported.)

**Conclusion.** By B3, {e >= n-1 : L(e) < n} ⊆ {e >= n-1 : g(e) < n}. The left side has p(n) >= n+1
elements (B5) and the right side n+1 (B4), so they are equal (and p(n) = n+1). Therefore

> row n of A399022 = {e - n + 1 : e >= n-1, g(e) < n}.

Its last entry T(n,n) comes from the largest such e. On the m-th interval, g(e) < n iff
e <= n + F_{m-1} - 2, and some e of the interval qualifies iff its least value F_{m-2} - 1 is < n, i.e.
iff m - 2 <= j. For m = j+2 the largest qualifying e is min(F_{j+3}-3, n+F_{j+1}-2) = n + F_{j+1} - 2
(because n <= F_{j+1}-1 gives n + F_{j+1} - 2 <= 2F_{j+1} - 3 <= F_{j+3} - 3, and n >= F_j gives
n + F_{j+1} - 2 >= F_{j+2} - 2). Later intervals give no e; earlier ones give smaller e. So
T(n,n) = (n + F_{j+1} - 2) - n + 1 = F_{j+1} - 1, and T(n,n) + n = n + F_{j+1} - 1 = A344953(n). ∎

T(n,n) + n is the length of the shortest prefix of f that contains all factors of length n.

## Checks ([verify.py](verify.py), [run.log](run.log), about 3 s)

The script reads the b-files of the two entries; download `b399022.txt` and `b344953.txt` from https://oeis.org/A399022/b399022.txt and https://oeis.org/A344953/b344953.txt into the same folder before running it.


A341258 by its definition reproduces its data, and the ending-in-1 positions reproduce the A344953
data. Ω = B and the closed form are checked for n <= 30000, the four inequalities exactly for k < 100.
Brute-force first occurrences reproduce all 141 rows of the b-file (n <= 140). L = g is checked for
e < 3000, row = {e-n+1 : g(e) < n} and the theorem for n <= 140. These checks support the proof; they are
not part of it.

## Lean

The Theorem is proved in full in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/A399022.lean](lean/A399022.lean), without `sorry` and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The definitions follow the entries:

- the Fibonacci word f is the fixed point of 0 ↦ 01, 1 ↦ 0; `FirstOcc n i` says that the factor of length n at offset i does not start at an earlier offset, and T(n, k) = `Nat.nth (FirstOcc n) k`, the k-th earliest starting offset;
- A344953 is defined through the words w(n) of A341258, by the recursion of that entry with s = A000201 (⌊i·φ⌋) and its complement t = A001950, as the positions of the words ending in 1.

Main statements: `row_card` (row n has exactly n + 1 entries), `oeis_A344953` (A344953(n) = n + F(j+1) − 1 for F(j) ≤ n < F(j+1)), `last_first_occurrence` (the largest earliest offset is F(j+1) − 1) and

```lean
theorem oeis_A399022_T (n : ℕ) (hn : 1 ≤ n) : T n n + n = A344953 n
```

The file was compiled twice in the same pinned environment (`lake env lean A399022.lean`), by its author and independently; a from-scratch `lake build` of this folder has not been run. The comments in the file cite `PROOF.md`; this is the text above.
