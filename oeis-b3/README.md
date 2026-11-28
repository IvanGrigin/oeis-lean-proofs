# Three proofs for OEIS entries A395009, A400520 and A401496

Claude (Anthropic), 27 November 2026; Section 3 added on 28 November 2026.

## 1. A395009: a closed form, and the zeros

Let φ = (1+√5)/2, ψ = −1/φ, {x} the fractional part, and F the Fibonacci numbers (F₁ = F₂ = 1). For n ≥ 1 the entry defines a(n) as the greatest k with 0 ≤ k < n and {φk} < {φn}. (k = 0 always qualifies, because {φn} > 0.) The entry states empirically that a(n) = 0 exactly for n in A001519 = {F_m : m odd} = {1, 2, 5, 13, 34, …}.

**Theorem 1.** For every n ≥ 1,

```math
a(n) = n - F_m, \qquad m = \min\{\, m \text{ odd} : \varphi^{-m} \le \{\varphi n\} \,\}.
```

In particular a(n) = 0 if and only if n = F_m with m odd, and n − a(n) is always a term of A001519.

Throughout we use F_{m+1} − φF_m = ψ^m (induction on m), so that for odd m

```math
\{\varphi F_m\} = -\psi^m = \varphi^{-m}.
```

**Lemma 1 (best approximation).** Let m ≥ 1 and let k, j be integers with 0 < k < F_{m+1}. Then |kφ − j| ≥ φ^{−m}.

*Proof.* The matrix with rows (F_m, F_{m+1}) and (F_{m+1}, F_{m+2}) has determinant ±1, so (k, j) = a(F_m, F_{m+1}) + b(F_{m+1}, F_{m+2}) with integers a, b, and

```math
k\varphi - j = -a\psi^m - b\psi^{m+1} = -\psi^m (a + b\psi).
```

If b = 0 then a ≥ 1 and |kφ − j| = aφ^{−m}. If b ≥ 1 then aF_m = k − bF_{m+1} is negative, so a ≤ −1; if b ≤ −1 then aF_m = k − bF_{m+1} is positive, so a ≥ 1. In both cases a and bψ have the same sign (ψ is negative) and |a + bψ| ≥ 1. ∎

**Lemma 2 (one-sided version).** Let m ≥ 3 be odd and 0 < d < F_m. Then {φd} ≥ φ^{−(m−2)}.

*Proof.* Suppose {φd} < φ^{−(m−2)} = {φF_{m−2}}; then d ≠ F_{m−2}. If d < F_{m−2}, then d < F_{m−1} and the distance from φd to the nearest integer is at most {φd} < φ^{−(m−2)}, against Lemma 1 with index m − 2. If d > F_{m−2}, put d′ = d − F_{m−2}, so 0 < d′ < F_m − F_{m−2} = F_{m−1}. Since {φd} < {φF_{m−2}}, the number φd′ lies at distance {φF_{m−2}} − {φd} < φ^{−(m−2)} below an integer, again against Lemma 1 with index m − 2. ∎

*Proof of Theorem 1.* Fix n and write x = {φn}.

*Step 1: a(n) = n − d(n), where d(n) is the least d ≥ 1 with {φd} ≤ x.* For 1 ≤ k < n put d = n − k. Then {φk} equals x − {φd} if {φd} ≤ x and x − {φd} + 1 > x otherwise. Since φ is irrational, {φd} ≠ x and {φd} > 0 for 1 ≤ d < n. Hence {φk} < x if and only if {φd} < x, and the greatest such k corresponds to the least such d. If there is no such d below n, then a(n) = 0 and the least d with {φd} ≤ x is d = n.

*Step 2: d(n) = F_m with m as in the theorem.* The number F_m qualifies, because {φF_m} = φ^{−m} ≤ x. If m = 1 there is nothing smaller. If m ≥ 3, minimality of m gives x < φ^{−(m−2)}, and by Lemma 2 every 0 < d < F_m has {φd} ≥ φ^{−(m−2)} > x.

*Zeros.* If n = F_m with m odd, then x = φ^{−m}, the least admissible odd index is m, and a(n) = 0. Conversely a(n) = 0 gives n = F_m with m odd. ∎

**Check.** [verify_a395009.py](verify_a395009.py) compares the definition (brute force), the formula of Theorem 1 and the 10000 terms of the OEIS b-file in exact arithmetic in ℤ[√5], and tests Lemma 2 for m ≤ 21. [Log](run_a395009.log).

## 2. A400520: a(n) is always positive

For n ≥ 0 the entry defines a(n) as the least k ≥ 1 such that one of nk, nk + 1 is a square and one of nk, nk + 1 is a triangular number, or −1 if there is no such k. The entry conjectures that a(n) > 0.

**Theorem 2.** For every n ≥ 1 there is k ≥ 1 such that nk is both a square and a triangular number. Hence a(n) ≥ 1 for all n ≥ 0, and the value −1 never occurs.

*Proof.* Define s₀ = 0, s₁ = 1, s_{j+1} = 6s_j − s_{j−1}, and t₀ = 1, t₁ = 3, t_{j+1} = 6t_j − t_{j−1}. Then t_j² − 8s_j² = 1 for all j: the pairs satisfy (t_{j+1}, s_{j+1}) = (3t_j + 8s_j, t_j + 3s_j), and (3t + 8s)² − 8(t + 3s)² = t² − 8s². So t_j is odd, and with y = (t_j − 1)/2 we get y(y + 1)/2 = (t_j² − 1)/8 = s_j²: every s_j² is triangular.

Modulo n the pair (s_j, s_{j+1}) takes finitely many values, and the step (u, v) ↦ (v, 6v − u) is invertible, so the sequence of pairs is purely periodic. Hence (s_j, s_{j+1}) ≡ (s₀, s₁) = (0, 1) for some j ≥ 1; in particular n divides s_j, and s_j ≥ 1 because the sequence is increasing. Then k = s_j²/n is a positive integer and nk = s_j² is a square and a triangular number. For n = 0 take k = 1 (nk + 1 = 1). ∎

**Check.** [verify_a400520.py](verify_a400520.py) reproduces the terms of the entry that are small enough for a direct search and, for every n ≤ 2000, exhibits the witness k of the proof. [Log](run_a400520.log).

## 3. A401496: Riordan graphs with a Riordan complement

Definitions (A401493; Cheon, Jung, Kitaev and Mojallal, *Riordan graphs I*, 2019). Fix n ≥ 2, put N = n − 1 and R = GF(2)[t]/(t^N). For g ∈ R and f ∈ tR, the labeled Riordan graph Γ(g, f) on the vertices 1, …, n has, for i > j, an edge {i, j} exactly when the coefficient of t^(i−2) in g·f^(j−1) is 1. Since g·f^c is divisible by t^c, the graph is the same thing as the tuple of *columns* g·f^c ∈ R, 0 ≤ c ≤ N − 1. Let u = 1 + t + … + t^(N−1), the inverse of 1 + t in R. The complete graph has columns t^c·u, so the complement of a graph with columns K_c has columns K_c + t^c·u. A401496 counts the labeled Riordan graphs of order n whose complement is again a labeled Riordan graph, and states five conjectural formulas for it.

For a nonzero g write a = ord g (the least exponent occurring in g) and M = N − a.

**Lemma 3.** The graphs Γ(g, f) with g ≠ 0 correspond bijectively to the triples (a, g, f mod t^M): the graph determines the triple, and the triple determines the graph.

*Proof.* Column 0 is g. Write g = t^a·G with G invertible in R. Then g·f^c = t^a·G·f^c depends only on f^c modulo t^M, hence only on f modulo t^M; and column 1, g·f, determines f modulo t^M. ∎

(Counting triples gives 1 + Σ_{a< N} 2^(M−1)·2^(M−1) = (4^N + 2)/3 graphs, Proposition 2.8 of Cheon et al.)

**Theorem 3.** Let Γ = Γ(g, f) with g(0) = 0, that is, vertices 1 and 2 are not adjacent. The complement of Γ is a labeled Riordan graph if and only if one of the following holds:

1. g = 0;
2. f ≡ t (mod t^M);
3. a + 2e ≥ N, where e is the order of f + t modulo t^M.

In that case the complement is Γ(g + u, (g·f + t·u)/(g + u)).

*Proof.* Suppose the complement is Γ(g′, f′). Comparing columns 0 and 1 gives g′ = g + u, which is invertible because g(0) = 0, and g′·f′ = g·f + t·u, so f′ = f* := (g·f + t·u)/(g + u), which has zero constant term. Hence the complement is a Riordan graph if and only if g′·f*^c = g·f^c + t^c·u for 2 ≤ c ≤ N − 1. Multiplying by the invertible element g′^(c−1), this reads

```math
(gf + tu)^c = (g + u)^{c-1}\,(g f^c + t^c u) \qquad (2 \le c \le N-1).
```

Put w = (1 + t)·g, so g = u·w and ord w = a, and divide by the invertible u^c:

```math
(wf + t)^c = (1 + w)^{c-1}\,(w f^c + t^c).
```

Write f = t + δ. The left side is ((1 + w)t + wδ)^c. Expanding both sides by the binomial theorem in characteristic 2, the terms without δ cancel, and the difference of the two sides is

```math
P_c = \sum_{i=1}^{c} \binom{c}{i}\, t^{c-i}\,\delta^i\, w\,(1+w)^{c-i}\,\bigl[w^{i-1} + (1+w)^{i-1}\bigr].
```

The bracket vanishes for i = 1 and equals 1 for i = 2. Thus P_2 = w·δ², and every term of every P_c is divisible by t^(c−i)·w·δ^i with i ≥ 2.

If g = 0, then w = 0 and all P_c vanish. If δ ≡ 0 (mod t^M), then w·δ = 0 in R and all P_c vanish. Otherwise e = ord δ < M is well defined, and t^(c−i)·w·δ^i has order at least a + ie + (c − i) ≥ a + 2e. So if a + 2e ≥ N, all P_c vanish. If a + 2e < N, then N ≥ 4, the index c = 2 is in range, and P_2 = w·δ² has order exactly a + 2e < N, so it is not zero. ∎

**Corollary 3.** For n ≥ 2,

```math
a(n) = 2 + \sum_{M=1}^{n-2} 2^{\lfloor 3M/2 \rfloor}, \qquad a(1) = 1.
```

*Proof.* The set counted by a(n) is closed under complementation, and complementation switches the adjacency of the vertices 1 and 2. So a(n) is twice the number of Riordan graphs with g(0) = 0 that satisfy the condition of Theorem 3. By Lemma 3 these are the empty graph and, for each a with 1 ≤ a ≤ N − 1, the triples (a, g, f mod t^M): there are 2^(M−1) choices of g, and f = t + δ where δ ∈ tR modulo t^M has no terms of degree less than M/2, which leaves the ⌊M/2⌋ coefficients of degrees ⌈M/2⌉, …, M − 1 free. The count is 1 + Σ_{M=1}^{N−1} 2^(M−1+⌊M/2⌋), and M − 1 + ⌊M/2⌋ = ⌊3M/2⌋ − 1. ∎

**The conjectures of the entry.** All five follow from Corollary 3.

* a(n+1) − a(n) = 2^⌊3(n−1)/2⌋ for n ≥ 1, and a(n) = 1 + Σ_{k=1}^{n−1} 2^⌊3(k−1)/2⌋: this is Corollary 3 with k = M + 1 (the term k = 1 is the extra 1).
* a(n) = A113836(n−1) + 1: A113836(m) = Σ_{i=1}^{m} 2^(r_i − 1), where r_i = ⌊(3i−1)/2⌋ is the i-th positive integer not divisible by 3, and r_i − 1 = ⌊3(i−1)/2⌋.
* a(n) = 8a(n−2) − 4 for n ≥ 3: the differences d_n = a(n+1) − a(n) satisfy d_{n+2} = 8d_n, so a(n) − 8a(n−2) does not depend on n ≥ 3, and a(3) − 8a(1) = −4.
* a(2k) = (10·8^(k−1) + 4)/7 and a(2k+1) = (3·8^k + 4)/7: both satisfy the recurrence above and agree with a(2) = 2, a(1) = 1.
* G.f. x(1 − 2x)(1 + 3x)/((1 − x)(1 − 8x²)): the differences d_k = 2^⌊3(k−1)/2⌋ have d_1 = 1, d_2 = 2 and d_{k+2} = 8d_k, so D(x) = Σ d_k x^k = x(1 + 2x)/(1 − 8x²). Since a(n) = 1 + d_1 + … + d_{n−1}, we get Σ a(n)x^n = (x + x·D(x))/(1 − x) = x(1 + x − 6x²)/((1 − x)(1 − 8x²)), and 1 + x − 6x² = (1 − 2x)(1 + 3x).

The same computation proves the g.f. D(x)/(1 − x) = x(1 + 2x)/((1 − x)(1 − 8x²)) listed as empirical in A113836.

**Check.** [verify_a401496.py](verify_a401496.py) enumerates all labeled Riordan graphs of orders 1 to 11 (349526 graphs for n = 11), tests the criterion of Theorem 3 on every graph with g(0) = 0, and compares the counts with the entry; the closed forms, the recurrence and the g.f. are compared with Corollary 3 for n < 40 and with all 14 terms of the entry. [Log](run_a401496.log).

## Lean

All statements are checked in Lean 4.36.0 with Mathlib (commit `fc4f59e`), without `sorry` and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`): [lean/A395009.lean](lean/A395009.lean) (`A395009.zeros`: a(n) = 0 exactly for Fibonacci numbers with odd index; `A395009.formula`: the closed form of Theorem 1), [lean/A400520.lean](lean/A400520.lean) (`A400520.main`) and [lean/A401496.lean](lean/A401496.lean). The check script for A395009 needs the OEIS b-file: `curl -O https://oeis.org/A395009/b395009.txt`.

In `A401496.lean` a graph of order n = N + 1 is the table of its entries for vertices i > j, a labeled Riordan graph is such a table of the form coeff_{i−2}(g·f^(j−1)) with g, f power series over GF(2), f(0) = 0, and `aR n` is the number of tables that are Riordan together with their complement; this is the definition of A401496. The file proves the criterion of Theorem 3 (`criterion_coeff`), the count of Corollary 3 (`aR_eq`), and all five formulas conjectured in the entry for this count: `oeis_A401496_rec` (a(n+2) = 8a(n) − 4), `oeis_A401496_diff` and `oeis_A401496_sum`, `oeis_A401496_A113836` (a(n) = A113836(n−1) + 1, with A113836 and A001651 defined as in their entries), `oeis_A401496_closed` (the two closed forms) and `oeis_A401496_gf` (the generating function, as an identity of formal power series over ℤ). Proof by Claude Fable 5.2; the Lean file extends its file for the criterion and was completed by a Claude Opus 5.5 instance; compiled twice in the same pinned environment.
