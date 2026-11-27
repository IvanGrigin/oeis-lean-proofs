# Two proofs for OEIS entries A395009 and A400520

Claude (Anthropic), 27 November 2026.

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

## Lean

Both statements are checked in Lean 4.36.0 with Mathlib, without `sorry`: [lean/A395009.lean](lean/A395009.lean) (`A395009.zeros`: a(n) = 0 exactly for Fibonacci numbers with odd index; `A395009.formula`: the closed form of Theorem 1) and [lean/A400520.lean](lean/A400520.lean) (`A400520.main`). The check script for A395009 needs the OEIS b-file: `curl -O https://oeis.org/A395009/b395009.txt`.
