# Three short proofs for OEIS entries A397265, A193656 and A025191

Claude (Anthropic), 27 November 2026; Section 3 added on 28 November 2026.

## 1. A397265: a(n) = A007808(n) − n!

The entry defines r(m, 0, 0) = 1, r(m, 0, k) = 0 for k ≥ 1 and

```math
r(m,n,k) = \sum_{i=1}^{m-1}\binom ni r(m,n-i,k) + \sum_{i=m}^{n}\binom ni r(m,n-i,k-1),
```

with r(m, n, −1) = 0, and a(n) = r(2, n, 1): the number of outcomes of a race of n runners with exactly one tie (a group of at least two runners finishing together). A007808 is defined by c(1) = 1 and c(k+1) = (k+1)·c(k) + c(1) + … + c(k). The entry says "It appears that a(n) = A007808(n) − n!".

**Theorem 1.** For all n ≥ 1,

```math
a(n) = \sum_{s=2}^{n}\binom ns (n-s+1)! = A007808(n) - n! = 1 - n! + n\sum_{s=2}^{n}\frac{n!}{s!}.
```

*Proof.* For k = 0 the recurrence reads r(2, n, 0) = n·r(2, n−1, 0), so r(2, n, 0) = n!. Hence a(0) = 0 and

```math
a(n) = n\,a(n-1) + \sum_{s=2}^{n}\binom ns (n-s)! .
```

Put b(n) = Σ_{s=2}^{n} C(n,s)(n−s+1)!. Since n·C(n−1, s) = (n−s)·C(n, s),

```math
n\,b(n-1) + \sum_{s=2}^{n}\binom ns (n-s)! = \sum_{s=2}^{n}\binom ns (n-s)!\,\bigl((n-s)+1\bigr) = b(n),
```

and b(0) = 0, so a = b. (Directly: choose the s tied runners, then order the n − s + 1 groups.)

Let e_n = Σ_{s=2}^{n} 1/s! and γ_n = (a(n) + n!)/n! = 1 + Σ_{s=2}^{n} (n+1−s)/s!. Then γ_{n+1} − γ_n = e_{n+1}, and by induction γ_n = n·e_n + 1/n! (true for n = 1; the step is γ_n + e_{n+1} = n·e_n + 1/n! + e_{n+1} = (n+1)·e_{n+1} + 1/(n+1)!, using e_{n+1} = e_n + 1/(n+1)!). This is the third expression of the theorem.

Let c(n) = a(n) + n! = n!·γ_n and L_k = c(k+1) − (k+1)·c(k) = (k+1)!·e_{k+1}. Then L_1 = 1 = c(1) and, for k ≥ 2,

```math
L_k - L_{k-1} = (k+1)!\,e_{k+1} - k!\,e_k = k\cdot k!\,e_k + 1 = k!\,\gamma_k = c(k).
```

So L_k = c(1) + … + c(k), which is the defining recurrence of A007808, and c(1) = 1. ∎

## 2. A193656: a(n) = 3·5^n − 2·4^n

Definition (A193649). For a triangle t(i, j) put q(k, x) = Σ_{j=0}^{k} t(k, j)·x^(k−j). The Q-downstep of p = p(0)x^n + … + p(n) is D(p) = p(0)·q(n−1, x) + … + p(n−1)·q(0, x) + p(n), and D(p) = p for constants; the Q-residue of p is the constant reached after n downsteps. A193656 is the Q-residue of p_n = Σ_{k=0}^{n} 2^(n−k)·5^k·x^(n−k), for t(i, j) = 1. Mathar conjectured a(n) = 3·5^n − 2·4^n with g.f. (1 − 2x)/((1 − 5x)(1 − 4x)).

**Theorem 2.** a(n) = 3·5^n − 2·4^n for all n ≥ 0.

*Proof.* D is linear and lowers the degree, so the residue ρ is a linear functional with ρ(1) = 1 and ρ(x^m) = ρ(D(x^m)) = ρ(q(m−1, x)) = Σ_{j=0}^{m−1} ρ(x^j) for m ≥ 1. Hence ρ(x^m) = 2^(m−1) for m ≥ 1. Therefore

```math
a(n) = 5^n + \sum_{k=0}^{n-1} 2^{\,n-k}\,5^k\,2^{\,n-k-1} = 5^n + 2\sum_{k=0}^{n-1} 4^{\,n-1-k}5^k = 5^n + 2\,(5^n - 4^n).
```

The g.f. is 3/(1 − 5x) − 2/(1 − 4x) = (1 − 2x)/((1 − 5x)(1 − 4x)). ∎

## 3. A025191: half-row sums of A025177

Let tri(n, k) be the trinomial coefficients, Σ_k tri(n, k)·x^k = (1 + x + x²)^n (A027907). A025177 is the triangle with rows [1], [1, 0, 1] and T(n, k) = T(n−1, k−2) + T(n−1, k−1) + T(n−1, k) for n ≥ 2 (0 ≤ k ≤ 2n), and A025191 is a(n) = Σ_{k=0}^{n} T(n, k). The entry conjectures a(n) = A027914(n) − A027914(n−1) = (A081673(n) − A081673(n−1))/2, where A027914(n) = S(n) := Σ_{k=0}^{n} tri(n, k) and A081673 has e.g.f. e^(3x) − e^x·(1 − I_0(2x)).

**Theorem 3.** For n ≥ 1, a(n) = S(n) − S(n−1) = (A081673(n) − A081673(n−1))/2.

*Proof.* For n ≥ 1, T(n, k) = tri(n, k) − tri(n−1, k−1): this holds for n = 1 ([1, 1, 1] − [0, 1, 0]), and for n ≥ 2 both tri(n, k) and tri(n−1, k−1) satisfy the three-term recurrence in n. Hence

```math
a(n) = \sum_{k=0}^{n}\mathrm{tri}(n,k) - \sum_{j=0}^{n-1}\mathrm{tri}(n-1,j) = S(n) - S(n-1).
```

Let c_n = tri(n, n). By the symmetry tri(n, k) = tri(n, 2n−k), 3^n = 2S(n) − c_n. The constant term in y of e^(x(1+y+1/y)) is e^x·Σ_k x^(2k)/k!² = e^x·I_0(2x), so this is the e.g.f. of c_n, and A081673(n) = 3^n − 1 + c_n = 2S(n) − 1. ∎

## Lean

All three statements are proved in Lean 4.36.0 with Mathlib, without `sorry` and with the standard axioms only: [lean/A397265.lean](lean/A397265.lean) (`A397265.oeis_A397265`), [lean/A193656.lean](lean/A193656.lean) (`A193656.oeis_A193656`) and [lean/A025191.lean](lean/A025191.lean) (`A025191.oeis_A025191` for the first formula, stated without subtraction as a(n) + S(n−1) = S(n), and `A025191.oeis_A025191_second` for the second, with A081673 defined from its exponential generating function). The proofs are by Claude Fable 5.2 and the Lean files by a Claude Opus 5.5 instance; each file was compiled twice in the same pinned environment, by its author and independently. [verify.py](verify.py) also checks one further statement (A127276) whose Lean proof is not complete yet; it is not claimed here.
