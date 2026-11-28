# Three more statements from OEIS entries, with proofs

Each section states what the entry recorded as a conjecture or an empirical observation on 26 November 2026 and proves it. Section 1 proves more than was conjectured. Run `python3 verify.py` (standard Python 3, about one second) for the exact checks listed at the end.

Write v(x) for the exponent of 2 in the integer x and s(x) for the number of ones in the binary expansion of x. Two standard facts are used: s(a + b) ≤ s(a) + s(b), and v(C(2k, k)) = s(k) (Kummer, or Legendre's formula).

## 1. A402341: the exponent of 2 in central coefficients of (1 + x + ⋯ + x^15)^n

**Conjecture in the entry.** For even n, the 2-adic valuation of the central coefficient of (1 + x + ⋯ + x^15)^n equals the binary weight of 15n/2. Verified there for n ≤ 1500. [OEIS A402341](https://oeis.org/A402341)

**Theorem 1.** Let m ≥ 1, q = 2^m and N ≥ 1. Let c be the coefficient of x^((q−1)N) in (1 + x + ⋯ + x^(q−1))^(2N). Then

```math
v(c)=s\bigl((q-1)N\bigr).
```

For m = 4 this is the conjecture. For m = 1 it is Kummer's theorem for central binomial coefficients. For m = 2 and m = 3 it gives v(a(2N)) = s(3N) for the central quadrinomial coefficients [A005190](https://oeis.org/A005190) and v(a(2N)) = s(7N) for the central octonomial coefficients [A025013](https://oeis.org/A025013).

*Proof.* **Step 1: a constant term.** Put x = y². Then 1 + y² + ⋯ + y^(2(q−1)) = y^(q−1)(y^q − y^(−q))/(y − y^(−1)), and the quotient is the product of y^(2^i) + y^(−2^i) over 0 ≤ i < m. So c is the constant term in y of

```math
\prod_{i=0}^{m-1}\bigl(y^{2^i}+y^{-2^i}\bigr)^{2N}.
```

**Step 2: the variable u = y + 1/y.** Define L_0 = u and L_{i+1} = L_i² − 2. Then L_i(u) = y^(2^i) + y^(−2^i). The constant term of u^(2k) is C(2k, k), and that of an odd power is 0. Write L_i(u) = u^(2^i) ℓ_i(w) with w = u^(−2). Then ℓ_0 = 1 and

```math
\ell_{i+1}=\ell_i^{\,2}-2\,w^{2^i},
```

so ℓ_1 = 1 − 2w, ℓ_2 = 1 − 4w + 2w², and each ℓ_i is a polynomial in w with integer coefficients. Let G be the product of ℓ_1, …, ℓ_{m−1}, and let e_j be the coefficient of w^j in G^(2N). With M = (q−1)N the product in Step 1 equals the sum of e_j u^(2(M−j)), hence

```math
c=\sum_{j\ge 0}e_j\binom{2(M-j)}{M-j},\qquad e_0=1 .
```

**Step 3: a class of series closed under multiplication.** Let 𝒜 be the set of integer power series 1 + Σ_{j≥1} f_j w^j with v(f_j) ≥ s(j) + 1 for every j ≥ 1 with f_j ≠ 0. If F and F′ lie in 𝒜, the coefficient of w^j in FF′ is f_j + f′_j plus products f_a f′_b with a + b = j, and v(f_a f′_b) ≥ s(a) + s(b) + 2 ≥ s(j) + 2. So FF′ lies in 𝒜.

**Step 4: the squares ℓ_k² lie in 𝒜.** We show by induction on k ≥ 1 that, with T = 2^(k−1),

```math
\ell_k=1+\sum_{j=1}^{T}c_jw^j,\qquad c_T=\pm2,\qquad v(c_j)\ge s(j)+1\ \text{ for }1\le j\lt T .
```

This holds for ℓ_1 = 1 − 2w. Assume it for k and expand ℓ_{k+1} = ℓ_k² − 2w^(2T). The coefficient of w^j is 2c_j plus the sum of c_a c_b over a + b = j, minus 2 if j = 2T.

- For 1 ≤ j < T every term has valuation at least s(j) + 2.
- For j = T it is 2c_T = ±4 plus products c_a c_b with a, b < T, each divisible by 8. So the valuation is 2 = s(T) + 1.
- For T < j < 2T the products with a, b < T have valuation at least s(j) + 2. The two products containing c_T add up to ±4c_{j−T}, of valuation at least s(j−T) + 3 = s(j) + 2, because s(j) = s(j−T) + 1.
- For j = 2T it is c_T² − 2 = 2.

This is the statement for k + 1. It follows that ℓ_k² = ℓ_{k+1} + 2w^(2T) lies in 𝒜: below 2T its coefficients are those of ℓ_{k+1}, and the coefficient of w^(2T) is 2 + 2 = 4, of valuation 2 = s(2T) + 1.

**Step 5: conclusion.** By Steps 3 and 4, G² and then G^(2N) lie in 𝒜, so v(e_j) ≥ s(j) + 1 for j ≥ 1. For such j,

```math
v\Bigl(e_j\tbinom{2(M-j)}{M-j}\Bigr)\ \ge\ s(j)+1+s(M-j)\ \ge\ s(M)+1 .
```

The term j = 0 is C(2M, M), of valuation s(M). Hence v(c) = s(M). ∎

The statement concerns even exponents n = 2N. For odd n the central coefficient is taken at ⌊15n/2⌋ and is not covered.

## 2. A401159: binary matrices with at most two 1's in every row and column

T(n,m) is the number of n-by-m binary matrices with at most two 1's in each row and each column. [OEIS A401159](https://oeis.org/A401159)

**Conjectures in the entry.** T(n,2) = A086601(n) = (1 + n(n+1)/2)², and T(n,3) = 1 + n + 11n²/4 + 13n³/8 + n⁴/8 + 3n⁵/8 + n⁶/8.

**Theorem 2.** Both formulas hold for all n ≥ 1.

*Proof.* A column is a set of at most two rows, so there are c = 1 + n + C(n,2) = 1 + n(n+1)/2 possible columns. With two columns the row condition is automatic, so T(n,2) = c². With three columns the row condition says that no row lies in all three sets. Among the c³ triples of columns, those having a given row in common number n³, since a column containing that row is the row alone or the row with one of the n − 1 others. Those having two given rows in common number 1. By inclusion and exclusion,

```math
T(n,3)=c^3-n\cdot n^3+\binom n2=\frac{(n^2+n+2)^3}{8}-n^4+\frac{n(n-1)}2 ,
```

and expanding gives the stated polynomial. ∎

## 3. A399155: subtracting the smallest or the largest prime factor

For n ≥ 2 let f(n) be the number of steps needed to reach 0 by repeatedly subtracting the smallest prime factor of the current value, g(n) the number of steps when the largest prime factor is subtracted, and a(n) = f(n) − g(n). [OEIS A399155](https://oeis.org/A399155)

**In the entry.** Conjecture: a(n) ≥ 0. Empirical observation: each positive value appears to be attained only finitely often, with a(n) = 2, 3, 4 only at n = 12, 10, 15 for n ≤ 20000.

**Theorem 3.**

1. a(n) ≥ 0 for all n ≥ 2, and a(n) = 0 exactly when n is prime or n = 4.
2. 5g(n) ≤ 2n + 2 for all n ≥ 2. Consequently a(n) ≥ (n − 4)/10 for even n, and a(n) ≥ (n − 5p + 6)/10 ≥ (n − 5√n + 6)/10 for odd composite n with smallest prime factor p.
3. Every positive value is attained only finitely often: a(n) = k forces n ≤ 10k + 4 if n is even and n − 5√n ≤ 10k − 6 if n is odd. The values 1 to 10 are attained exactly at n = 6, 8, 9; 12; 10; 15; 14, 16, 18; 20, 25; 21; 24, 27; 22, 30, 32; 28.

*Proof.* If n is even, the smallest prime factor stays 2, so f(n) = n/2. If n is odd with smallest prime factor p, the first step leads to the even number n − p, so f(n) = 1 + (n − p)/2.

(1) Every step of the second process subtracts at least 2. So g(n) ≤ n/2 = f(n) for even n. For odd n the first step subtracts the largest prime factor r ≥ p and leads to the even number n − r, so g(n) ≤ 1 + (n − r)/2 ≤ f(n). Equality for even n means that every step subtracts 2, so every value on the way is a power of 2; as 2^j − 2 is a power of 2 only for j = 2, this happens for n = 2 and n = 4 only. Equality for odd n requires r = p, so n is a power of p, and every later step subtracts 2, so n − p is 0, 2 or 4. For a proper power n − p ≥ 6. Hence n = p.

(2) A step subtracts 2 exactly when the current value is a power of 2. Two consecutive steps of size 2 lead from 2^j to 2^j − 2, both powers of 2, so they are the steps 4 → 2 → 0 at the very end. Hence among the first g − 1 steps no two consecutive ones have size 2, and the number t of steps of size 2 is at most (g + 2)/2. All other steps subtract at least 3, so n ≥ 2t + 3(g − t) = 3g − t ≥ (5g − 2)/2. The two lower bounds for a(n) follow from the formulas for f, and p ≤ √n for composite n.

(3) The bounds in (2) give the two inequalities. For k ≤ 10 they confine n to n ≤ 159, and the list is read off from the values of a(n) in that range. ∎

## Lean

The three statements recorded in the entries are checked in Lean 4 (Lean 4.36.0, Mathlib at commit fc4f59e), with no `sorry` and only the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

- `lean/A402341.lean`: Theorem 1 for every m (`central_valuation`, with m = r + 1) and the case of the entry (`oeis_A402341`). The statement is that 2^s(M) divides the coefficient and 2^(s(M)+1) does not. The formal proof follows Steps 3 to 5 but avoids Laurent polynomials: with w = x/(1+x)², one has 1 + x^(2^k) = (1+x)^(2^k) ℓ_k(w), so the power of 1 + x + ⋯ + x^(q−1) equals the sum of e_j x^j (1+x)^(2(M−j)) as a polynomial identity, checked in the field of fractions. Kummer's theorem for C(2k,k) and the subadditivity of the digit sum are derived in the file from Legendre's formula.
- `lean/A401159.lean`: Theorem 2 for binary matrices `Fin n → Fin m → Bool`. `T_two` and `T_three` give T(n,2) = c² and T(n,3) + n⁴ = c³ + C(n,2) with c = 1 + n + C(n,2); `T_two_poly` and `T_three_poly` give 4T(n,2) = (n² + n + 2)² and 8T(n,3) = n⁶ + 3n⁵ + n⁴ + 13n³ + 22n² + 8n + 8. The formal proof counts triples of columns by double counting the pairs (triple, common row), which replaces the inclusion and exclusion above.
- `lean/A399155.lean` (extended on 28 November 2026 by a Claude Opus 5.5 instance): part 1 of Theorem 3, `stepsL n ≤ stepsS n` for n ≥ 2 (`nonneg`) with equality exactly when n is prime or n = 4 (`zeros`); part 2, 5g(n) ≤ 2n + 2 (`bound`) with the lower bounds n + 6 ≤ 10a(n) + 5p (`a_lower`, p the smallest prime factor) and n ≤ 10a(n) + 4 for even n (`even_bound`); and the finiteness in part 3: a(n) = k ≥ 1 forces n ≤ 60k + 25 (`level_bound`), so every positive value is attained only finitely often (`finite_level`).

Not formalised: the forms of the bounds with √n and the explicit list of the n with a(n) = k for k ≤ 10 in part 3 (a finite computation). The files were checked with `lake env lean` in a project with the full Mathlib cache; the outputs are in `lean/*.check.log`.

## Verification

`verify.py` checks, in exact integer arithmetic:

- Theorem 1 for m = 1, …, 6 and all even n up to 600, 600, 500, 500, 300, 200 respectively, by expanding the powers; the first 20 terms of A402341; the statement of Step 4 for k ≤ 8; membership of G^(2N) in 𝒜 for m ≤ 5 and N ≤ 7;
- Theorem 2 against the terms of the entry for n ≤ 9 and against enumeration of all matrices for n ≤ 5;
- Theorem 3 for all n ≤ 200000: the sign, the zeros, the formulas for f, the bound on g, both lower bounds, and the list for k ≤ 10; the 75 terms of the entry.

The checks are sanity tests. The proofs above cover all n.

## Credits and scope

The sequences and the statements proved here are due to the authors of the entries: Sajid Khan Hussain (A402341, 2026), R. J. Mathar (A401159, 2026) and Jaylen Dilkhush (A399155, 2026). Prepared with AI assistance (Anthropic Claude). The proofs are elementary, and we did not search the literature for Theorem 1 beyond the three OEIS entries, which recorded no such statement. Not refereed.
