# Divisors of the weighted Entringer diagonal and of the zigzag numbers

**Status (28 November 2026).** The proofs are by OpenAI Codex (27 November 2026), found in a research session run by Ivan Grigin, and were reviewed by Claude Fable 5.2 (Anthropic). Both conjectures are formalised in Lean in full (see [Lean](#lean)); the Lean files were recompiled, and the final statements compared with the wording of the entry, by Claude Fable 5.2. There has been no external peer review. Both conjectures of Mikhail Kurkov hold throughout their stated domains. Write $a(n)=\mathrm{A386381}(n)$, $E_n=\mathrm{A000111}(n)$, and $\varphi$ for Euler's totient. Indexing starts at zero, with $a(0)=E_0=1$. Divisors are positive integers. It suffices to consider positive multipliers, since zero gives equality. [Kurkov's entry, including both conjectures](https://oeis.org/A386381/internal), [zigzag numbers](https://oeis.org/A000111/internal)

## 1. A stronger block law for the weighted diagonal

Put $b_n=a(n+1)$. We use Luschny's convolution in the entry, with $b_0=1$:

```math
b_{n+1}=\sum_{j=0}^{n} C(n,j) E_j b_{n-j},\qquad
 C(n,j)=j!\binom nj^2 .
```

A derivation from the defining triangle is available in the [appendix to the earlier proof](../../A402435/codex/PROOF.md).

For any $d\ge1$, $C(n+d,j)\equiv C(n,j)\pmod d$ for every $j\ge0$, using zero binomial coefficients when $j>n$. Indeed $j!\binom nj=n(n-1)\cdots(n-j+1)$ is an integer polynomial in $n$. Its difference at $n+d,n$ is divisible by $d$. Multiplication by $\binom{n+d}j+\binom nj$ gives the desired difference of squares.

We claim $b_{d+n}\equiv b_d b_n\pmod d$ for every $n\ge0$. At zero this uses $b_0=1$. Assuming the claim through $n$, apply the convolution at $d+n$. The coefficients at $j>n$ vanish modulo $d$. For $0\le j\le n$, substitute the congruences for the coefficient and for $b_{d+n-j}$. The result is $b_d\sum_{j=0}^n C(n,j)E_j b_{n-j}=b_db_{n+1}$. This completes the induction. Iterating gives

```math
a(k+md)\equiv a(d+1)^m a(k)\pmod d\qquad(k\ge1,\ m\ge0).
```

Thus every divisor of $a(k)$ has the asserted property. At $k=0$ its only divisor is 1. Taking $d=a(k)$ proves the particular case in the entry.

## 2. Odd prime powers for the zigzag numbers

Fix an odd prime $p$, $e\ge1$, and $q=p^e$. We show that for $k\ge1$ and every positive multiple $h$ of $\varphi(q)$,

```math
q\mid E_k\quad\Longleftrightarrow\quad q\mid E_{k+h}.
```

Let $R(z)=1/(1-z)$, $D=z\,d/dz$, $H_j=D^j R$, and $G(z)=R(z)-R(z^p)$. As a series at zero, $G=\sum_{r\ge1,\ p\nmid r}z^r$. Euler's theorem gives $D^{k+h}G\equiv D^kG\pmod q$ coefficientwise. This also gives a rational-function congruence suitable for evaluation: multiply the difference by a sufficiently high power of $(1-z)(1-z^p)$. The resulting integer polynomial has every coefficient divisible by $q$.

Put $\zeta=-i$. The denominators $1-\zeta$ and $1-\zeta^p$ have norm 2 and are invertible in $\mathbb Z[i]/q\mathbb Z[i]$. For $j\ge1$,

```math
(D^jG)(\zeta)=H_j(\zeta)-p^j H_j(\zeta^p).
```

If $p\equiv1\pmod4$, the two arguments of $H_j$ coincide. If $p\equiv3\pmod4$, they are inverse. Applying $D^j$ to $R(z^{-1})=1-R(z)$ gives $H_j(z^{-1})=(-1)^{j+1}H_j(z)$. In either case $(D^jG)(\zeta)=(1\pm p^j)H_j(\zeta)$, with a unit factor modulo $q$, even when $j< e$.

Finally $\sec x+\tan x=i(2R(-i e^{ix})-1)$, so the defining exponential generating function gives $E_j=2 i^{j+1}H_j(\zeta)$ for $j\ge1$. The prefactor is another unit. Thus vanishing of $D^jG(\zeta)$ is equivalent to vanishing of $E_j$ in the quotient. For a rational integer this is precisely ordinary divisibility by $q$, by the basis $1,i$. The rational-function congruence at indices $k,k+h$ proves the claim.

## 3. The power of two and assembly

The odd-index coefficients of the exponential generating function belong to $T=\tan x$; the even-index coefficients belong to $S=\sec x$. We need only

```math
2^r\mid E_{2r+1}\quad(r\ge0),\qquad E_{2r}\text{ is odd}\quad(r\ge0).
```

The first assertion starts with $E_1=1$. For $r\ge1$, $T'=1+T^2$ gives

```math
E_{2r+1}=\sum_{j=0}^{r-1}\binom{2r}{2j+1} E_{2j+1} E_{2(r-1-j)+1}.
```

The binomial is even by $(1+x)^{2r}\equiv(1+x^2)^r\pmod2$. The two other factors contribute at least $r-1$ powers of 2 by induction. For the second assertion use $S'=ST$ and $E_0=1$. In the coefficient of $x^{2r-1}/(2r-1)!$ only the degree-one term of $T$ contributes modulo 2, giving $E_{2r}\equiv(2r-1)E_{2r-2}\equiv1$.

Now let $d>2$ divide $E_k$, and let $h=m\varphi(d)$, $m\ge1$. We have $k\ge1$ since $E_0=1$. For each odd prime power $p^e\parallel d$, $\varphi(p^e)\mid\varphi(d)$ by the product formula. Section 2 gives $p^e\mid E_{k+h}$.

If $2^e\parallel d$ with $e\ge1$, the parity result and $E_1=1$ imply that $k$ is odd and at least 3. The totient of $d>2$ is even, so $k+h$ stays odd. Also $h\ge2^{e-1}\ge2(e-1)$ (the latter inequality follows from $2^s\ge2s$ for integers $s\ge0$, by induction starting at $s=1$ and checking zero separately). Therefore $(k+h-1)/2\ge e$, and the first estimate gives $2^e\mid E_{k+h}$. The prime powers are coprime, so their product divides $E_{k+h}$.

Taking $d=E_k$ proves the particular case whenever $E_k>2$; divisibility by 1 is automatic. The only value 2 occurs at $k=3$: the initial terms are $1,1,1,2,5$, and appending a new extremal element of the required type gives an injection of alternating permutations of length $n$ into those of length $n+1$ (append a maximum for an up-step, or increase all old labels by one and append a minimum for a down-step). The excluded modulus really fails: $E_3=2$ and $E_{3+\varphi(2)}=E_4=5$. Including 1, the exact class of positive moduli for this implication is therefore all $d\ne2$.

## Checks

[verify.py](verify.py) (log of the original run: [run.log](run.log)), Python 3 standard library, exact arithmetic: both conjectures for all shifts with indices up to 600 and divisors up to 250, built from the two defining integer triangles; `python3 verify.py`. The script published here differs from the one that produced the log only in that it does not print the git revision.

## Lean

Both conjectures are proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), without `sorry` and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). In both files E n = n!·[xⁿ](sec x + tan x), the definition of A000111 by its exponential generating function.

**Conjecture 1** — [lean/Kurkov1Primary.lean](lean/Kurkov1Primary.lean), for A386381 defined as the main diagonal of the triangle A386363 (`A386381 n = R n n`):

```lean
theorem kurkov1 (d k m : ℕ) (h : d ∣ A386381 k) : d ∣ A386381 (m * d + k)
theorem kurkov1_particular (k m : ℕ) : A386381 k ∣ A386381 (m * A386381 k + k)
```

The file contains [lean/Kurkov1.lean](lean/Kurkov1.lean) (Codex: the block law `Kurkov.block`, b(d+n) ≡ b(d)·b(n) mod d, and `Kurkov.dvd_shift`, for the convolution with an arbitrary integer sequence in place of the zigzag numbers), then the bridge from the triangle to the convolution (`luschny`, `diag_eq_conv`, by a Claude Opus 5.5 instance), then the two theorems.

**Conjecture 2** — [lean/Kurkov2Primary.lean](lean/Kurkov2Primary.lean) (by a Claude Opus 5.5 instance, added on 28 November 2026), in the words of the entry, including its exception:

```lean
theorem oeis_A386381_conj2 :
    (∀ d k m : ℕ, 2 < d → d ∣ zig k → d ∣ zig (m * Nat.totient d + k)) ∧
    (∀ k m : ℕ, k ≠ 3 → zig k ∣ zig (m * Nat.totient (zig k) + k)) ∧
    ¬ zig 3 ∣ zig (1 * Nat.totient (zig 3) + 3)
```

Here `zig n` is the natural number E n. The formal proof follows Sections 2 and 3; the rational functions of Section 2 are replaced by polynomials and evaluated at −i in ℤ[i]/q.

Each file was compiled twice in the same pinned environment (`lake env lean < file>`), by its author and independently; a from-scratch `lake build` of this folder has not been run. The comments in the files cite `PROOF.md`; this is the text above.
