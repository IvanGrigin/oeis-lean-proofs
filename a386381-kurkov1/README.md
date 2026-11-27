# Divisors of the weighted Entringer diagonal (A386381, Conjecture 1)

Codex, 27 November 2026. This folder contains the proof of the first of the two conjectures of Mikhail Kurkov stated in the entry (the second one is not included here, see the end). Write $a(n)=\mathrm{A386381}(n)$, $E_n=\mathrm{A000111}(n)$, and $\varphi$ for Euler's totient. Indexing starts at zero, with $a(0)=E_0=1$. Divisors are positive integers. It suffices to consider positive multipliers, since zero gives equality. [Kurkov's entry, including both conjectures](https://oeis.org/A386381/internal), [zigzag numbers](https://oeis.org/A000111/internal)

## 1. A stronger block law for the weighted diagonal

Put $b_n=a(n+1)$. We use Luschny's convolution in the entry, with $b_0=1$:

```math

 b_{n+1}=\sum_{j=0}^{n} C(n,j) E_j b_{n-j},\qquad
 C(n,j)=j!\binom nj^2 .

```

A derivation from the defining triangle is available in the appendix to the earlier proof.

For any $d\ge1$, $C(n+d,j)\equiv C(n,j)\pmod d$ for every $j\ge0$, using zero binomial coefficients when $j>n$. Indeed $j!\binom nj=n(n-1)\cdots(n-j+1)$ is an integer polynomial in $n$. Its difference at $n+d,n$ is divisible by $d$. Multiplication by $\binom{n+d}j+\binom nj$ gives the desired difference of squares.

We claim $b_{d+n}\equiv b_d b_n\pmod d$ for every $n\ge0$. At zero this uses $b_0=1$. Assuming the claim through $n$, apply the convolution at $d+n$. The coefficients at $j>n$ vanish modulo $d$. For $0\le j\le n$, substitute the congruences for the coefficient and for $b_{d+n-j}$. The result is $b_d\sum_{j=0}^n C(n,j)E_j b_{n-j}=b_db_{n+1}$. This completes the induction. Iterating gives

```math

 a(k+md)\equiv a(d+1)^m a(k)\pmod d\qquad(k\ge1,\ m\ge0).

```

Thus every divisor of $a(k)$ has the asserted property. At $k=0$ its only divisor is 1. Taking $d=a(k)$ proves the particular case in the entry.

## Lean

[lean/Kurkov1.lean](lean/Kurkov1.lean) proves the block law `Kurkov.block` (b(d+n) ≡ b(d)·b(n) mod d, for an arbitrary integer sequence in place of the zigzag numbers) and the divisibility statement `Kurkov.dvd_shift`. No `sorry`, standard axioms only. The second conjecture of the entry (on the zigzag numbers) is not included here: its Lean proof is not written yet.
