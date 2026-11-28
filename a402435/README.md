# The 2-adic valuation of the factorial-weighted zigzag convolution

**Status (28 November 2026).** The proof is by OpenAI Codex (27 November 2026), found in a research session run by Ivan Grigin, and was reviewed by Claude Fable 5.2 (Anthropic). It was formalised in Lean by Claude Opus 5.5 instances: the main argument by one, and the passage from the defining triangle to the convolution (the Appendix) by another; the combined Lean file was recompiled, and its definition of A402435 compared with the Maple program and the 88 data terms of the entry, by Claude Fable 5.2. There has been no external peer review.

Write $A(n)=\mathrm{A386381}(n)$, $a(n)=\mathrm{A402435}(n)$, and let $s(n)$ count the ones in the binary expansion of $n$. We prove Peter Luschny's conjecture

```math
v_2(A(n))=n+1-a(n)\qquad(n\ge1).
```

For odd $n$, $a(n)=1+s(n)$. For positive even $n$, its values in residue classes $0,2,4,6,8,10,12,14\bmod16$ are respectively $3,3,2,0,3,3,2,1$. Both entries also give $A(0)=a(0)=1$. [A402435](https://oeis.org/A402435/internal), [A386381](https://oeis.org/A386381/internal)

## 1. Isolating the odd coefficients

Work in $\mathbb Q[[x]]$. Put $b_m=A(m+1)$, $p=\sum_{m\ge0} b_m x^m/(m!)^2$, $L y=(xy')'$, and $t=\tan x$. The stated convolution gives $Lp=(\sec x+t)p,\ p(0)=1$: multiply the coefficient of $x^m$ on both sides by $(m!)^2$ and use $\sec x+t=\sum E_jx^j/j!$. This also gives $b_0=b_1=1$.

Write $p=(\cos x)u+v$, where $v$ is its odd part and $u$ is even. The operator $L$ reverses parity. Taking the even and odd parts of the equation, using the product rule and $t'=\sec^2 x$, gives

```math
Lv=u+t v,\qquad Lu=2xtu'+(x+2t)u+t'v .
```

Indeed, $L((\cos x)u)=(\cos x)Lu-2x(\sin x)u'-(x\cos x+\sin x)u$. Substitute $u=Lv-tv$ into the second equation. The product rule for $L(tv)$, together with $t'-t^2=1$ and $t''=2tt'$, yields

```math
L^2v=xLv+2xv'+2v+t\{2x(Lv)'+3Lv-xv\}. \tag{1}
```

The Taylor coefficients $T_r=[x^{2r+1}]t$ have odd denominators. Indeed $T_0=1$ and $(2r+1)T_r=\sum_{i+j=r-1}T_iT_j$ for $r\ge1$. In particular the first four are $1,1/3,2/15,17/315$. All reductions below are in $\mathbb Z_{(2)}$, the rationals with odd denominator.

## 2. An integral recurrence

Normalize the odd coefficients by

```math
W_h=\frac{((2h+1)!)^2}{2^{2h}}[x^{2h+1}]v
     =\frac{A(2h+2)}{2^{2h}},\qquad W_0=1 .
```

For $h\ge0$, set $m=2h+1$. Taking the coefficient of $x^m$ in (1) gives

```math
W_{h+1}=\sum_{r=0}^h C_r(h)W_{h-r},\qquad
 C_0(h)=(h+1)(m^2+1). \tag{2}
```

For $1\le r\le h$, write $d=m-2r$ and $P_r(h)=\prod_{j=0}^{r-1}(h-j)(2(h-j)+1)$. Then

```math
C_r(h)=\frac{P_r(h)^2}{4}\big((2d+1)d^2T_r-T_{r-1}\big). \tag{3}
```

For the coefficient calculation, write $v_d=[x^d]v$. On the left of (1) the coefficient is $(m+2)^2(m+1)^2v_{m+2}$. On the right the coefficient multiplying $v_m$ is $m^2+2m+2+(2m+1)m^2=2(m+1)(m^2+1)$. The coefficient multiplying $v_d$, $d=m-2r< m$, is the parenthesis in (3). Multiplication by $(m!)^2/2^{m+1}$ gives (2)–(3), since $m!/d!=2^r P_r(h)$.

When $r=1$, put $\ell=h-1$, so $d=2\ell+1$. The parenthesis in (3) divided by four is $\ell(4\ell^2+7\ell+4)/3$. Thus $C_1(h)$ has odd denominator. For $r\ge2$ the product of the $r$ consecutive factors $h-j$ is divisible by $r!$. Hence $v_2(C_r(h))\ge 2v_2(r!)-2$, with valuation $+\infty$ for zero. This proves integrality of every coefficient and, by (2) starting from $W_0$, of every $W_h$. For $r\ge4$ the same bound is at least four. Consequently

```math
W_{h+1}\equiv\sum_{r=0}^{3} C_r(h)W_{h-r}\pmod {16}. \tag{4}
```

In this formula extend (3) to $r>h$ when $r\le3$. Its product contains zero, so no initial value with a negative index is needed.

## 3. All even indices from sixteen residue classes

Each of the four coefficients in (4) has period dividing 16 in $h$ modulo 16. For $C_0,C_1$ this follows from their polynomial expressions with odd denominators. For $r=2,3$, the integer polynomial $P_r$ takes even values. Under $h\mapsto h+16$ its change is divisible by 16, and the sum of the old and new values is divisible by four. Thus the change in $P_r^2/4$ is divisible by 16. The remaining factor in (3) is a polynomial with odd denominators.

The following finite certificate lists a periodic solution $w$ to (4). Each last entry is the dot product of the four coefficients with $(w_h,w_{h-1},w_{h-2},w_{h-3})$, using cyclic indices and reducing modulo 16. It is the next row's $w$, including the last-to-first transition.

| $h\bmod16$ | $w_h$ | $C_0$ | $C_1$ | $C_2$ | $C_3$ | dot product |
|---:|---:|---:|---:|---:|---:|---:|
|0|1|2|0|0|0|2|
|1|2|4|0|0|0|8|
|2|8|14|4|15|0|7|
|3|7|8|12|7|3|9|
|4|9|10|0|12|0|10|
|5|10|12|0|12|12|12|
|6|12|6|4|15|0|7|
|7|7|0|12|7|11|9|
|8|9|2|0|0|0|2|
|9|2|4|0|0|0|8|
|10|8|14|4|7|0|7|
|11|7|8|12|15|11|9|
|12|9|10|0|12|0|10|
|13|10|12|0|12|12|12|
|14|12|6|4|7|0|15|
|15|15|0|12|15|3|1|

Since $w_0=W_0=1$, (4) propagates $W_h\equiv w_h\pmod {16}$ to all $h\ge0$. All sixteen entries are nonzero modulo 16. Their valuations, read for $h=0,\dots,7$, are $0,1,3,0,0,1,2,0$ and repeat in the second half. For $n=2h+2$ this gives $v_2(A(n))=n-2+v_2(w_h)=n+1-a(n)$ in all eight even classes.

## 4. All odd indices

Put $U_j=(j!)^2[x^j]u/2^j$ for even $j$. We have $U_0=1$. From $u=Lv-tv$, for $h\ge0$,

```math
U_{2h}=W_h-\sum_{r=0}^{h-1}
 T_r\left(\frac{(2h)!}{2^{r+1}(2h-2r-1)!}\right)^2 W_{h-r-1}. \tag{5}
```

The factorial ratio before dividing by $2^{r+1}$ includes $r+1$ even factors. Thus every $U_{2h}$ has odd denominator. Now $p_{\rm even}=(\cos x)u$ gives, for even $m$,

```math
\frac{b_m}{m!}=\sum_{\substack{0\le j\le m\\j\ {\rm even}}}
 (-1)^{(m-j)/2}\binom mj\frac{2^j}{j!}U_j. \tag{6}
```

By Legendre's formula $v_2(j!)=j-s(j)$, so every term with $j>0$ is even in $\mathbb Z_{(2)}$. The constant-index term is $(-1)^{m/2}$. Therefore $v_2(b_m)=m-s(m)$. For $n=m+1$ odd, $s(n)=s(m)+1$, proving the claimed valuation $n-s(n)$.

The weaker conjecture follows for every $n\ge0$. For odd $n$ the valuation of $A(n)$ is already $n-s(n)$. For positive even $n$, $a(n)\le3$ and $s(n)\ge1$, whence $1+v_2(A(n))=n+2-a(n)\ge n-s(n)$. The case $n=0$ is immediate. [A060818](https://oeis.org/A060818)

## 5. The observed sign modulo four

For $h\ge1$, equation (5) gives $U_{2h}\equiv W_h-h^2 W_{h-1}\pmod2$. Indeed $T_0=1$ and for $r\ge1$ the stripped product contains two consecutive integers $h,h-1$. The table now gives $U_2$ odd, $U_4$ even, and $U_{2^j}$ odd for every $j\ge3$: in the last case $h=2^{j-1}$ is divisible by four, and $w_h$ is odd in every such class.

In (6) the only nonconstant terms that can survive modulo four have $j$ a power of two, because $v_2(2^j/j!)=s(j)$. Such an even $j$ contributes 2 modulo four exactly when its bit is set in $m$ and $U_j$ is odd. The binomial parity criterion follows by factoring $(1+X)^m$ over $\mathbb F_2$ as the product of $1+X^{2^i}$ over the set bits. The positions that count are $1$ and every position from $3$ onwards, with the lowest bit numbered zero. The contribution of position 1 cancels the sign $(-1)^{m/2}$ in (6). We obtain Fav's observation for every even $m\ge0$:

```math
\frac{b_m}{m!}\equiv(-1)^{s(\lfloor m/8\rfloor)}\pmod4 .
```

## Appendix. From the defining triangle to the convolution

Here is a derivation if one starts from the diagonal of the modified Entringer triangle rather than from the convolution in the entry. Denote the triangle by $R(N,k)$. It starts at $R(0,0)=1$; for $N>0$, $R(N,0)=0$, $R(N,1)=R(N-1,N-1)$, and for $2\le k\le N$,

```math
R(N,k)-R(N,k-1)=(N-2)R(N-1,N-k).
```

In particular $R(N,N)=R(N,N-1)$ for $N\ge2$. Write $A(N)=R(N,N)$. [A386363](https://oeis.org/A386363/internal), [A386381](https://oeis.org/A386381/internal)

For $m\ge0$, set $q_m(i)=R(m+2,i+1)$, $0\le i\le m$; thus $q_m(m)=A(m+2)$. We have $q_0=(1)$. For $m\ge1$, summing the row differences gives

```math
q_m=A(m+1)\mathbf1+m S_m q_{m-1},\qquad
 (S_m z)(i)=\sum_{j=1}^i z(m-j).
```

Here $\mathbf1$ is the constant vector of the required length. For $0\le k\le m$, $(S_m\cdots S_{m-k+1}\mathbf1)(i)$ counts length-$k$ lists of distinct elements of $\{1,\ldots,m\}$ whose first entry is at most $i$ and whose inequalities are $<,>,<,\ldots$. The empty list counts once. To prove the induction step, choose the first element $j\le i$, remove it and rank the remaining $m-1$ elements in *decreasing* order. If a second entry is present it must exceed $j$, so its new rank is at most $m-j$. The remaining comparisons in the new ranks again start with $<$. Reversing the ranking and prepending $j$ recovers the original list. This gives exactly $S_m$.

At $i=m$, choosing the underlying $k$-set and then its alternating order gives $\binom mk E_k$, including $k=0$. Unrolling the row recurrence, the term with $k$ operators has scalar factor $m!/(m-k)!$ and seed $A(m-k+1)=b_{m-k}$; for $k=m$ the seed is $q_0=(1)$. Hence $A(m+2)=\sum_{k=0}^m\binom mk^2 k! E_k b_{m-k}$, as used in §1. The standard alternating-permutation exponential generating function is $\sec x+\tan x$. [A000111](https://oeis.org/A000111)

## Checks

[verify.py](verify.py) (log of the original run: [run.log](run.log)) checks the certificate table of Section 3 as printed in this file, the convolution against the diagonal of A386363 and against the b-file of A386381, the recurrence, and the valuation for n up to 1024, in exact arithmetic. It reads the b-file of the entry: download `b386381.txt` from https://oeis.org/A386381/b386381.txt into this folder, then run `python3 verify.py`. The script published here differs from the one that produced the log only in the paths of the two input files.

## Lean

The theorem is proved in full in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/A402435.lean](lean/A402435.lean), without `sorry` and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The definitions follow the entries:

- `R` is the triangle A386363 by the recurrence of its entry, and `A386381 n = R n n` is its main diagonal, the primary definition of A386381;
- `E n` is n!·[xⁿ](sec x + tan x), the zigzag numbers A000111;
- `a402435` is a transcription of the Maple program that defines A402435.

```lean
theorem oeis_A402435_primary (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℤ) ^ (n + 1 - a402435 n) ∣ (A386381 n : ℤ) ∧
      ¬ (2 : ℤ) ^ (n + 2 - a402435 n) ∣ (A386381 n : ℤ)

theorem oeis_A386381_dvd_primary (n : ℕ) :
    (2 : ℤ) ^ (n - (Nat.digits 2 n).sum) ∣ 2 * (A386381 n : ℤ)
```

The first statement says that the 2-adic valuation of A386381(n) is n + 1 − A402435(n) for n ≥ 1, which is the conjecture of the entry. The second is the conjecture recorded in A386381 that A060818(n) = 2^(n − s(n)) divides 2·A386381(n).

The file consists of three parts in one namespace: the main argument (Sections 1–4 of the text, for the sequence `A` given by Luschny's convolution), the bridge `diag_eq_conv : A386381 n = A n` (the Appendix; in the formal proof the theorem of André on alternating permutations is not used, it is replaced by an algebraic identity for the coefficients of sec + tan), and the two final theorems above. It was compiled twice in the same pinned environment (`lake env lean A402435.lean`), by its author and independently; a from-scratch `lake build` of this folder has not been run. The comments in the file cite `PROOF.md`; this is the text above.
