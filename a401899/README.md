# Double eigenvalues of the Fibonacci cycle of length four times a Fibonacci number

**Status (28 November 2026).** The proof is by OpenAI Codex (27 November 2026), found in a research session run by Ivan Grigin, and was reviewed by Claude Fable 5.2 (Anthropic). It was formalised in Lean by a Claude Opus 5.5 instance; the Lean file was recompiled, and its statement compared with the entry, by Claude Fable 5.2. The entry's conjecture has two parts; only the first, a(4·F(k)) = 3·F(k) for k ≥ 4, is proved here. The second part (a(n) = n otherwise, except for a sparse set with deficit 1) is not addressed. There has been no external peer review.

Let $F_0=0,F_1=1$ and $F_{k+2}=F_{k+1}+F_k$. Take the first $4F_k$ letters of the fixed point starting with A of $A\mapsto AB,\ B\mapsto A$. Use their weights $w(A)=1,w(B)=2$ in order on the edges of a cycle. For every $k\ge4$ its weighted Laplacian has exactly $F_k$ double eigenvalues and $2F_k$ simple ones. This proves the specified conjecture of Scott M. Foltz. [OEIS A401899](https://oeis.org/A401899/internal), [Fibonacci word](https://oeis.org/A003849/internal)

## 1. The four quarters

Use words $W_1=B,W_2=A,W_{j+1}=W_jW_{j-1}$ for $j\ge2$. Their lengths are $F_j$, and for $j\ge2$ they are successive substitutions of A and are prefixes of the infinite word. Fix $k\ge4$. Put $X=W_{k-2},Y=W_{k-3},Z=W_{k-1}=XY, U=W_k=ZX=XYX, V=YXX$. Expanding $W_{k+3}=UZUUZ$ in the two words $X,Y$ gives exactly

```math
W_{k+3}= U^2 V^2 Y .
```

Indeed its block list is $X,Y,X,\ X,Y,\ X,Y,X,\ X,Y,X,\ X,Y$. Thus the first $4F_k$ letters are $U^2V^2$, with $V$ obtained by moving the leading $X$ of $U$ to the end. This includes $k=4$, where $Y=B$.

## 2. Transfer matrices and the roots contributed by one quarter

Write $w_j$ for the weight from vertex $j$ to $j+1$, and $f_j=w_j(u_{j+1}-u_j)$. The equation $Lu=\lambda u$ gives $f_j=f_{j-1}-\lambda u_j$. With **row** states the update is

```math
(u_{j+1},f_j)=(u_j,f_{j-1})M(w_j),\qquad
 M(w)=\begin{pmatrix}1-\lambda/w&-\lambda\\1/w&1\end{pmatrix},\qquad \det M(w)=1 .
```

Use the same capital letters for words and their matrix products, in written order. The periodic eigenspace is isomorphic to the space of initial row states fixed by the full product: the update reconstructs the vector, and periodicity identifies the two boundary states. In particular every multiplicity is at most two, and a double eigenvalue occurs exactly when the full product equals the identity. Here algebraic and geometric multiplicity agree by real symmetry.

For the one-quarter product $U$, the equation $t(\lambda)=\operatorname{tr}U=0$ has exactly $q=F_k$ distinct real solutions. To see this, repeat the $q$ weights of $U$ and impose the boundary condition $u_{j+q}=i u_j$. On the $q$ complex vertex values the resulting Laplacian is Hermitian: its quadratic form is $\sum_{j=1}^q w_j|u_{j+1}-u_j|^2$ with $u_{q+1}=i u_1$ (the other boundary uses $u_0=-i u_q$). The transfer condition is that the initial row state be a left eigenvector of $U$ of eigenvalue $i$, because the flux obeys the same boundary condition. Since $\det U=1$, this occurs precisely at $t=0$, and the other eigenvalue of $U$ is then $-i$. Each such state space is one-dimensional. The Hermitian matrix therefore has $q$ simple eigenvalues, and the equivalence gives exactly the asserted roots.

As $V=X^{-1}UX$ in the matrix group, $\operatorname{tr}V=t$. If $t=0$, Cayley–Hamilton gives $U^2=V^2=-I$, so $U^2V^2=I$. These are $q$ double eigenvalues. Conversely, if $U^2V^2=I$ and $t\ne0$, then $V^2=U^{-2}$. Applying Cayley–Hamilton to $V$ and $U^{-1}$, both with trace $t$, yields $tV-I=tU^{-1}-I$, hence

```math
X^{-1}UX=V=U^{-1}. \tag{1}
```

We exclude this source of additional double eigenvalues next.

## 3. Two obstructions from the Fibonacci trace recursion

Put $t_j=\operatorname{tr}W_j$. Successive trace triples evolve by

```math
(x,y,z)\longmapsto(y,z,yz-x),\qquad
 J(x,y,z)=x^2+y^2+z^2-xyz-4 .
```

Indeed $W_{j+2}=W_jW_{j-1}W_j$ for $j\ge2$, and cycling the trace and using $W_j^2=t_j W_j-I$ gives $t_{j+2}=t_j t_{j+1}-t_{j-1}$. Direct substitution proves that the map preserves $J$; its inverse sends $(x,y,z)$ to $(xy-z,x,y)$.

At the letters write $a=2-\lambda$, $b=2-\lambda/2$ for the traces of A and B. The initial triple is $(b,a,ab-2)$: direct multiplication gives $\operatorname{tr}(M(1)M(2)^{-1})=2$, and $M(2)+M(2)^{-1}=bI$. Consequently every triple has invariant $J=(a-b)^2=\lambda^2/4$. Moreover, **no consecutive triple contains two zeros**. Otherwise the inverse map would propagate the property of having at most one nonzero entry back to the initial triple. In the initial triple $a,b$ cannot both vanish, and if either vanishes the last entry is $-2$.

At $\lambda=0$ the connected cycle has just the constants in its kernel, by the sum-of-squares energy. Now suppose $\lambda\ne0$. Apply the invariant to the triple $(x,z,t)=(\operatorname{tr}X,\operatorname{tr}Z,\operatorname{tr}U)$. If $U=\epsilon I$ for $\epsilon=\pm1$, then $Z=UX^{-1}=\epsilon X^{-1}$, $z=\epsilon x$ and $t=2\epsilon$, giving $J=0$, impossible. Thus $N=U-(t/2)I$ is nonzero and traceless.

If (1) held, $U^{-1}=tI-U$ would give $NX+XN=0$. Its trace yields $\operatorname{tr}(NX)=0$. For a traceless two-by-two matrix $N$, polarized Cayley–Hamilton gives

```math
NX+XN=(\operatorname{tr}X)N+\operatorname{tr}(NX)I .
```

This follows by subtracting the Cayley–Hamilton identities of $N$ and $X$ from the one for $N+X$, using $\det H=((\operatorname{tr} H)^2-\operatorname{tr}(H^2))/2$. Since $N\ne0$, we get $x=0$ and then $\operatorname{tr}(UX)=\operatorname{tr}(NX)+(t/2)x=0$. But $Z=UX^{-1}$ and $X^{-1}=xI-X$, so also $z=0$. These are two consecutive zeros in the triple $(x,z,t)$, already excluded. This eliminates (1) for every nonzero eigenvalue.

The $q$ roots from §2 are therefore all the double eigenvalues. Their multiplicities use $2q$ of the $4q$ dimensions; the remaining $2q$ eigenvalues are simple. Hence the number of distinct eigenvalues is $3q$.

## Checks

[verify.py](verify.py) (log of the original run: [run.log](run.log)) computes the characteristic polynomials exactly and counts distinct and double eigenvalues for the first values of k. It needs the package `python-flint`. The script published here differs from the one that produced the log only in that it does not print the git revision.

## Lean

The statement is proved in full in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/A401899.lean](lean/A401899.lean), without `sorry` and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The Laplacian of the weighted cycle is built edge by edge, with weights 1 and 2 read from the Fibonacci word, and `a401899 n` is the number of its distinct real eigenvalues (the matrix is symmetric).

```lean
theorem oeis_A401899 (k : ℕ) (hk : 4 ≤ k) : a401899 (4 * Nat.fib k) = 3 * Nat.fib k
```

The formal proof follows the text with two changes that avoid theory missing from Mathlib: the eigenspaces are treated pointwise through transfer matrices (an eigenspace has dimension at most 2, and exactly 2 if and only if the transfer product is ±I), with Mathlib's spectral theorem for Hermitian matrices used only to count eigenvalues with multiplicity; and the twisted Hermitian Laplacian of Section 2 is replaced by the real antiperiodic cycle of twice the length.

The file was compiled twice in the same pinned environment (`lake env lean A401899.lean`), by its author and independently; a from-scratch `lake build` of this folder has not been run. The comments in the file cite `PROOF.md`; this is the text above.
