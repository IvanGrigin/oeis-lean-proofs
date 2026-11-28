# A400474: maximum number of interior points with distinct integer angle multiples of π/n

**Status (28 November 2026).** Found and written by Claude (Anthropic, model Claude Opus 5.5) in a research session run by Ivan Grigin, and formalised in Lean by two Claude Opus 5.5 instances (the combinatorial part by the author of the proof, the geometric Lemma 1 by another); the Lean file was recompiled and its statement compared with this text by Claude Fable 5.2. The site oeis.org could not be reached on that day, so the definition was compared with the text below and not again with the live entry. There has been no external peer review. Checker: [verify.py](verify.py) (needs `sympy`; optional argument: the b-file of the entry), log: [run.log](run.log). [OEIS A400474](https://oeis.org/A400474)

## Statement

For $n \ge 3$, a(n) is the maximum, over all triangles $ABC$, of the number of points $P$ strictly inside $ABC$ such that $\angle APB$, $\angle BPC$, $\angle CPA$ are pairwise distinct integer multiples of $\pi/n$. The triangle's angles are arbitrary reals.

**Theorem.** For all $n \ge 3$, a(n) $= (n^2 - 4n + c)/3$, where $c = 6, -3, 4, 3, 0, -5$ for $n \equiv 0, 1, 2, 3, 4, 5 \pmod 6$.

Measure all angles in units of $\pi/n$. The triangle has angles $A, B, C > 0$ with $A + B + C = n$. Write $p = \lfloor A \rfloor$, $q = \lfloor B \rfloor$, $r = \lfloor C \rfloor$.

## Lemma 1 (interior points ↔ angle triples)

Let $\Phi(P) = (\angle BPC, \angle CPA, \angle APB) =: (x, y, z)$ (units of $\pi/n$). Then $\Phi$ is a bijection from the open triangle onto

```math
\mathcal T = \{(x, y, z) : x + y + z = 2n,\ A < x < n,\ B < y < n,\ C < z < n\}.
```

*Proof.*

**$\Phi$ maps into $\mathcal T$.** Let $P$ be interior.

- *The sum is $2n$.* The ray from $A$ through $P$ leaves the triangle through a point $D$ strictly inside side $BC$, with $P$ strictly between $A$ and $D$. Hence $\angle APB = n - \angle BPD$, $\angle APC = n - \angle DPC$, and $\angle BPD + \angle DPC = \angle BPC$. So $x + y + z = 2n$.
- *Each angle is less than $n$.* $P$ does not lie on line $BC$, so $x < n$. The same holds for $y$ and $z$.
- *Each angle exceeds the opposite angle of the triangle.* Let the ray $BP$ meet $AC$ at $E$. By the exterior-angle theorem twice, $\angle BPC = \angle PEC + \angle PCE > \angle BEC = \angle BAE + \angle ABE > \angle BAC$. So $x > A$, and likewise $y > B$, $z > C$.

**$\Phi$ is injective.** Suppose $\Phi(P) = \Phi(P')$. The points $Q$ on $A$'s side of $BC$ with $\angle BQC = x$ form an arc of a circle $\omega_1$ through $B$ and $C$. Likewise the points on $B$'s side of $CA$ with $\angle CQA = y$ lie on a circle $\omega_2$ through $C$ and $A$. Both $P$ and $P'$ lie on $\omega_1 \cap \omega_2$, and both differ from $C$.

If $\omega_1 = \omega_2$, this circle passes through $A$, $B$, $C$. Then $\angle BPC = A$ by the inscribed angle theorem, which contradicts $x > A$. So $\omega_1 \ne \omega_2$, and two distinct circles through $C$ meet in at most one further point. Hence $P = P'$.

**$\Phi$ is surjective.** $\Phi$ is continuous on the open triangle $\Delta^\circ$, and it is injective. Its values lie in the plane $x + y + z = 2n$, which is 2-dimensional. By invariance of domain, $\Phi(\Delta^\circ)$ is open in $\mathcal T$.

$\Phi(\Delta^\circ)$ is also closed in $\mathcal T$. Let $P_i \in \Delta^\circ$ with $\Phi(P_i) \to t \in \mathcal T$. Pass to a subsequence with $P_i \to Q$ in the closed triangle. If $Q$ were on the boundary, the limit would leave $\mathcal T$:

- $Q$ inside side $BC$ gives $x \to n$; sides $CA$ and $AB$ similarly give $y \to n$ and $z \to n$.
- $Q = A$ gives $x = \angle BP_iC \to \angle BAC = A$. This angle is continuous at $A$ because $A \ne B, C$. Similarly $Q = B$ gives $y \to B$, and $Q = C$ gives $z \to C$.

Each of these limits violates a strict inequality of $\mathcal T$, so $Q \in \Delta^\circ$ and $t = \Phi(Q)$.

$\mathcal T$ is convex, hence connected. $\Phi(\Delta^\circ)$ is nonempty, open and closed in $\mathcal T$, so $\Phi(\Delta^\circ) = \mathcal T$. ∎

(This is the proof sketch in the entry's comment, completed by invariance of domain in place of the arc-continuity argument.)

## Lemma 2 (reduction to integer triples)

For an integer $X$: $A < X$ iff $X \ge p + 1$. Put $u = n - x$, $v = n - y$, $w = n - z$. By Lemma 1, the counted points correspond bijectively to ordered triples $(u, v, w)$ of **pairwise distinct positive integers** with $u + v + w = n$ and

```math
u \le n - 1 - p,\qquad v \le n - 1 - q,\qquad w \le n - 1 - r.
```

Let $N(p, q, r)$ be their number. The feasible floor triples are exactly:

- $p + q + r = n$ with $p, q, r \ge 1$ (all angles integral);
- $p + q + r = n - 1$ with $p, q, r \ge 0$;
- $p + q + r = n - 2$ with $p, q, r \ge 0$.

The reason: the fractional parts of $A, B, C$ sum to an integer in $\{0, 1, 2\}$, and fractional parts $1/3$ or $2/3$ realise every pattern. This is the set the entry's program searches.

## Lemma 3 (inclusion–exclusion)

Let $\mathcal D$ be the set of ordered triples of distinct positive integers with sum $n$. Then

```math
|\mathcal D| = T(n) := \binom{n-1}{2} - 3\left\lfloor \tfrac{n-1}{2} \right\rfloor + 2\,[3 \mid n].
```

This is all ordered positive triples, minus three times the triples with two coordinates equal, plus twice the constant triple. Moreover

```math
N(p, q, r) = T(n) - E(p) - E(q) - E(r),\qquad E(p) = \#\{(u,v,w) \in \mathcal D : u \ge n - p\} = \sum_{k=3}^{p} g(k),
```

```math
g(k) = (k - 1) - [k \text{ even}] - 2\,[2k \ge n+1] + 2\,[3k = 2n].
```

*Proof.*

**The three excluded sets are disjoint.** Suppose $u \ge n - p$ and $v \ge n - q$. Then $u + v \ge 2n - (p + q) \ge n + 1$, because $p + q \le n - 1$ in every feasible case: $p + q = s - r \le n - 1$ when $s \le n - 1$, and $p + q = n - r \le n - 1$ when $s = n$ (then $r \ge 1$). This contradicts $u + v = n - w \le n - 1$. The other pairs are symmetric.

**Counting $E(p)$.** Put $k = n - u = v + w$. Distinct positive $v, w$ force $k \ge 3$, and $u \ge n - p$ means $k \le p$. For fixed $k$ we count the ordered pairs $(v, w)$ with $v + w = k$, $v, w \ge 1$, $v \ne w$, $v \ne u$, $w \ne u$, where $u = n - k$:

- there are $k - 1$ pairs with $v + w = k$;
- the event $v = w$ has $[k \text{ even}]$ pairs;
- each of $v = u$ and $w = u$ has $[1 \le n - k \le k - 1] = [2k \ge n+1]$ pairs;
- every pairwise (and the triple) intersection is $v = w = u$, which has $[3k = 2n]$ pairs.

Inclusion–exclusion gives the stated $g(k)$. ∎

`verify.py` checks $g$ against direct enumeration for $n \le 200$. It checks the identity for $N(p, q, r)$ against the entry's own counting routine, for every feasible $(p, q, r)$ with $n \le 40$.

## Lemma 4 (only $p + q + r = n - 2$ matters; the main term is convex)

Since $g \ge 0$ (it counts pairs), $E$ is nondecreasing. Every feasible triple with sum $n - 1$ or $n$ dominates, coordinatewise, a triple with sum $n - 2$ and all coordinates $\ge 0$. Hence

```math
\text{a}(n) = T(n) - \min\{E(p) + E(q) + E(r) : p + q + r = n - 2,\ p, q, r \ge 0\}.
```

Let $G(k) = k - 1 - [k \text{ even}]$. It is nondecreasing: $0, 0, 2, 2, 4, 4, \dots$. Let

```math
E_0(p) = \sum_{k \le p} G(k) = \frac{p(p-1)}{2} - \left\lfloor \frac p2 \right\rfloor,
```

which is convex. Let $k_0 = \lceil (n+1)/2 \rceil$. Every $k < k_0$ satisfies $k < (n+1)/2 \le 2n/3$ (the last step needs $n \ge 3$). So $[2k \ge n+1] = [3k = 2n] = 0$ for $k < k_0$, while $[3k = 2n] \ge 0$ always. Hence:

- $E(p) = E_0(p)$ for $p < k_0$;
- $E(p) \ge E_0(p) - 2(p - k_0 + 1)$ for $p \ge k_0$.

## Lemma 5 (the balanced floors are optimal)

Write $n - 2 = 3t + \rho$ with $0 \le \rho \le 2$. The minimum in Lemma 4 equals $(3 - \rho)E_0(t) + \rho E_0(t+1)$, attained by $\{p, q, r\} = \{t, t, t\}, \{t, t, t+1\}, \{t, t+1, t+1\}$.

*Proof.* For $3 \le n \le 8$, exhaustive enumeration in `verify.py` settles it (it covers $n \le 400$). Let $n \ge 9$, and take $(p, q, r)$ with sum $n - 2$.

**Case 1: all coordinates are below $k_0$.** Then $E = E_0$. Suppose $p \ge q + 2$. Moving a unit from $p$ to $q$ changes the sum by $G(q+1) - G(p) \le 0$, and it keeps all coordinates below $k_0$. Repeating reaches the balanced triple.

**Case 2: some coordinate, say $p$, is at least $k_0$.** Only one can be, since $2k_0 > n - 2$. Always move to the current smaller of the other two coordinates; call it $q$. Then

```math
q \le \frac{n - 2 - p}{2} \le \frac{n-5}{4}.
```

Moving a unit from $p$ to $q$ changes $E_0(p) + E_0(q)$ by $G(q+1) - G(p) \le q - (p - 2) \le \frac{n-5}{4} - \frac{n-3}{2} = -\frac{n-1}{4} \le -2$.

Repeat this $p - k_0 + 1$ times. Before each move $p \ge k_0$ still holds, so the bound on $q$ still holds. The process ends at $p^* = k_0 - 1$, with $q^* + r^* = n - 1 - k_0 < k_0$. Hence

```math
E(p) + E(q) + E(r) \ge E_0(p) - 2(p - k_0 + 1) + E_0(q) + E_0(r) \ge E_0(p^*) + E_0(q^*) + E_0(r^*),
```

and the final triple is in Case 1. ∎

## Proof of the Theorem

By Lemmas 2–5, for $n - 2 = 3t + \rho$:

```math
\text{a}(n) = \binom{n-1}{2} - 3\left\lfloor \tfrac{n-1}{2} \right\rfloor + 2[3 \mid n] - (3 - \rho)E_0(t) - \rho E_0(t+1).
```

Fix $n = 12j + i$ with $0 \le i \le 11$. Then $t = 4j + t_0$ with $t_0$ depending only on $i$, so the parities of $t$ and $t+1$ and all floors are fixed. The right side becomes a polynomial of degree 2 in $j$.

`verify.py` checks with sympy that it equals $(n^2 - 4n + c)/3$ identically in $j$, for each of the 12 classes. Independently, two quadratics that agree at three values of $j$ are equal, and the script also checks equality numerically for all $n \le 2000$. ∎

Example: $n = 9$ gives $t = 2$, $\rho = 1$, and $T(9) = 28 - 12 + 2 = 18$. So a(9) $= 18 - 2E_0(2) - E_0(3) = 18 - 0 - 2 = 16$, as in the entry.

Remark: the maximisers have balanced floors $t, t, t+\{0, 1\}$ and non-integral angles. This matches the entry's comment that the equilateral triangle is not optimal for $n = 180$. There $n - 2 = 178 = 3 \cdot 59 + 1$, so the floors are $59, 59, 60$, as for the angles $59.7°, 59.7°, 60.6°$ in the entry.

## Lean

The Theorem is proved in full in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/A400474.lean](lean/A400474.lean), without `sorry` and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The plane is ℂ, a triangle is three points with non-zero signed area `cr (B - A) (C - A)`, the interior is the set of positive barycentric combinations, and angles are Mathlib's `EuclideanGeometry.angle`:

```lean
def Pts (n : ℕ) (A B C : ℂ) : Set ℂ :=
  {P | P ∈ Interior A B C ∧ ∃ i j k : ℕ, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    EuclideanGeometry.angle A P B = i * Real.pi / n ∧
    EuclideanGeometry.angle B P C = j * Real.pi / n ∧
    EuclideanGeometry.angle C P A = k * Real.pi / n}

noncomputable def a (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A B C : ℂ, cr (B - A) (C - A) ≠ 0 ∧ (Pts n A B C).ncard = m}

theorem a_eq (n : ℕ) (hn : 3 ≤ n) : 3 * (a n : ℤ) = (n : ℤ) ^ 2 - 4 * n + c n
```

with c n = 6, −3, 4, 3, 0, −5 for n ≡ 0, …, 5 (mod 6). The theorem `a400474` states the two halves separately: the bound for every triangle, and a triangle that attains it.

The formal proof of Lemma 1 does not follow the text: invariance of domain is not in Mathlib, so the bijection between interior points and angle triples is obtained without topology, from an explicit identity relating the barycentric coordinates of P to cot A − cot ∠BPC, and from an explicit point for surjectivity. Lemmas 2–5 are formalised as in the text (`main`).

The file was compiled twice in the same pinned environment (`lake env lean A400474.lean`), by its author and independently; a from-scratch `lake build` of this folder has not been run. The comments in the file cite `PROOF.md`; this is the text above. The first 464 lines are the earlier file for the combinatorial part; its header, which says that Lemma 1 is not formalised, is superseded by the rest of the file.
