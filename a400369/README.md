# A400369: a(k) ≤ a(n) + 1 for all k < n

**Status (28 November 2026).** Found, written and formalised in Lean by Claude (Anthropic, model Claude Opus 5.5) in a research session run by Ivan Grigin; the Lean file was recompiled and its statement compared with the OEIS entry by a second instance (Claude Fable 5.2). There has been no external peer review, and no literature search beyond the entry. Checker: [verify.py](verify.py), log: [run.log](run.log). [OEIS A400369](https://oeis.org/A400369)

A400369(n) = a(n) is the least number of vertices of a simple graph with exactly $n$ triangles ($n \ge 1$). The entry states (von Brömssen): "It appears that a(n) ≥ a(k) − 1 for all k < n."

**Theorem.** For all integers $1 \le k < n$: a(k) ≤ a(n) + 1.

The Theorem is a consequence of the following statement, and in fact equivalent to it.

**Proposition.** Let $a \ge 3$ and $C(a,3) \le k < C(a+1,3)$. Then some graph on $a+2$ vertices has exactly $k$ triangles.

*Proposition ⇒ Theorem.* Let $m = $ a(n). A graph on $m$ vertices has at most $C(m,3)$ triangles, so $k < n \le C(m,3)$. Let $a$ be the largest integer with $C(a,3) \le k$. Then $a \ge 3$ (since $k \ge 1$) and $a \le m-1$. The Proposition gives a graph on $a + 2 \le m + 1$ vertices with $k$ triangles. ∎

(Conversely, the Theorem applied with $n = C(a+1,3)$, where a(n) $= a+1$, gives the Proposition. So nothing is lost.)

## The family $K_a + v + w$

Take $K_a$ and two new adjacent vertices $v$ and $w$. Let $v$ be joined to a set $S$ and $w$ to a set $S'$, both in $K_a$, with $|S| = b$, $|S'| = c$, $|S \cap S'| = t$. The triangles are:

- those inside $K_a$;
- $v$ with a pair from $S$;
- $w$ with a pair from $S'$;
- $vw$ with a common neighbour.

The total is

```math
C(a,3) + C(b,2) + C(c,2) + t.
```
Such sets exist iff $0 \le c \le b \le a$ (WLOG) and $\max(0, b+c-a) \le t \le c$. So the Proposition holds for every $k = C(a,3) + r$ with $r$ in some interval

```math
J(b,c) = \big[\,C(b,2) + C(c,2) + \max(0, b+c-a),\ \ C(b,2) + C(c,2) + c\,\big].
```
**Lemma.** For $a \ge 61$, the intervals $J(b,c)$ cover $[0, C(a,2) - 1]$.

*Proof.* Let $h = \lfloor a/2 \rfloor$.

**Step A (lower range).** For $c \le b \le h$ we have $b + c \le a$, so $J(b,c) = [C(b,2) + C(c,2),\ C(b,2) + C(c+1,2)]$. For fixed $b$ these chain over $c = 0, \dots, b$ into $[C(b,2), b^2]$. Consecutive $b$ overlap, because $C(b+1,2) \le b^2 + 1$. Hence $[0, h^2]$ is covered.

**Step B (upper range).** Fix $u$ with $a \le u$ and $2a - u \ge 3$, and for $w \equiv u \pmod 2$ put $b = (u+w)/2$ and $c = (u-w)/2$. Then $b + c = u \ge a$, and

```math
P(u,w) := C(b,2) + C(c,2) = \frac{u^2 + w^2}{4} - \frac u2,\qquad J(b,c) = [P + u - a,\ P + c].
```
Let $W$ be the largest $w \equiv u \pmod 2$ with $w \le \lfloor (2a-u)/3 \rfloor + 2$. For $w \le W$ the pair $(b,c)$ is admissible:

- $w \le 2a - u$ gives $b \le a$ and $c \ge u - a$;
- $w \le u$ gives $c \ge 0$.

Going from $w$ to $w+2$ (so $b \mapsto b+1$, $c \mapsto c-1$) raises $P$ by $w + 1$. The next interval starts no later than one past the end of the current one iff $3w \le 2a - u$, which holds for all $w \le W - 2$. So, with $w_0 = u \bmod 2$, the intervals for $w = w_0, w_0 + 2, \dots, W$ cover

```math
[s_u, e_u],\qquad s_u = \frac{u^2 + w_0^2}{4} + \frac u2 - a,\qquad e_u = \frac{u^2 + W^2}{4} - \frac W2.
```
**Joining the pieces.**

- *Start.* $s_a = a^2/4 - a/2$ for even $a$, and $s_a = ((a-1)/2)^2$ for odd $a$. Either way $s_a \le h^2 + 1$, so the $u = a$ block meets Step A.

- *Consecutive blocks.* Multiplying by 4, the condition $s_{u+1} \le e_u + 1$ is equivalent to $4(u-a) + w_0'^2 \le (W-1)^2$, where $w_0' = (u+1) \bmod 2$. Since $W \ge F := \lfloor (2a-u)/3 \rfloor \ge 1$, it suffices that

```math
4(u-a) + 1 \le (F - 1)^2. \qquad (*)
```
- *End.* Let $U$ be the least $u$ with $u^2 \ge 2a^2 - 2a - 3$. Since $W^2/4 - W/2 \ge -1/4$, we get $e_U \ge U^2/4 - 1/4 \ge C(a,2) - 1$. Also $U \le \sqrt2\, a + 1$, so $2a - U \ge 3$ for $a \ge 7$.

So it remains to prove $(*)$ for $a \le u \le U - 1$. Such $u$ satisfy $u^2 < 2a^2$. Using $\sqrt2 - 1 < 5/12$ and $2 - \sqrt2 > 7/12$:

```math
4(u-a) + 1 < \tfrac53 a + 1,\qquad F - 1 > \frac{2a - u - 2}{3} - 1 > \frac{7a}{36} - \frac53 > 0.
```
Now $(7a/36 - 5/3)^2 \ge \frac53 a + 1$ is equivalent to $49a^2 - 3000a + 2304 \ge 0$, which holds for $a \ge 61$ (the larger root is about 60.4). ∎

## Small $a$

For $3 \le a \le 400$, `verify.py` computes the exact union of all intervals $J(b,c)$. The only uncovered values $r \in [0, C(a,2))$ are

| $a$ | 9 | 10 | 11 | 15 | 19 | 21 |
|---|---|---|---|---|---|---|
| $r$ | 32 | 44 | 52 | 103 | 161 | 203 |

For each of these six, an explicit graph on $a + 2$ vertices with exactly $C(a,3) + r$ triangles is listed in `verify.py`, as the missing edges of $K_{a+2}$, and its triangle count is verified. With the Lemma for $a \ge 61$, this proves the Proposition, and hence the Theorem, for all $a \ge 3$.

Additional checks:

- The explicit Step A/B construction alone covers $[0, C(a,2))$ for $60 \le a \le 1200$.
- Inequality $(*)$ in its exact floor form holds for $60 \le a \le 20000$.
- The family's triangle formula is verified on actual graphs for $a \le 24$.

## Check of the entry's data

`verify.py` computes the isomorphism classes of graphs on up to 7 vertices from scratch: 1, 2, 4, 11, 34, 156, 1044, the known counts. It then computes the exact sets of triangle counts on up to 8 vertices, so:

- the 44 data terms with a(n) ≤ 8 are confirmed exactly;
- the remaining 48 terms ($n \le 92$) are confirmed to be ≥ 9.

For each of those 48, an explicit graph with a(n) vertices and $n$ triangles was found. So the 25 terms equal to 9 are exact. The 23 terms equal to 10 are confirmed as upper bounds and as ≥ 9; excluding 9-vertex graphs for them is not rechecked here (that needs all 274668 graphs on 9 vertices). The Theorem itself does not depend on these values.

## Lean

The Theorem is proved in full in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/A400369.lean](lean/A400369.lean), without `sorry` and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); `native_decide` is not used.

```lean
noncomputable def a400369 (n : ℕ) : ℕ :=
  sInf {m | ∃ G : SimpleGraph (Fin m), (G.cliqueFinset 3).card = n}

theorem main (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) : a400369 k ≤ a400369 n + 1
```

The formal proof follows the text: the covering Lemma for a ≥ 61 (`cover_nat`), the family K_a + v + w with its triangle count (`fam_card`), and for 3 ≤ a ≤ 60 a check by kernel `decide` (`checkAll_true`) together with the six exceptional graphs, whose triangle counts are also computed by `decide`. Because of these kernel computations the file takes much longer to compile than a usual Mathlib file (tens of minutes). It was compiled twice in the same pinned environment (`lake env lean A400369.lean`), by its author and independently; a from-scratch `lake build` of this folder has not been run.
