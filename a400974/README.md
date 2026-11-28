# A400974: the central 2-dense sublist has A001511(n) · A384230(n) terms

**Status (28 November 2026).** Found and written by Claude (Anthropic, model Claude Opus 5.5) in a research session run by Ivan Grigin, and formalised in Lean by two Claude Opus 5.5 instances; the Lean file was recompiled, and its definitions compared with the Mathematica programs of the entries A400974 and A279387, by Claude Fable 5.2. There has been no external peer review. Checker: [verify.py](verify.py), log: [run.log](run.log). [OEIS A400974](https://oeis.org/A400974), [OEIS A384230](https://oeis.org/A384230)

**What is proved, and with which definition.** The entry A400974 conjectures a(n) = A001511(n)·A384230(n). A400974 is defined by its Mathematica program. A384230 is described in its entry in words and pictures (subparts of the symmetric representation of σ(n)); the only formal definition of subparts in the OEIS is the program of H. F. W. Hoft in A279387, which works on the widths. The theorem is proved for A384230 defined by that program applied to the central part. The geometric reading through cells between Dyck paths (points G(ii) and G(iii) below) is an interpretation that is checked by computer but not proved, and it is not part of the formal statement.

## Statement

For $n \ge 1$ let $d_1 < \dots < d_\tau$ be the divisors of $n$. Cut the list between $d_i$ and $d_{i+1}$ whenever $d_{i+1} > 2d_i$. The pieces $S_1 < \dots < S_t$ are the **2-dense sublists**. A400974(n) is $|S_{(t+1)/2}|$ if $t$ is odd, and 0 if $t$ is even. This matches the Mathematica program in the entry, which uses `Split[Divisors[n], #2 <= 2 #&]`.

A001511(n) $= m+1$, where $n = 2^m q$ with $q$ odd.

A384230(n) is the number of subparts in the central part of the symmetric representation of $\sigma(n)$. Definition W below makes this precise.

**Theorem.** For every $n \ge 1$, A400974(n) = A001511(n) · A384230(n), with A384230 as in Definition W. Along the way we prove the "Observation" of A384230 for all $n$: A384230(n) equals the number of odd terms of the central 2-dense sublist, and it is 0 when no central sublist exists.

The section "From the diagram to Definition W" separates what is proved about the geometry from what is checked by computer or taken as the definition.

## Definition W (width model)

Let $r = r(n)$ be the largest integer with $r(r+1)/2 \le n$ (A003056). So $r(r+1) \le 2n < (r+1)(r+2)$.

For $1 \le k \le r$ let $T(k) = $ A237048(n,k). By definition, $T(k) = 1$ iff [$k$ odd and $k \mid n$] or [$k$ even and $k \mid n - k/2$]; otherwise $T(k) = 0$.

Put $w_0 = 0$ and $w_k = \sum_{j \le k} (-1)^{j+1} T(j)$ for $1 \le k \le r$. This is row $n$ of A249223. Row $n$ of A262045 is the palindrome

```math
u = (u_1, \dots, u_{2r}) = (w_1, \dots, w_r, w_r, \dots, w_1),
```

so $u_p = w_p$ for $p \le r$ and $u_p = w_{2r+1-p}$ for $p > r$. By A262045, $u_p$ is the width of the region between the Dyck paths $n-1$ and $n$ along the $p$-th leg.

- A **part** is a maximal run of consecutive positions $p$ with $u_p > 0$.
- The **central part** is the part that contains positions $r$ and $r+1$. It exists iff $w_r > 0$.
- For $j \ge 1$, a **subpart of layer $j$** of a part $P$ is a maximal run of consecutive positions $p \in P$ with $u_p \ge j$.
- **A384230(n)** is the total number of subparts, over all layers, of the central part. It is 0 if there is no central part.

*Agreement with the OEIS programs.* Hoft's Mathematica program in A279387 does the following. It deletes repeated consecutive widths and the doubled centre (A341969); neither changes any run. It then takes a part, records one subpart at the level `ft` of its first entry, splits it at the entries equal to `ft`, and recurses on the pieces.

Steps of $w$ lie in $\{-1, 0, 1\}$ (Lemma 2). Once repeats are deleted, consecutive entries therefore differ by exactly 1. Every part starts with the entry 1, because the entry before it is 0 or it starts the row. Suppose a processed list is a maximal run of level `ft` whose minimum is its first entry `ft`. Then each piece is a maximal run of entries $\ge$ `ft`+1. Each piece is preceded by an entry `ft`, so it starts with `ft`+1, which is its minimum. By induction, the program visits each maximal run of level $j$ in each part exactly once and records it at level $j$. So its count is exactly the count in Definition W.

`verify.py` also reproduces the OEIS data of A384230 (87 terms), A279387 (97 terms) and A280940 (62 terms) with this definition.

## Lemma 1 (doubling chains)

For each odd divisor $o$ of $n$, the chain $C_o = \{o, 2o, \dots, 2^m o\}$ lies inside a single 2-dense sublist. Hence every 2-dense sublist $S$ satisfies $|S| = (m+1) \cdot \#\{\text{odd } d \in S\}$.

*Proof.* Let $0 \le i < m$. Every pair of consecutive divisors $e < e'$ with $2^i o \le e < e' \le 2^{i+1} o$ satisfies $e' \le 2^{i+1} o \le 2e$, so the list is not cut between them. Hence $C_o$ lies in one sublist. The chains $C_o$ partition the divisors of $n$, since $d = 2^i o$ uniquely. Each chain has $m+1$ elements, exactly one of them odd. So every sublist is a disjoint union of whole chains, and the formula follows. ∎

**Corollary 1.** If $t$ is odd and $C = S_{(t+1)/2}$, then A400974(n) $= (m+1) \cdot \#\{\text{odd } d \in C\}$. If $t$ is even, A400974(n) $= 0$. So the Theorem is equivalent to the Observation: A384230(n) $= \#\{\text{odd } d \in C\}$ when $t$ is odd, and A384230(n) $= 0$ when $t$ is even.

## Lemma 2 (the widths)

Let $1 \le k \le r$.

(a) $T(k) = 1$ iff $k$ is an odd divisor of $n$, or $k = 2n/d$ for an odd divisor $d$ of $n$.

(b) Every odd divisor $d$ of $n$ satisfies exactly one of $d \le r$ and $2n/d \le r$.

(c) For $0 \le k \le r$: $w_k = f(k)$, where $f(k) := \#\{e \mid n : k/2 < e \le k\}$. In particular $w_k \ge 0$.

(d) $w_k - w_{k-1} = T(k)$ for odd $k$ and $-T(k)$ for even $k$. So each step is in $\{-1, 0, 1\}$, and $w_k \ne w_{k-1}$ iff $T(k) = 1$.

*Proof.*

(a) For odd $k$ this is the definition. For even $k$: $k \mid n - k/2$ iff $n - k/2 = sk$ for an integer $s$, iff $2n = k(2s+1)$.

- If this holds, $d = 2s+1 = 2n/k$ is odd. It divides $2n$, hence divides $n$, and $k = 2n/d$.
- Conversely, if $k = 2n/d$ with $d$ odd and $d \mid n$, then $n - k/2 = k(d-1)/2$ is a multiple of $k$.

(Here $k \le r$ gives $n - k/2 > 0$. Also, $2n/d = 2(n/d)$ is always even.)

(b) Suppose both hold. Then $2n = d \cdot (2n/d) \le r^2 < r(r+1) \le 2n$, which is impossible.

Suppose neither holds. Then $d, 2n/d \ge r+1$. They differ, because $d$ is odd and $2n/d$ is even. So $2n \ge (r+1)(r+2) > 2n$, which is impossible.

(c) The case $k = 0$ is trivial, so let $k \ge 1$. Use the chains of Lemma 1. For fixed odd $o$, the intervals $(k/2^{i+1}, k/2^i]$ for $i \ge 0$ are disjoint and cover $(0, k]$. So at most one $2^i o$ ($i \ge 0$) lies in $(k/2, k]$, and one does iff $o \le k$. When it exists, that $i$ satisfies $i \le m$ iff $2^m o > k/2$, i.e. iff $2^{m+1} o > k$. Therefore

```math
f(k) = \#\{\text{odd } o \mid n : o \le k\} - \#\{\text{odd } o \mid n : 2^{m+1} o \le k\}.
```

The map $o \mapsto o' = q/o$ is a bijection of the odd divisors, and $2^{m+1} o = 2n/o'$. So the second count equals $\#\{\text{odd } d \mid n : 2n/d \le k\}$.

On the other side, by (a), $\sum_{j \le k,\, j \text{ odd}} T(j) = \#\{\text{odd } d \le k\}$. Also, $\sum_{j \le k,\, j \text{ even}} T(j) = \#\{\text{odd } d : 2n/d \le k\}$, because $d \mapsto 2n/d$ is injective. Hence $w_k = f(k)$.

(d) This is the definition of $w$ together with $T \in \{0, 1\}$. ∎

(Hoft proved (c) in a link from A249223. The proof above is self-contained.)

## Lemma 3 (central part = central sublist)

Write $\mu_i = \min S_i$ and $M_i = \max S_i$.

(a) For $k \ge 1$: $f(k) > 0$ iff $\mu_i \le k \le 2M_i - 1$ for some $i$. The intervals $[\mu_i, 2M_i - 1]$ and $[2M_i, \mu_{i+1} - 1]$ ($i < t$), together with $[2M_t, \infty)$, partition $[1, \infty)$.

(b) $S_{t+1-i} = \{n/d : d \in S_i\}$. In particular $\mu_{t+1-i} = n/M_i$.

(c) $w_r > 0$ iff $t$ is odd. If $t$ is odd, let $c = (t+1)/2$, $C = S_c$ and $a = \mu_c$. Then $C$ is the set of divisors in $[a, n/a]$, and $a \le r \le 2n/a - 1$. Moreover $w_{a-1} = 0$ and $w_k > 0$ for $a \le k \le r$.

*Proof.*

(a) First let $\mu_i \le k \le 2M_i - 1$, and let $e$ be the largest element of $S_i$ with $e \le k$.

- If $e = M_i$, then $e \le k < 2e$.
- Otherwise the next element $e^+$ of $S_i$ satisfies $k < e^+ \le 2e$.

Either way $e \in (k/2, k]$, so $f(k) \ge 1$.

Next let $2M_i \le k \le \mu_{i+1} - 1$, or $k \ge 2M_t = 2n$. No divisor lies strictly between $M_i$ and $\mu_{i+1}$, so every divisor $e \le k$ has $e \le M_i \le k/2$, and $f(k) = 0$.

The intervals partition $[1, \infty)$ because $\mu_1 = 1$ and $\mu_{i+1} > 2M_i$.

(b) $d \mapsto n/d$ reverses the list of divisors. It maps a consecutive pair $(e, e')$ to the consecutive pair $(n/e', n/e)$, and $e' > 2e$ iff $n/e > 2(n/e')$. So cuts go to cuts, and the sublists are reversed.

(c) Suppose $t$ is even, and let $h = t/2$. By (b), $\mu_{h+1} = n/M_h$. Put $e = M_h$ and $e' = n/e$. There is a cut, so $e' > 2e$, hence $e' \ge 2e+1$.

- $2e(2e+1) \le 2ee' = 2n$, so $2e \le r$ by the definition of $r$.
- $e'(e'+1) \ge e'(2e+2) > 2ee' = 2n$, so $r \le e' - 1$.

So $r$ lies in the gap $[2M_h, \mu_{h+1} - 1]$, and $w_r = f(r) = 0$ by (a) and Lemma 2(c).

Now suppose $t$ is odd. By (b) with $i = c$: $a M_c = n$, so $C = \{d \mid n : a \le d \le n/a\}$.

- Since $a \le M_c$ we have $a^2 \le n$, so $a(a+1) \le 2a^2 \le 2n$, which gives $a \le r$.
- Since $M_c^2 \ge n$ we have $r^2 < r(r+1) \le 2n \le 4M_c^2$, so $r < 2M_c$, i.e. $r \le 2M_c - 1 = 2n/a - 1$.

Hence $[a, r] \subseteq [\mu_c, 2M_c - 1]$, and $w_k = f(k) > 0$ there. If $a > 1$, then $a - 1$ lies in the gap $[2M_{c-1}, \mu_c - 1]$, so $w_{a-1} = 0$. If $a = 1$, then $w_0 = 0$. ∎

**Corollary 3.** The central part exists iff the central sublist exists. When $t$ is even, both sides of the Theorem are 0. When $t$ is odd, the central part occupies exactly the positions $a, \dots, 2r+1-a$ of $u$: those positions are positive, $u_{a-1} = u_{2r+2-a} = w_{a-1} = 0$ (or the row ends there).

## Lemma 4 (subparts of the central part are the steps)

If $w_r > 0$ and $a$ is as in Lemma 3, then

```math
\text{A384230}(n) = \#\{k \in [a, r] : w_k \ne w_{k-1}\} = \#\{k \in [a, r] : T(k) = 1\}.
```

*Proof.* Fix $j \ge 1$. Let $L_j$ be the set of maximal runs $[s, e]$ of positions in $[a, r]$ with $w_p \ge j$.

**Counting the subparts of layer $j$.** Take a run $[s, e] \in L_j$.

- If $e < r$, then $w_{e+1} < j$. The run and its mirror image $[2r+1-e, 2r+1-s]$ are two different maximal runs of level $j$ of $u$.
- If $e = r$, the run joins its mirror through $u_r = u_{r+1} = w_r$ into the single run $[s, 2r+1-s]$.

Every level-$j$ run of the central part arises in this way. A run of $u$ either lies in one half, or it contains $r$ and $r+1$, in which case its left half is a run of $L_j$ ending at $r$. Hence

```math
\#\{\text{subparts of layer } j\} = 2\,\#\{[s,e] \in L_j : e < r\} + \#\{[s,e] \in L_j : e = r\} = \#L_j + \#\{[s,e] \in L_j : e < r\}.
```

**Runs and up-steps.** Take $[s, e] \in L_j$. We have $w_{s-1} < j \le w_s$; if $s = a$ this holds because $w_{a-1} = 0$. Steps have size at most 1 (Lemma 2(d)), so $w_{s-1} = j-1$ and $w_s = j$: there is an up-step at $s$ ending at level $j$.

Conversely, an up-step at $p \in [a, r]$ with $w_p = j$ starts the run of $L_j$ that contains $p$.

So $\#L_j$ is the number of up-steps at positions in $[a, r]$ that end at level $j$.

**Runs ending before $r$ and down-steps.** Take $[s, e] \in L_j$ with $e < r$. Then $w_{e+1} = j - 1$, so there is a down-step at $e+1 \in [a, r]$ starting from level $j$.

Conversely, take a down-step at $p \in [a, r]$ with $w_{p-1} = j$ and $w_p = j-1$. Then $p \ne a$, because $w_{a-1} = 0 \ne j$. So $p - 1 \in [a, r]$, and the run of $L_j$ that contains $p-1$ ends at $p - 1 < r$.

**Conclusion.** Summing over $j$ counts every up-step and every down-step in $[a, r]$ exactly once, since each step has a well-defined level. By Lemma 2(d) these are exactly the $k \in [a, r]$ with $T(k) = 1$. ∎

## Lemma 5 (steps are the odd elements of $C$)

If $t$ is odd, then $\#\{k \in [a, r] : T(k) = 1\} = \#\{\text{odd } d \mid n : a \le d \le 2n/a\} = \#\{\text{odd } d \in C\}$.

*Proof.* Define $\kappa(d) = d$ if $d \le r$ and $\kappa(d) = 2n/d$ otherwise. By Lemma 2(a,b), $\kappa$ is a bijection from the odd divisors of $n$ onto $\{k \le r : T(k) = 1\}$:

- odd values come only from $d \le r$, and even values only from $2n/d \le r$;
- each of the two branches is injective.

Next, $\kappa(d) \in [a, r]$ iff $a \le d \le 2n/a$:

- If $d \le r$: $\kappa(d) \in [a, r]$ iff $d \ge a$, and then automatically $d \le r < 2n/a$ (Lemma 3(c)).
- If $d > r$: $\kappa(d) = 2n/d \ge a$ iff $d \le 2n/a$, and automatically $d > r \ge a$.

This gives the first equality.

By Lemma 3(c), $C$ is the set of divisors in $[a, n/a]$. No divisor lies in $(n/a, 2n/a]$:

- if $c < t$, every divisor above $M_c = n/a$ is at least $\mu_{c+1} > 2M_c$;
- if $c = t$, then $M_c = n$ is the largest divisor.

This gives the second equality. ∎

## Proof of the Theorem

If $t$ is even, both sides are 0 (Corollary 3). If $t$ is odd, Lemmas 4 and 5 give A384230(n) $= \#\{\text{odd } d \in C\}$. Corollary 1 then gives A400974(n) $= (m+1) \cdot$ A384230(n) = A001511(n) · A384230(n). ∎

The same argument proves Hoft's statement (A279387) that the total number of subparts is A001227(n), restricted to the central part. It also explains the parity formula in A384230. Take Hoft's identity A067742(n) $= w_r$ (stated in A249223, not reproved here). Then A067742(n) $= \#\text{ups} - \#\text{downs}$ on $[a, r]$, while A384230(n) $= \#\text{ups} + \#\text{downs}$, so the difference is even and nonnegative. `verify.py` checks $w_r$ against 105 terms of A067742.

## From the diagram to Definition W

The OEIS defines A384230 through the picture: polygons between consecutive Dyck paths (A237593), cut into "layers of width 1". The bridge to Definition W has three parts.

**G(i) — proved.** Let $S(m, k) = \lceil (m+1)/k - (k+1)/2 \rceil$ (A235791). The $k$-th segment of path $m$ has length $S(m,k) - S(m,k+1)$ (A237591), and the path starts at $(m, 0)$ going up. So the coordinate of the $k$-th segment (its $x$ if it is vertical, its $y$ if it is horizontal) is $\sum_{j \le k} (-1)^{j+1} S(m, j)$.

Write $N = n - k(k+1)/2$. Then $S(n,k) = \lceil (N+1)/k \rceil$ and $S(n-1,k) = \lceil N/k \rceil$, which differ by 1 iff $k \mid N$, and by 0 otherwise. Also $k \mid n - k(k+1)/2$ is exactly $T(k) = 1$ (Lemma 2(a): $k(k+1)/2 \equiv 0$ or $k/2 \pmod k$ for $k$ odd or even).

Hence the $k$-th segment of path $n$ is parallel to the $k$-th segment of path $n-1$ at distance exactly $w_k$, for $1 \le k \le r(n)$. If $n$ is triangular, $S(n-1, r) = 0$ by the same formula, so path $n-1$ has a degenerate $r$-th segment. With Lemma 2(c), $w_k \ge 0$, which also proves the non-crossing of consecutive Dyck paths (A249223 comment (a), A237593 Conjecture 2).

`verify.py` checks G(i) numerically for $n \le 100000$.

**G(ii) — checked, not proved in general.** The parts, i.e. the edge-connected components of the cells between paths $n-1$ and $n$, correspond in order to the maximal positive runs of $u$. The component that meets the diagonal is the central run. `verify.py` checks this cell by cell for $n \le 3000$, and the component sizes reproduce the 77 data terms of A237270. This is the standard identification of parts with runs of A262045 used throughout the OEIS family (A237271, A341969, A279387), but it is not proved here.

**G(iii) — definitional.** The OEIS does not define "layer of width 1" at the level of cells. The only formal definition in the OEIS is Hoft's width model: the A279387 program, and the proof sketch in A279387 that the number of subparts is A001227(n). Definition W is that model. It reproduces all the OEIS data listed above and the worked examples $n = 6, 15, 45$ in Pol's discussion file. Here $n = 45$ gives $w = (1,0,1,1,2,1,1,1,2)$ and a central run from $a = 3$. The steps are at $k = 3, 5, 6, 9$, so the count is 4. This matches $C = [3, 5, 9, 15]$ with its 4 odd terms and Pol's count of 4 subparts.

So the Theorem is a proof for every $n$ under the formal (width) definition of subparts. Its geometric reading also uses G(ii), which is computer-checked for $n \le 3000$, and G(iii), which is the accepted definition.

## Lean

The theorem is proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/A400974.lean](lean/A400974.lean), without `sorry` and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

- `a400974 n` is the number of divisors in the central 2-dense sublist of the divisors of n, with the sublists delimited by the cuts between consecutive divisors e, e′ with e′ > 2e, as `Split[Divisors[n], #2 <= 2*# &]` does in the entry; it is 0 if the number of sublists is even.
- `a384230P n` is Hoft's program: take the part of the row of widths (A262045) that contains the centre, delete the doubled centre, delete repeated consecutive widths (this is the row of A341969 restricted to the central part), and count subparts by the loop of `a279387` (a list is one subpart at the level of its first entry, plus the subparts of the pieces between the entries equal to it).

```lean
theorem main (n : ℕ) (hn : n ≠ 0) : a400974 n = (n.factorization 2 + 1) * a384230P n
```

Here `n.factorization 2 + 1` is A001511(n). The file has two parts: the theorem in the width model (`A400974W.main`, Lemmas 1–5 of the text) and the proof that Hoft's program computes the width-model value (`A400974H.prog_eq`), from which the statement above follows (`A400974H.main`).

Not formalised: the geometric bridge G(i)–G(iii) of the text, that is the identification of the widths with cells between Dyck paths.

The file was compiled twice in the same pinned environment (`lake env lean A400974.lean`), by its authors and independently; a from-scratch `lake build` of this folder has not been run. The comments in the file cite `PROOF.md`; this is the text above. The header in the middle of the file says that the Mathematica text of A279387 was not compared because oeis.org did not respond; that comparison was made afterwards, when the site was reachable again, and the programs agree.
