# Four more proofs for OEIS entries: A398189, A399232, A400216–A400218, A401375

**Status (29 November 2026).** Found, written and formalised in Lean by Claude (Anthropic, model Claude Opus 5.5) in a research session run by Ivan Grigin. The Lean files were recompiled, and their definitions and statements compared with the live OEIS entries and with all data terms of the entries, by a second instance (Claude Fable 5.2) with its own script. There has been no external peer review. Each section says what the entry states, what is proved, and what is not.

| Entry | Statement proved | Lean theorem |
|---|---|---|
| [A398189](https://oeis.org/A398189) | Luschny's conjecture on the 2-adic valuation of the generalised Schenker sums A398187, all four stated cases | `oeis_A398189` |
| [A399232](https://oeis.org/A399232) | rad(2n+1) = (2n+1)²/((2n+1)² − a(n)); a(n) = m(m−1) exactly when m = 2n+1 is squarefree; for nonsquarefree m, a(n) is never of the form x(x−1) | `oeis_A399232_rad`, `oeis_A399232_sqf`, `oeis_A399232_pronic` |
| [A400216](https://oeis.org/A400216), [A400217](https://oeis.org/A400217), [A400218](https://oeis.org/A400218) | the three conjectured generating functions of the coordinates of a Boerdijk–Coxeter helix | `oeis_A400216_gf`, `oeis_A400217_gf`, `oeis_A400218_gf` |
| [A401375](https://oeis.org/A401375) | a(n) divides A244669(n) | `oeis_A401375_dvd` |

Update, later on 29 November 2026: the last statement of the second comment of A399232 (for nonsquarefree m the value a(n) is never of the form x(x−1)), which the first version of this folder left open, is now proved on paper and in Lean (`oeis_A399232_pronic`, through the Pell equation and Mathlib's `Pell`); see Section 2. The file `lean/A399232.lean` was replaced by the extended one; the two earlier theorems and the identity `a_eq` are unchanged.

---

## 1. A398189 — Luschny's conjecture on v₂ of the generalized Schenker sums

**Entry.** A398187: T(n,k) = Σ_{j=0}^{n−k} ((n−k)!/j!)·n^j for 0 ≤ k ≤ n. A398189(n,k) = v₂(T(n,k)).
P. Luschny (2026) conjectured:
- v₂ T(n,k) = v₂((n−k)!) for n even;
- = 1 for n odd and k = 0;
- = 0 for n odd and k odd;
- = v₂(k+2) for n odd, k even and k ≢ 14 (mod 16).

The remaining case (n odd, k ≡ 14 mod 16) has no conjectured formula.

**Proof.** Put m = n − k, so T = Σ_{j≤m} (m!/j!) n^j = Σ_{i≤m} D(m,i)·n^{m−i}, where D(m,i) = m(m−1)⋯(m−i+1).

*n even.* The j = 0 term is m!, with v₂ = v := v₂(m!). For 1 ≤ j ≤ m we have
v₂((m!/j!)·n^j) = v − v₂(j!) + j·v₂(n) ≥ v − v₂(j!) + j ≥ v + 1, using Legendre's v₂(j!) < j.
So T = m! + (a multiple of 2^{v+1}), and v₂(T) = v.

*n odd, k odd.* Here m is even. For i ≥ 2, 2! ∣ D(m,i). Hence T ≡ n^m + m·n^{m−1} ≡ 1 (mod 2).

*n odd, k even, k ≢ 14 (16).* Now m is odd and w := v₂(k+2) ∈ {1, 2, 3}, since 16 ∣ k+2 would force k ≡ 14. So it is
enough to know T mod 16.
- m = 1: T = n + 1 = k + 2.
- m = 3: T = n³ + 3n² + 6n + 6 and k + 2 = n − 1.
- m = b + 5 ≥ 5: i! ∣ D(m,i) and 16 ∣ 6!, so T ≡ n^b·Q(n,b) (mod 16), where
  Q = n⁵ + (b+5)n⁴ + (b+5)(b+4)n³ + (b+5)(b+4)(b+3)n² + (b+5)⋯(b+2)n + (b+5)⋯(b+1)
  and k + 2 = n − b − 3. Since n^b is odd, 2^j ∣ T ⇔ 2^j ∣ Q for j ≤ 4.
In each case the claim "2^w ∣ ⋯ and 2^{w+1} ∤ ⋯" depends only on n mod 16 and b mod 16, and holds for all such
residues (a finite check: 16 × 16 × 3 cases, done by `decide` in ZMod 16).

The case n odd, k = 0 is the instance w = v₂(2) = 1. It is the theorem of Amdeberhan–Callan–Moll (Integers 13 (2013))
on the Schenker sums A063170.

**Lean.** `lean/A398189.lean`, main theorem `A398189.oeis_A398189` (four cases). Data check: row 4 =
824, 142, 26, 5, 1.
**Numerics.** [a398189.py](a398189.py): all 44101 cases with n ≤ 300 agree, and so does the mod-16 truncation.
**Literature.**
- Only the column k = 0 is in the literature: McGarvey's conjecture, proved by Amdeberhan–Callan–Moll 2013; see also
  Miska, arXiv:1401.1717.
- The "h-Schenker sums" of arXiv:1508.01987 do not cover the shift by k.
- The entry itself says "We conjecture". I found no proof of the general formula.

---

## 2. A399232 — Σ k^{4n+1} mod (2n+1) and rad(2n+1)

**Entry.** a(n) = Σ_{k=1}^{4n+2} (k^{4n+1} mod (2n+1)). Comments by R. Ferreira (2026):
- (i) rad(2n+1) = (2n+1)²/((2n+1)² − a(n));
- (ii) a(n) = m(m−1), with m = 2n+1, exactly when m is squarefree;
- (iii) for nonsquarefree m, a(n) is not of the form x(x−1).

**Proof of a(n) = m(m − m/rad m).** Put e = 2m − 1 = 4n+1 (odd) and f(r) = r^e mod m.
- Since k^e mod m depends only on k mod m, a(n) = 2 Σ_{r=0}^{m−1} f(r).
- For 0 < r < m, e odd gives m ∣ (m−r)^e + r^e. So f(r) + f(m−r) is 0 if f(r) = 0, and m otherwise.
- Summing over the involution r ↦ (m−r) mod m gives 2Σf = m·#{r : f(r) ≠ 0}.
- Since e ≥ m > v_p(m) for every p, we have m ∣ r^e ⇔ rad(m) ∣ r. So #{r < m : f(r) = 0} = m/rad(m).

Hence a = m(m − m/rad m). Then m² − a = m²/rad(m) > 0, which is (i). Also a = m(m−1) ⇔ m/rad(m) = 1 ⇔ m squarefree,
which is (ii).

**Proof of (iii)** (now also in Lean, `oeis_A399232_pronic`).
Let m be non-squarefree, r = rad m, s = m/r. Then s ≥ 3 is odd, every prime of s divides r, and r is odd with r ≥ 3.
We have a = m(m − s) = r(r−1)s². Suppose a = x(x−1).

1. **Pell.** Then X = 2x−1, Y = 2s solve X² − D Y² = 1 with D = r(r−1).
   - (2r−1, 2) is the fundamental solution: Y = 1 would need X² = r² − r + 1, which lies strictly between
     (r−1)² and r²; and Y² ≥ 4 forces X ≥ 2r−1.
   - So (X, Y) = a₁^k for some k (Mathlib `Pell.IsFundamental.eq_pow_of_nonneg`). Write Y_k for the y-part of
     a₁^k, so Y_k = 2s.
2. **Facts about Y**, all by induction from Y_{k+1} = tY_k + 2X_k, X_{k+1} = tX_k + 2DY_k, t = 2r−1:
   - (a) Y_k ≡ 2k (mod 4), since r is odd;
   - (b) Y_k ≡ −2k(−1)^k (mod p) for every p ∣ r;
   - (c) Y_n ∣ Y_{nj};
   - (d) 3Y_k ≡ 2(−1)^{k+1}(3k − 2r(k³ − k)) (mod 8r²), by two-step induction with Y_{k+2} = 2tY_{k+1} − Y_k;
   - (e) Y_k > 2k for k ≥ 2.
3. **Reduction to one prime.**
   - From (a) and s odd, k is odd. k ≠ 1 since s ≠ 1.
   - Let p be the least prime factor of k (odd), and write Y_p = 2U. By (c), U ∣ s.
   - By (b), every prime q ∣ U (which divides r) satisfies q ∣ 2p, so q = p. Since U > p ≥ 3 by (e), p ∣ U and
     p ∣ r.
4. **p = 3.** U = 4t² − 1 = (4r−3)(4r−1). A prime factor of 4r−1 must be 3, but 3 ∣ r makes 4r−1 ≡ −1 (mod 3).
5. **p ≥ 5.**
   - (d) and p ∣ r give p² ∣ 6U − 6p.
   - If p² ∣ U, then p² ∣ 6p, which is impossible.
   - Otherwise U = p·w with p ∤ w. Every prime of w is p, so w = 1 and U = p, contradicting U > p.

**Numerics for (iii).** [check_a399232_iii.py](check_a399232_iii.py) (needs `sympy`) checks the Pell parametrization and lemmas (a)–(d) for all 161 odd
squarefree r < 400, and the statement itself for 428 pairs (r, s). The comment was also checked for n < 3000.

**Lean.** `lean/A399232.lean`: `oeis_A399232_rad` gives (i), `oeis_A399232_sqf` gives (ii),
`oeis_A399232_pronic` gives (iii), and `a_eq` gives the identity. Data check: a(1..4) = 6, 20, 42, 54.
**Numerics.** [check_a399232.py](check_a399232.py) (n < 3000, all three comments).
**Literature.** Elementary. The pairing r ↔ m − r is the classical one from Erdős–Moser-type power-sum arguments. The
entry says "appears to satisfy", and I found no source stating the identity.

---

## 3. A400216, A400217, A400218 — Boerdijk–Coxeter helix coordinates (P. Kagey 2026)

**Entry.** These are the scaled x, y, z coordinates of the vertices of a Boerdijk–Coxeter helix starting at the
tetrahedron (−1,−1,−1), (−1,1,1), (1,−1,1), (1,1,−1) (this vertex order matches the data). The scale is 1 for n ≤ 3
and 3^{n−3} otherwise. Conjectured g.f.s:
- x: (54x⁶ − 84x⁵ − 66x⁴ + 23x³ + 9x² + x − 1)/((3x−1)²(9x²+4x+1));
- y: (−54x⁶ + 84x⁵ − 90x⁴ + 15x³ + 3x² + 3x − 1)/((3x−1)²(9x²+4x+1));
- z: (18x⁵ + 26x⁴ − 24x³ − 5x² + 1)/(27x³ + 3x² − x − 1).

**Definition used.** v_{n+4} is the reflection of v_n through the plane of v_{n+1}, v_{n+2}, v_{n+3}. This is the
face-to-face stacking of regular tetrahedra, and it reproduces all data terms exactly ([check.py](check.py)).

**The choice among the 24 helices.**
- The entry picks "the choice that asymptotically maximizes the x-value and then maximizes the y-value".
- The Lean definition instead **fixes the data's vertex order** (v₀..v₃ as above).
- That this order is the one the rule selects is **checked numerically, not formalized**. In [helix24.py](helix24.py),
  over all 24 orderings at n = 60, three orderings tie on x, and y singles out exactly the data order.

**Proof.**
- Let S(p) = A p + (2/3, 2/3, 2/3) with
  A = [[2/3, 2/3, 1/3], [2/3, −1/3, −2/3], [−1/3, 2/3, −2/3]] ∈ SO(3).
- A preserves dot products and cross products. Therefore S(refl(p; a, b, c)) = refl(Sp; Sa, Sb, Sc).
- By induction, v_{n+1} = S(v_n) for all n. The base cases n = 0..3 are computed.
- (A − I)²(A² + (4/3)A + I) applied to the affine map gives
  S⁴ = (2/3)(S³ + S² + S) − 1 on every point, and S³ = −(1/3)S² + (1/3)S + 1 on the z-coordinate.
  Both are checked as polynomial identities.
- After the scaling by 3^{n−3}:
  - x, y: a(n+7) = 2a(n+6) + 6a(n+5) + 18a(n+4) − 81a(n+3);
  - z: a(n+6) = −a(n+5) + 3a(n+4) + 27a(n+3).

  The denominators are (3x−1)²(9x²+4x+1) = 1 − 2x − 6x² − 18x³ + 81x⁴ and 27x³ + 3x² − x − 1. The first 7
  (resp. 6) coefficients are checked from v_0..v_6.

**Lean.** `lean/A400216.lean`: `oeis_A400216_gf`, `oeis_A400217_gf`, `oeis_A400218_gf`, each stated as
`denominator * PowerSeries.mk a = numerator` in ℚ⟦X⟧.
**Literature.** The helix is classical (Boerdijk 1952, Coxeter), with the standard parametrization by
θ = arccos(−2/3). I found no source giving these coordinate g.f.s; the entries mark them "(conjectured)".

---

## 4. A401375 — a(n) ∣ A244669(n)

**Entry.** a(n) = largest divisor of σ(n) coprime with n (A. Karttunen 2026). "Also, apparently, a(n) | A244669(n)",
where A244669(n) = denominator of (∏_{d∣n} d)/σ(n).

**Proof.** Let d ∣ σ(n) with gcd(d, n) = 1.
- Then d is coprime to every divisor of n, hence to P = ∏_{e∣n} e.
- Write P/σ = num/den in lowest terms, so P·den = num·σ.
- d ∣ num·σ = P·den and gcd(d, P) = 1, so d ∣ den.

This holds for every such d, in particular for the largest one.

**Lean.** `lean/A401375.lean`, `oeis_A401375_dvd` (plus the stronger `dvd_A244669`).
**Literature.** Immediate from the definitions. The entry says "apparently". Numerically all data terms agree
([check.py](check.py)).

---

## Checks

- [check.py](check.py) ([log](check.log)), written independently from the Lean definitions: the definitions of A398187, A398189, A399232, A400216–A400218 (the helix built by reflections), A401375 and A244669 reproduce all data terms of the entries; the four cases of Section 1 for n below 70; statements (i) and (ii) of Section 2 for n below 400; the three generating functions on all data terms; the divisibility of Section 4 for n below 1500. It reads the JSON of the eight entries: save `https://oeis.org/search?q=id:A398189&fmt=json` as `A398189.json`, and likewise for A398187, A399232, A400216, A400217, A400218, A401375 and A244669, into one folder, and run `python3 check.py < folder>`.
- Statement (iii) of Section 2 is checked independently for the 226 nonsquarefree values 2n+1 with n below 1200 in [../oeis-b6/check2.py](../oeis-b6/check2.py).
- [a398189.py](a398189.py), [check_a399232.py](check_a399232.py) and [check_a399232_iii.py](check_a399232_iii.py) (both need `sympy`), [helix24.py](helix24.py): the author's checks, run with standard Python 3.

## Lean

All statements in the table are proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/](lean), without `sorry`, without `native_decide`, and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The definitions are those of the entries: `T n k` of A398187 with `multiplicity 2` for the 2-adic valuation; the sum of A399232; the largest divisor of σ(n) coprime to n, and the denominator of (product of divisors)/(sum of divisors); for the helix, the reflection of the vertex four steps back through the plane of the last three, starting from the four vertices in the order of the entry's example, with the scaling stated in the entry. That this starting order is the one selected by the entry's rule ("asymptotically maximizes the x-value and then the y-value") is checked numerically in `helix24.py` and is not formalised; the entry lists its first ten vertices explicitly, and they are the ones produced here. The generating functions are stated as `denominator * Σ a(n) xⁿ = numerator` in ℚ⟦x⟧.

Each file was compiled twice in the same pinned environment (`lake env lean < file>`), by its author and independently; a from-scratch `lake build` of this folder has not been run.
