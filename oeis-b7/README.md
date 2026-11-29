# Proofs for OEIS entries: A401248/A401249 (Conjecture 1), A386969, A386705, A386642

**Status (29 November 2026).** Found, written and formalised in Lean by Claude (Anthropic, model Claude Opus 5.5; two separate instances) in a research session run by Ivan Grigin. The Lean files were recompiled, and their definitions and statements compared with the live OEIS entries and with the data terms of the entries, by another instance (Claude Fable 5.2) with its own script. There has been no external peer review, and no literature search was made beyond the OEIS entries themselves, so some of the statements may be known. Each section says what the entry states, what is proved, and what is not.

| Entry | Statement proved | Lean theorem |
|---|---|---|
| [A401248](https://oeis.org/A401248), [A401249](https://oeis.org/A401249) | Conjecture 1 of both entries: the minimum number of terms (of odd terms) of a 2-dense sublist of divisors of n is attained by the first sublist, a(n) = A384222(n,1) and a(n) = A384225(n,1) | `A401248.oeis_A401248_conj1`, `A401248.oeis_A401249_conj1` |
| [A386969](https://oeis.org/A386969) | a(n) = n + 5 for odd n > 2, a(n) = 2n + 7 for even n > 3, the formula with (−1)^n, and the conjectured generating function | `A386969.a_odd`, `a_even`, `a_formula`, `gf` |
| [A386705](https://oeis.org/A386705) | the empirical recurrence a(n) = 12a(n−1) − 36a(n−2) + 32a(n−3), through the closed form 18·a(n) = 7·8^n − (3n+7)·2^n | `A386705.a_rec`, `a_closed`, `card_terms` |
| [A386642](https://oeis.org/A386642) | the conjectured double-sum formula for the number of dice rolls | `A386642.a_eq_conj` |

Not proved: Conjecture 2 of A401248 and A401249 (it needs the number of sublists to be A237271(n)); the limit of a(n)/n^n in A386642.

---

## 1. A401248 and A401249 — the first 2-dense sublist is a shortest one

**Entries.** The 2-dense sublists of divisors of n are the maximal runs of consecutive divisors in which each divisor is at most twice the previous one (A384222). A401248(n) is the minimum number of terms, and A401249(n) the minimum number of odd terms, of such a sublist (O. E. Pol, 2026). Conjecture 1 of each entry: a(n) = A384222(n,1), respectively a(n) = A384225(n,1), that is, the minimum is attained by the first sublist. The entries give this as an observation for the first 200 terms.

**Proof.** Let D be the first sublist (the one containing 1) and L = max D.
1. D is the set of all divisors of n that are ≤ L, it is 2-dense, and no divisor of n lies in the interval (L, 2L].
2. **Every d in D divides L.** Take a least counterexample d.
   - Put g = gcd(d, L). For a prime p dividing d/g, the number g·p ≤ d is still in D and does not divide L, so g·p = d by minimality. Hence lcm(d, L) = pL divides n.
   - Let e be the predecessor of p in D, so e is smaller than p and p ≤ 2e, and e divides L by minimality.
   - Then pL/e is a divisor of n in (L, 2L], a contradiction.
3. **gcd(L, n/L) = 1.** The same argument with a prime p dividing L such that pL divides n.
4. **The least element a of any sublist is coprime to L.**
   - Write a = g·h with g = gcd(a, L) and h = gcd(a, n/L), using step 3.
   - If g > 1, let e be the predecessor of g in D. Then h·e is a divisor of n in [a/2, a), so it lies in the same sublist as a and is smaller than a, which is impossible.
5. **The injection.** Since a is coprime to L, the map d ↦ a·d sends D into the divisors of n. The image is 2-dense (the ratios are those of D), so it lies in one sublist, the one of a. The map is injective, so every sublist has at least as many terms as D.
6. **The odd version** follows from the fact that every sublist S has exactly (v₂(n) + 1) times as many terms as odd terms (see [../oeis-b6](../oeis-b6), Section 2).

**Lean.** `lean/A401248.lean`: `oeis_A401248_conj1`, `oeis_A401249_conj1`, key lemma `first_le`.
- A sublist is described through cuts, as in [../oeis-b6/lean/A400194.lean](../oeis-b6/lean/A400194.lean): a cut is a pair of consecutive divisors e, e' with e' > 2e, and `blk n d` is the set of divisors with the same number of cuts below as d.
- `a401248 n` is the infimum of the sizes of the sublists, `A384222_first n` the size of the sublist of 1; likewise for the odd terms.
- The header of the Lean file names the files it copies definitions from by their paths in the working folder of the session; they are published here as [../a400974/lean/A400974.lean](../a400974/lean/A400974.lean) and [../oeis-b6/lean/A400194.lean](../oeis-b6/lean/A400194.lean).

**Not proved.** Conjecture 2 of both entries, a(n) = A384222(n, A237271(n)): it needs the statement that the number of sublists is A237271(n), which the OEIS itself records as a conjecture.

---

## 2. A386969 — a variant of Recamán's sequence

**Entry.** a(0) = 0; for n > 0, a(n) = a(n−1) − n if nonnegative and not already in the sequence, otherwise a(n) = a(n−1) + n + 3. Conjectures of the entry:
- (B. McEachen) a(n) = n + 5 for odd n > 2, a(n) = 2n + 7 for even n > 3; a(n) = (3 + (−1)^n)/2 · n + 6 + (−1)^n for n > 2;
- (Zhuorui He) the generating function is x(4 + 2x + 11x³ − 2x⁴ − 9x⁵)/(1 − x²)².

**Proof.** Induction on n; the first values are a(0..4) = 0, 4, 2, 8, 15. Invariant: the set {a(0), …, a(n)} consists of 0, 2, 4, the even numbers k + 5 with k odd, 3 ≤ k ≤ n, and the odd numbers 2k + 7 with k even, 4 ≤ k ≤ n.
- If n + 1 is even (n ≥ 3 odd), then a(n) − (n+1) = 4 = a(1) has already occurred, so a(n+1) = (n + 5) + (n + 1) + 3 = 2(n+1) + 7.
- If n + 1 is odd (n ≥ 4 even), then a(n) − (n+1) = n + 6. This is even and larger than every even value so far (the largest is n + 4), so it is new, and a(n+1) = (n+1) + 5.
- Generating function: the coefficients of (1 − x²)²·A(x) are a(n) − 2a(n−2) + a(n−4). They are 4, 2, 0, 11, −2, −9 for n = 1..6 and 0 for n ≥ 7, because a is linear on each parity class.

**Lean.** `lean/A386969.lean`. The definition is literal: `aux n` is the pair (a(n), list of a(n), …, a(0)), and "already in the sequence" is membership in that list. Theorems `a_odd`, `a_even`, `a_formula` (in ℤ, with integer division by 2, which is exact here) and `gf`: (1 − X²)²·Σ a(n)Xⁿ = X(4 + 2X + 11X³ − 2X⁴ − 9X⁵) in ℤ⟦X⟧. The first 12 values are checked by `decide`.

---

## 3. A386705 — sums of binary words built from blocks 1^k 0^k

**Entry.** a(n) is the sum of the 2^(n−1) even positive integers having bit length 2n in which, written in binary, each run of 0's has exactly the same length as the run of 1's immediately before it. Empirical: a(n) = 12a(n−1) − 36a(n−2) + 32a(n−3), with a(1) = 2, a(2) = 22, a(3) = 192.

**Proof.**
- Such a number starts with 1 and is even, so its binary word is a concatenation of blocks 1^k 0^k: it has the form 1^(k₁)0^(k₁)…1^(k_s)0^(k_s) for a composition (k₁, …, k_s) of n, and every composition gives such a word. There are 2^(n−1) compositions of n.
- Splitting off the first block of length k, the value is (4^k − 2^k)·4^(n−k) + (value of the rest).
- Hence S(n) = Σ_{j=0..n−1} [S(j) + 2^(j−1)·(4^n − 2^(n+j))], where j is the sum of the rest (for j = 0 the factor 2^(j−1) is replaced by 1, the number of compositions of 0).
- Induction gives 18·a(n) = 7·8^n − (3n+7)·2^n. The characteristic polynomial of the recurrence is (x − 2)²(x − 8), so the recurrence follows.

**Lean.** `lean/A386705.lean`.
- The definition of the entry: `IsTerm n v` says that v > 0, v is even, `(Nat.digits 2 v).length = 2n`, and the word `(Nat.digits 2 v).reverse` is the run-length decoding `dec rs 1` of a list `rs` of positive run lengths with `rs[2i+1] = rs[2i]`. The decomposition into runs of positive lengths is unique (`dec_inj`), so these are the actual runs of the word.
- `a n` is the sum over `(range (4^n)).filter (IsTerm n)`.
- Theorems: `a_closed`: 18·a(n) + (3n+7)·2^n = 7·8^n for n ≥ 1; `a_rec`: the recurrence of the entry for n ≥ 4; `a_one`, `a_two`, `a_three`: the initial values 2, 22, 192; `card_terms`: there are exactly 2^(n−1) such numbers, as the name of the entry says.

---

## 4. A386642 — dice

**Entry.** Roll n fair, distinguishable, n-sided dice and sort them in increasing order. Let m be the maximum value rolled and select the m-th die from the right. a(n) is the number of rolls (out of n^n) in which the selected die shows 1. Conjecture of the entry:

a(n) = Sum_{k=1..n} ( (n−k+1)^n − Sum_{j=0..k−1} binomial(n, j)·(n−k)^(n−j) − (n−k)^n + Sum_{j=0..k−1} binomial(n, j)·(n−k−1)^(n−j) ) + 1.

**Proof.**
- In the sorted list the m-th die from the right is at position n − m from the left, counting from 0. It shows 1 if and only if n − m is smaller than the number c₁ of dice showing 1.
- Split the rolls by k = n + 1 − m. The rolls with maximum m and c₁ ≥ k are counted by F(m, k) − F(m−1, k), where F(t, k) is the number of rolls with values in 1..t and at least k ones.
- The generating polynomial Σ X^(c₁(r)) over the rolls with values in 1..t is (X + t − 1)^n. Hence F(t, k) = t^n − Σ_{j=0..k−1} binomial(n, j)(t−1)^(n−j) for t ≥ 1, and F(0, k) = 0.
- For k smaller than n the k-th summand of the conjecture is exactly F(n−k+1, k) − F(n−k, k).
- For k = n the true value F(1, n) − F(0, n) is 1, while the summand of the conjecture is 0, because Σ_{j=0..n−1} binomial(n, j)(−1)^(n−j) = −1 (here the base n − k − 1 is −1). This is the "+ 1" of the formula.

**Lean.** `lean/A386642.lean`. The definition is literal: `rolls n` is the set of functions `Fin n → ℕ` with values in [1, n]; `sorted` is `Multiset.sort` of the values; `sel r` is the element with index n − max. Theorem `a_eq_conj (n) (hn : 0 < n) : (a n : ℤ) = conj n`, where `conj` is the formula of the entry over ℤ.

**Remarks.** The entry also contains closed formulas by C. Sievers (2025) and M. Tebni (2026) that are not marked as conjectures; they are not formalised here, and we did not derive the conjectured formula from them — it is proved directly from the definition. The conjecture about the limit of a(n)/n^n (the comment of the entry) is not addressed.

---

## Checks

[check3.py](check3.py) ([log](check3.log)) was written independently from the OEIS entries and the Lean definitions and uses only the Python standard library. It checks that
- the 2-dense sublists computed directly from the wording of the entries reproduce all 107 data terms of each of the triangles A384222 and A384225 and all 102 and 105 data terms of A401248 and A401249; the description through cuts used in Lean gives the same sublists for n below 400; the first sublist is a shortest one, and is the set of divisors of its largest element, for n below 4000;
- the definition of A386969 reproduces all 73 data terms; the three formulas and the generating function hold for n below 3000;
- for A386705, brute force over all numbers of bit length 2n reproduces the data for n ≤ 10 (with exactly 2^(n−1) numbers each time); the closed form and the recurrence hold on all 22 data terms;
- for A386642, brute force over all n^n rolls reproduces the data for n ≤ 7; the conjectured formula gives all 20 data terms.

It reads the JSON of seven entries: save `https://oeis.org/search?q=id:A401248&fmt=json` as `A401248.json`, and likewise for A401249, A384222, A384225, A386969, A386705 and A386642, into one folder, and run `python3 check3.py < folder>`.

## Lean

All statements in the table are proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/](lean), without `sorry`, without `native_decide`, and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Each file was compiled twice in the same pinned environment (`lake env lean < file>`), by its author and independently; a from-scratch `lake build` of this folder has not been run.
