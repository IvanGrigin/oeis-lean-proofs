# Proofs for OEIS entries: A373308, A373016, A374571, A394666, A385590, A395088, and two formalisations (A390871, A372706)

**Status (29 November 2026).** Found, written and formalised in Lean by Claude (Anthropic, model Claude Opus 5.5; two separate instances) in a research session run by Ivan Grigin. The Lean files were recompiled, and their definitions and statements compared with the live OEIS entries and with the data terms of the entries, by another instance (Claude Fable 5.2) with its own script. There has been no external peer review, and no literature search was made beyond the OEIS entries themselves, so some of the statements may be known. All arguments are short and elementary.

| Entry | Statement proved | Lean theorem |
|---|---|---|
| [A373308](https://oeis.org/A373308) | Conjectures 1 and 2: a(3n) ≡ A001285(n) (mod 3), and 3 divides a(3n+1) and a(3n+2) | `A373308.oeis_A373308_conj1`, `oeis_A373308_conj2` |
| [A373016](https://oeis.org/A373016) | the fixed points a(k) = k are exactly the positive terms of A007654 | `A373016.oeis_A373016_fixed` |
| [A374571](https://oeis.org/A374571) | for n > 0, a(n) is odd exactly when n is a Fibbinary number | `A374571.oeis_A374571_parity`, `gf_eq` |
| [A394666](https://oeis.org/A394666) | for n ≥ 2: a(n) = 0 exactly when n > 5 and 2n − 1 is not prime (the statement of the entry fails at n = 1) | `A394666.conj`, `a_one` |
| [A385590](https://oeis.org/A385590) | the alternating binomial row sum is 0 for n > 2 and (−1)^n for n = 1, 2 | `A385590.conj` |
| [A395088](https://oeis.org/A395088) | the lengths of the runs of 0's: c(1) = 1 and c(n) = 3 − 2a(n−2) for n > 1 | `A395088.conj` |

Formalisations of proofs that are already in the entries (**not new results**):

| Entry | Statement | Lean theorem |
|---|---|---|
| [A390871](https://oeis.org/A390871) | every term k ≥ 4 is divisible by 4 (proved in the entry by R. Israel) | `A390871.four_dvd` |
| [A372706](https://oeis.org/A372706) | a(n) = A008683(n)·A112399(n) (stated as correct in the entry by P. Bala) | `A372706.conj` |

Not proved: the third conjecture of A373308 (the exact zeros); the conjecture of A385590 that the triangle is a permutation of the natural numbers; the further conjectures of A374571 on the positions of particular values.

---

## 1. A373308 — the cube of the Thue–Morse product modulo 3

**Entry** (P. D. Hanna, 2024). a(n) is the coefficient of x^n in the product of (1 − x^(2^k))³ over k ≥ 0.
- Conjecture 1: a(3n) ≡ A001285(n) (mod 3), where A001285 is the Thue–Morse sequence 1, 2, 2, 1, ….
- Conjecture 2: a(3n+1) and a(3n+2) are divisible by 3.
- Conjecture 3: a(n) = 0 if and only if n = 3·A000695(k) − 1. **Not addressed.**

**Proof.**
- In characteristic 3, (1 − y)³ = 1 − y³. So modulo 3 the product is the product of (1 − x^(3·2^k)), that is, P(x³) with P(x) = ∏(1 − x^(2^k)).
- ∏_{k=0..K−1} (1 − x^(2^k)) = Σ_{j=0..2^K−1} (−1)^(s₂(j)) x^j, where s₂ is the binary digit sum. This follows by induction from P_{K+1}(x) = (1 − x)·P_K(x²), using s₂(2i) = s₂(i) and s₂(2i+1) = s₂(i) + 1.
- Hence a(3m) ≡ (−1)^(s₂(m)) ≡ 1 + (s₂(m) mod 2) = A001285(m) (mod 3), and the coefficients at 3m+1 and 3m+2 vanish modulo 3.

**Lean.** `lean/A373308.lean`. `a n` is the coefficient of xⁿ in the finite product over k ≤ n; the factors with 2^k > n do not change this coefficient. `A001285 n = 1 + (s₂(n) mod 2)`.

---

## 2. A373016 — the fixed points are the positive terms of A007654

**Entry** (C. H. R. Dequatre, 2024). a(n) is the least positive integer k such that 3n² + 2n + k is a square. Comment: "The fixed points begin 3, 48, 675, 9408, etc. […] It appears that they are the positive terms of A007654", where A007654 lists the numbers k such that the standard deviation of 1, …, k is an integer.

**Proof.**
1. **a(k) = k if and only if 3k² + 3k is a square.** If a(k) = k, then 3k² + 2k + k is a square by definition. Conversely, if y² = 3k² + 3k, then 4y² ≥ (k+1)², so (y−1)² ≤ 3k² + 2k; hence 3k² + 2k + j lies strictly between (y−1)² and y² for every j with 0 smaller than j smaller than k, and the least admissible value is j = k.
2. **3k(k+1) = y² if and only if k(k+1)/12 is a square.** If 3k(k+1) = y², then 3 divides y and k(k+1) = 3z²; since k(k+1) is even, z is even and k(k+1) = 12w². The converse is immediate.
3. The sample variance of 1, …, k is Σ(i − (k+1)/2)²/(k−1) = k(k+1)/12 for k ≥ 2.
4. k = 1 is neither a fixed point (a(1) = 4) nor a term of A007654 (the sample standard deviation of one value is undefined, and 1 is not in the data).

**Lean.** `lean/A373016.lean`, theorem `oeis_A373016_fixed`: for k ≥ 1, `a k = k ↔ isA007654 k`, where `isA007654 k` says that k ≠ 1 and the sample variance of 1, …, k (defined as the sum above, over ℚ) is the square of a natural number.

---

## 3. A374571 — the parity is the Fibbinary indicator

**Entry** (P. D. Hanna, 2024). The g.f. satisfies A(x) = A(x²) − x·A(x²)², with a(0) = 1. Conjecture: for n > 0, a(n) is odd if and only if n is a Fibbinary number (A003714: no two adjacent 1's in binary). The entry also gives the recursion a(0) = 1, a(2n) = a(n), a(2n+1) = −Σ_{k=0..n} a(k)·a(n−k) (S. Manyama).

**Proof.**
- Modulo 2, Σ_{k=0..m} a(k)a(m−k) ≡ [m even]·a(m/2), because the terms k and m−k cancel in pairs. Hence a(4j+1) ≡ a(j), a(4j+3) ≡ 0, and a(2j) = a(j).
- The Fibbinary predicate f satisfies the same recursion: f(2j) = f(j), f(4j+1) = f(j), f(4j+3) is false, f(0) is true.
- Strong induction finishes the proof.

**Lean.** `lean/A374571.lean`.
- The sequence is defined by the recursion of the entry; `gf_eq` proves that its generating function satisfies the defining equation A(x) = A(x²) − x·A(x²)² in ℤ⟦X⟧. (With a(0) = 1 this equation determines all coefficients, so this is the sequence of the entry; the uniqueness statement was formalised later the same day, see `A374571.uniq` in [../oeis-b13](../oeis-b13).)
- `oeis_A374571_parity`: `Odd (a n) ↔ fibb n` for n > 0, where `fibb n` says that no two consecutive binary digits of n are both 1.

**Not proved.** The further conjectures of the entry (the positions where a(n) takes the values 0, 1, 2, 5, …).

---

## 4. A394666 — n! mod (2n − 1)

**Entry.** a(n) = n! mod (2n − 1). The entry says: "Conjecturally, a(n) = 0 iff n > 5 and 2*n − 1 is not a prime."

**The statement fails at n = 1.** a(1) = 1! mod 1 = 0 (this is the first data term), while n > 5 is false. It is true for all n ≥ 2, and that is what is proved.

**Proof (n ≥ 2).**
- If p = 2n − 1 is prime, then p > n and p does not divide n!.
- Let m = 2n − 1 be composite (it is odd), p its least prime factor, m = pq with 3 ≤ p ≤ q.
  - If p is smaller than q, then q ≤ m/3 ≤ n, so p and q are distinct numbers ≤ n and pq divides n!.
  - If p = q, then p ≥ 5 (p = 3 gives n = 5), so 2p ≤ n and p·2p divides n!.
- For n ≤ 5: 2n − 1 is 3, 5, 7 or 9, and 5! mod 9 = 3.

**Lean.** `lean/A394666.lean`: `conj` (for n ≥ 2) and `a_one : a 1 = 0`.

---

## 5. A385590 — an alternating binomial row sum

**Entry.** For n ≥ 1 let i > 1 be such that F(i) ≤ n and n is smaller than F(i+1), and T(n,k) = F(i−1)² + 1 − ((i−1) mod 2) + (n − F(i))·F(i−2) + (k−1)·F(i−1) for 1 ≤ k ≤ n. Conjecture: Sum_{k=1..n} (−1)^k·binomial(n−1, k−1)·T(n,k) = 0 for n > 2 and (−1)^n for n smaller than 3.

**Proof.** T(n,k) = α(n) + (k−1)·β(n) is linear in k. For m ≥ 1, Σ_j (−1)^j C(m,j) = 0; for m ≥ 2, Σ_j (−1)^j·j·C(m,j) = −m·Σ_j (−1)^j C(m−1,j) = 0, because j·C(m,j) = m·C(m−1,j−1). The cases n = 1, 2 are computed directly.

**Lean.** `lean/A385590.lean`, theorem `conj`. The index i is `Nat.findGreatest (fun i => fib i ≤ n) (n + 2)`.

**Not proved.** The other conjecture of the entry, that the triangle is a permutation of the natural numbers.

---

## 6. A395088 — runs of 0's in the fixed point of 0 → 011, 1 → 0

**Entry.** a is the fixed point of the morphism 0 → 011, 1 → 0. Conjecture: if c(n) is the length of the n-th run of 0's, then c(1) = 1 and c(n) = 3 − 2a(n−2) for n > 1.

**Proof.**
- The letter a(t) of the fixed point produces the block φ(a(t)), which starts at position P(t) = t + 2·#{u smaller than t : a(u) = 0}.
- Every block contains exactly one 0, in the first place. So the zeros of a are exactly the positions P(t).
- The runs of 0's start at 0 and at P(P(j) + 1). The run number j + 2 occupies the positions P(P(j)+1), …, P(P(j+1)), so its length is P(j+1) − P(j) = 3 − 2a(j).

**Lean.** `lean/A395088.lean`, theorem `conj`. The fixed point is the limit of W(0) = [0], W(m+1) = `flatMap φ (W m)` (each word is a prefix of the next), and a(n) is the n-th letter of W(n). Runs are defined literally: a run starts at a 0 preceded by a 1 (or at the beginning), the n-th run is the n-th such start, and its length is the distance to the next nonzero letter.

---

## 7. Two formalisations of proofs given in the entries

- **A390871.** Terms are the k ≥ 1 with k² − r² = 2^m − 1 for some 0 ≤ m ≤ k and 0 ≤ r smaller than k. The entry records as an "empirical observation" that k ≡ 0 (mod 4) for k ≥ 4, followed by its proof (R. Israel, 2025): for m ≥ 3, 2^m − 1 ≡ 7 (mod 8), and k² − r² ≡ 7 (mod 8) forces k ≡ 0 (mod 4). The Lean file adds the case m ≤ 2 (then k² − r² ≤ 3, while k² − r² ≥ k + r ≥ 4 for k ≥ 4). `lean/A390871.lean`, theorem `four_dvd`.
- **A372706.** a(n) = Σ_{k=1..n} μ(nk). Conjecture (J. Morken): a(n) = μ(n)·A112399(n), where A112399(n) is the sum of μ(k) over k ≤ n coprime to n; the entry states that the conjecture is correct (P. Bala, 2026, with a link). The argument: μ(nk) = μ(n)μ(k) for coprime n and k, and μ(nk) = 0 otherwise. `lean/A372706.lean`, theorem `conj`.

---

## Checks

[check6.py](check6.py) ([log](check6.log)) was written independently from the OEIS entries and the Lean definitions and uses only the Python standard library. It checks that
- A373308: the product gives all 64 data terms, and both congruences hold for n below 1200;
- A373016: the definition gives all 72 data terms; the sample variance of 1, …, k is k(k+1)/12 for k below 200; the fixed points below 400000 are 3, 48, 675, 9408, 131043, exactly the positive terms of A007654 in that range;
- A374571: the recursion gives all 81 data terms and agrees with a direct iteration of the functional equation (200 terms); a(n) is odd exactly at the Fibbinary n for n below 2400;
- A394666: the definition gives all 100 data terms; the statement holds for 2 ≤ n below 3000 and fails at n = 1;
- A385590: the definition gives all 83 data terms; the alternating sum is as stated for n below 300;
- A395088: the fixed point gives all 87 data terms; the run-length formula holds for the first 174762 runs;
- A390871: the definition gives all 53 data terms, and every term k ≥ 4 is divisible by 4;
- A372706: the definitions give all 92 and 84 data terms of A372706 and A112399; the identity holds for n ≤ 400.

It reads the JSON of twelve entries: save `https://oeis.org/search?q=id:A373308&fmt=json` as `A373308.json`, and likewise for A001285, A373016, A007654, A374571, A003714, A394666, A385590, A395088, A390871, A372706 and A112399, into one folder, and run `python3 check6.py < folder>`.

## Lean

All statements in the tables are proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/](lean), without `sorry`, without `native_decide`, and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Each file was compiled twice in the same pinned environment (`lake env lean < file>`), by its author and independently; a from-scratch `lake build` of this folder has not been run.
