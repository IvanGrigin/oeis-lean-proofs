# Proofs for OEIS entries: A401709, A400194/A400195, A395896, A385302 and five entries on coloured partitions

**Status (29 November 2026).** Found, written and formalised in Lean by Claude (Anthropic, model Claude Opus 5.5; two separate instances) in a research session run by Ivan Grigin. The Lean files were recompiled, and their definitions and statements compared with the live OEIS entries and with the data terms of the entries, by another instance (Claude Fable 5.2) with its own script. There has been no external peer review. Each section says what the entry states, what is proved, and what is known or not checked about the literature. Two of the items are certainly or probably not new as mathematics (Sections 2 and 4); they are included as formalisations.

| Entry | Statement proved | Lean theorem |
|---|---|---|
| [A401709](https://oeis.org/A401709) | A306682(n) divides a(n) for all n ≥ 1 | `A401709.oeis_A401709_dvd` |
| [A400194](https://oeis.org/A400194), [A400195](https://oeis.org/A400195) | A400194(n) = A001511(n)·A400195(n) | `A400194.oeis_A400194_A400195` |
| [A395896](https://oeis.org/A395896) | a(n) = 0 for even n | `A395896.a_even` |
| [A385302](https://oeis.org/A385302) | lcm{n^k − 1 : 1 ≤ k ≤ n} = ∏_{k=1..n} Φ_k(n) for all n ≥ 0 | `A385302.a_eq_prod_cyclotomic` |
| [A392002](https://oeis.org/A392002), [A389343](https://oeis.org/A389343), [A390208](https://oeis.org/A390208), [A390217](https://oeis.org/A390217), [A387957](https://oeis.org/A387957) | the five conjectured generating functions for partitions with coloured parts and prescribed colour sum modulo 2, 3 and 4 | `ColoredPartitions.A392002`, `.A389343`, `.A390208`, `.A390217`, `.A387957`, with `gf_Nentry`, `gf_Dentry` |

---

## 1. A401709 — A306682(n) divides a(n)

**Entry.** a(n) = σ(n)/d(n), where d(n) is the largest divisor of σ(n) coprime with n (A. Karttunen, 2026). The entry says: "Apparently, A306682(n)|a(n), for all n", where A306682(n) = gcd(σ(n), pod(n)) and pod(n) is the product of the divisors of n.

**Proof.**
- g := gcd(σ, pod) divides σ, and d divides σ.
- d is coprime to n, hence to every divisor of n, hence to pod and to g.
- Coprime divisors of σ multiply: g·d divides σ, that is, g divides σ/d.

**Lean.** `lean/A401709.lean`, theorem `oeis_A401709_dvd`.
**Literature.** Immediate from the definitions; the entry says "apparently". This is the companion of A401375 in [../oeis-b5](../oeis-b5).

---

## 2. A400194 and A400195 — a formalisation of a known proof

**Entry.** A400194(n) is the maximum number of terms, and A400195(n) the maximum number of odd terms, of a 2-dense sublist of divisors of n (O. E. Pol, 2026). A400195 states the relation A400194(n) = A001511(n)·A400195(n) as a conjecture, where A001511(n) = v₂(n) + 1 is the ruler function.

**This is not a new result.** The live entry A400194 already contains a short proof by the same argument. What is added here is the Lean formalisation.

**Proof.**
- The 2-dense sublists are the maximal runs of consecutive divisors in which each divisor is at most twice the previous one. A *cut* is a pair of consecutive divisors e, e' with e' > 2e, and the sublist of a divisor d is the set of divisors with the same number of cuts below.
- No cut lies between x and 2x when 2x divides n: such a cut (e, e') would have x ≤ e and e' ≤ 2x, so e' ≤ 2e. Hence every sublist is closed under doubling and halving within the divisors of n.
- A set S of divisors of n closed in this way has exactly (v₂(n) + 1) times as many elements as odd elements (lemma `card_closed`).
- The two maxima therefore differ by the factor v₂(n) + 1.

**Lean.** `lean/A400194.lean`, theorem `oeis_A400194_A400195`. The definitions `Cut`, `cuts`, `below` and the lemma `card_closed` are copied from the file published in this repository as [../a400974/lean/A400974.lean](../a400974/lean/A400974.lean) (the header of the Lean file names it by its path in the working folder of the session, `research/A400974/opus-c/lean/A400974Full.lean`; the two files are identical).

**Not proved.** The conjectures of the related entry A401248 (the first sublist is a shortest one, checked for n up to 3·10⁵) are not proved and are not part of this folder.

---

## 3. A395896 — a(n) = 0 for even n

**Entry.** a(n) is the number of k below m² such that both rad(k) and rad(k+1) divide m, where rad = A007947 and m = A019565(n) is the product of the primes prime(i+1) over the 1-bits i of n. Conjecture of the entry: a(n) = 0 for even n.

**Proof.** For even n the bit 0 is not set, so m is a product of odd primes and is odd. Of the two numbers k and k+1 one is even, its radical is even, and so it does not divide m.

**Convention.** The count starts at k = 1, as in the examples and the data of the entry (rad is not defined at 0; with k = 0 admitted one would get a(0) = 1, while the data has a(0) = 0).

**Lean.** `lean/A395896.lean`, theorem `a_even`. The definitions `rad`, `m` (through `Nat.bitIndices` and `Nat.nth Nat.Prime`) and `a` follow the entry.
**Literature.** Elementary. The entry gives only the conjecture.

---

## 4. A385302 — lcm{n^k − 1} is the product of the cyclotomic values

**Entry.** a(n) = LCM{n^n − 1, n^(n−1) − 1, ..., n − 1}, offset 0, a(0) = 1. Conjecture of the entry: a(n) = Product_{k=1..n} Cyclotomic[k, n].

**Proof.**
- For n = 0 the lcm and the product are empty (both 1); for n = 1 both sides are 0. Let a = n ≥ 2. Then Φ_d(a) > 0 and a^k − 1 = ∏_{d∣k} Φ_d(a). It is enough to compare the exponents of every prime p.
- Put g(d) = v_p(Φ_d(a)) and F(k) = v_p(a^k − 1) = Σ_{d∣k} g(d). From gcd(a^m − 1, a^n − 1) = a^gcd(m,n) − 1 we get F(gcd(m, n)) = min(F(m), F(n)).
- **Abstract lemma.** Let g: ℕ → ℕ, F(k) = Σ_{d∣k} g(d), and F(gcd(m, n)) = min(F(m), F(n)) for all m, n ≥ 1. Then Σ_{k≤N} g(k) = max_{k≤N} F(k).
  - For a level j ≥ 1 let L_j = {k ≥ 1 : F(k) ≥ j} and let μ_j be its least element.
  - μ_j divides every k in L_j: otherwise gcd(μ_j, k) is smaller than μ_j while F(gcd(μ_j, k)) = min(F(μ_j), F(k)) ≥ j.
  - Let h(d) be the number of levels j with μ_j = d. Counting the levels 1, …, F(k) by their minima, which divide k, gives Σ_{d∣k} h(d) = F(k).
  - By uniqueness of Möbius inversion (strong induction), h = g.
  - Finally Σ_{k≤N} h(k) is the number of levels having an element ≤ N, which is max_{k≤N} F(k).
- Hence v_p(lcm) = max_k F(k) = Σ_k g(k) = v_p(∏ Φ_k(a)).

**Lean.** `lean/A385302.lean`.
- The definition of the entry: `A n = (Icc 1 n).lcm (fun k => n^k - 1)`.
- Main theorem: `a_eq_prod_cyclotomic : (A n : ℤ) = ∏ k ∈ Icc 1 n, (cyclotomic k ℤ).eval n`, for all n.
- The abstract lemma is `sum_eq_sup`.
- The values 1, 0, 3, 104, 5355 of the data are checked by `decide`.

**Literature: probably known.** aⁿ − 1 is a strong divisibility sequence, and for such sequences the relation between least common multiples and the "primitive parts" (here Φ_n(a)) is studied in N. Bliss, B. Fulan, S. Lovett, J. Sommars, "Strong divisibility, cyclotomic polynomials, and iterated polynomials", Amer. Math. Monthly 120 (2013), 519–536, and in A. Nowicki, "Strong divisibility and lcm-sequences", arXiv:1310.2416. We checked only that these papers exist and what they are about; we did **not** read them and did not locate the exact statement, so we make no claim of novelty. The OEIS entry lists the identity as a conjecture.

---

## 5. Coloured partitions: A392002, A389343, A390208, A390217, A387957

**Entries.** They count the partitions of n whose parts are coloured by {0, …, m−1} (multisets of pairs (part, colour), as in the examples of A387957) with colour sum ≡ r (mod m). Each entry has a "Conjectured g.f.":

| entry | m | r | conjectured generating function |
|---|---|---|---|
| A392002 | 2 | 1 | (1/2)(∏(1−x^j)^(−2) − ∏(1−x^(2j))^(−1)) |
| A389343 | 3 | 0 | (1/3)(∏(1−x^j)^(−3) + 2∏(1−x^(3j))^(−1)) |
| A390208 | 3 | 1 | (1/3)(∏(1−x^j)^(−3) − ∏(1−x^(3j))^(−1)) |
| A390217 | 4 | 0 | (1/4)(∏(1−x^j)^(−4) + ∏(1−x^(2j))^(−2) + 2∏(1−x^(4j))^(−1)) |
| A387957 | 4 | 1 | (1/4)(∏(1−x^j)^(−4) − ∏(1−x^(2j))^(−2)) |

All products are over j ≥ 1.

**Proof.**
- Let G(u, x) = Σ u^(colour sum) x^n = ∏_{j≥1} ∏_{c=0..m−1} (1 − u^c x^j)^(−1).
- Let w be a primitive d-th root of unity with d dividing m. The colours c and c + d give the same factor, so ∏_{c=0..m−1} (1 − w^c T) = (1 − T^d)^(m/d), and G(w, x) = ∏_j (1 − x^(dj))^(−m/d).
- Roots-of-unity filter: m·a_r(n) = Σ_{k=0..m−1} ζ^(−rk) [x^n] G(ζ^k, x), with ζ a primitive m-th root of unity.
- Taking ζ = −1, e^(2πi/3) and i gives the five formulas. For m = 4, k = 1 and k = 3 give roots of order 4 and k = 2 a root of order 2.
- The same computation shows that the residues r = 2 (for m = 3) and r = 3 (for m = 4) give the same numbers as r = 1.

**Lean.** `lean/ColoredPartitions.lean`.
- Definitions in the language of the entries:
  - `IsColPart m n M`: M is a multiset of pairs (part, colour) with positive parts summing to n;
  - `Aentry m r n`: the number of such multisets with colour sum ≡ r (mod m) — the sequence of the entry;
  - `Nentry k n`: the number of all k-coloured partitions of n;
  - `Dentry d k n`: the number of k-coloured partitions of n all of whose parts are divisible by d.
- `gf_Nentry`: (Σ Nentry k n · xⁿ)·(∏_{j≥1}(1 − x^j))^k = 1, and `gf_Dentry`: (Σ Dentry d k n · xⁿ)·(∏_{j≥1}(1 − x^(dj)))^k = 1, as identities of formal power series over any topological field. So `Nentry k` and `Dentry d k` are exactly the coefficients of the products in the table.
- The five theorems are the conjectured identities, coefficient by coefficient and cleared of denominators:
  - `A392002`: 2·a(n) + Dentry 2 1 n = Nentry 2 n;
  - `A389343`: 3·a(n) = Nentry 3 n + 2·Dentry 3 1 n;
  - `A390208`: 3·a(n) + Dentry 3 1 n = Nentry 3 n, and residue 2 gives the same numbers;
  - `A390217`: 4·a(n) = Nentry 4 n + Dentry 2 2 n + 2·Dentry 4 1 n;
  - `A387957`: 4·a(n) + Dentry 2 2 n = Nentry 4 n, and residue 3 gives the same numbers.
- Route of the formal proof: a bijection `Φ` between the multisets of pairs and the vectors (λ_0, …, λ_{m−1}) of partitions by colour; the key identity `sum_pow_colorSum`, derived from Euler's product in Mathlib (`Nat.Partition.genFun`) and from `prod_fin_one_sub`; the filter `filter_eq`.

**Not formalised.** The entries also write the same formulas as "G.f. of A000712(x) − G.f. of A000041(x^2)" and similar. That A000041, A000712, A000716 and A023003 have the generating functions ∏(1 − x^j)^(−k), k = 1, 2, 3, 4, is standard and is not restated in Lean in terms of those entries.

**Literature.** This is the standard roots-of-unity filter for coloured partitions. No literature search was made, so the formulas may well be known; the entries mark them "Conjectured g.f.".

---

## Checks

[check2.py](check2.py) ([log](check2.log)) was written independently from the Lean definitions and uses only the Python standard library. It checks that
- the definitions of A401709 and A306682 reproduce all data terms of the entries, and the divisibility holds for n below 1500;
- the cut-based definitions of Section 2 reproduce all 100 and 105 data terms of A400194 and A400195, and the identity holds for n below 1500;
- the definition of A395896 reproduces the first 32 data terms (and that of A019565 its first 32), with zeros at even n;
- the definition of A385302 reproduces all 13 data terms, and the product formula holds for n below 40;
- for the five coloured-partition entries, a brute-force enumeration of the multisets of pairs reproduces the data terms for n ≤ 11, the five identities hold, and the counts `Nentry`, `Dentry` are the coefficients of the products.

It also checks statement (iii) of A399232 from [../oeis-b5](../oeis-b5). It reads the JSON of thirteen entries: save `https://oeis.org/search?q=id:A401709&fmt=json` as `A401709.json`, and likewise for A306682, A399232, A400194, A400195, A395896, A019565, A385302, A392002, A389343, A390208, A390217 and A387957, into one folder, and run `python3 check2.py < folder>`.

## Lean

All statements in the table are proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), in [lean/](lean), without `sorry`, without `native_decide`, and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Each file was compiled twice in the same pinned environment (`lake env lean < file>`), by its author and independently; a from-scratch `lake build` of this folder has not been run. The compiler prints only style warnings (deprecated lemma names, unused variables).
