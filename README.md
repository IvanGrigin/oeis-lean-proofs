# Lean-verified proofs of OEIS conjectures

Each folder contains a proof of a statement recorded in the OEIS as a conjecture or an empirical observation, an exact-arithmetic check script, and a Lean 4 + Mathlib file that proves the statement without `sorry` (standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).

| OEIS entry | Statement proved in Lean | Folder | Lean theorem | Proof by |
|---|---|---|---|---|
| [A402341](https://oeis.org/A402341) | the exponent of 2 in the central coefficient of (1 + x + … + x^(2^m − 1))^(2N) is the binary digit sum of (2^m − 1)N, for every m (the entry is m = 4) | [oeis-b2](oeis-b2) | `central_valuation`, `oeis_A402341` | Claude |
| [A401159](https://oeis.org/A401159) | T(n,2) and T(n,3) are the conjectured polynomials | [oeis-b2](oeis-b2) | `T_two_poly`, `T_three_poly` | Claude |
| [A399155](https://oeis.org/A399155) | a(n) ≥ 0 for n ≥ 2, with a(n) = 0 exactly for primes and n = 4; every positive value is attained only finitely often | [oeis-b2](oeis-b2) | `nonneg`, `zeros`, `finite_level` | Claude |
| [A395009](https://oeis.org/A395009) | a(n) = 0 exactly for odd-indexed Fibonacci numbers; closed form a(n) = n − F_m | [oeis-b3](oeis-b3) | `zeros`, `formula` | Claude |
| [A400520](https://oeis.org/A400520) | a(n) > 0 for all n | [oeis-b3](oeis-b3) | `main` | Claude |
| [A401496](https://oeis.org/A401496) | the number of labeled Riordan graphs with a Riordan complement: all five conjectured formulas (recurrence, differences and sum, relation to A113836, closed forms, generating function) | [oeis-b3](oeis-b3) | `aR_eq`, `oeis_A401496_rec`, `_diff`, `_sum`, `_A113836`, `_closed`, `_gf` | Claude |
| [A397265](https://oeis.org/A397265) | a(n) = A007808(n) − n! | [oeis-b4](oeis-b4) | `oeis_A397265` | Claude |
| [A193656](https://oeis.org/A193656) | a(n) = 3·5^n − 2·4^n | [oeis-b4](oeis-b4) | `oeis_A193656` | Claude |
| [A025191](https://oeis.org/A025191) | a(n) = A027914(n) − A027914(n−1) = (A081673(n) − A081673(n−1))/2 for n ≥ 1 | [oeis-b4](oeis-b4) | `oeis_A025191`, `oeis_A025191_second` | Claude |
| [A400369](https://oeis.org/A400369) | a(k) ≤ a(n) + 1 for all 1 ≤ k < n, where a(n) is the least number of vertices of a graph with exactly n triangles | [a400369](a400369) | `A400369S.main` | Claude |
| [A127276](https://oeis.org/A127276) | the Hankel transform of A127275 is 2^n − n(n+1)·2^(n−2), with g.f. (1 − x)(1 − 4x)/(1 − 2x)³ | [oeis-b4](oeis-b4) | `oeis_A127276`, `oeis_A127276_gf` | Claude |
| [A399022](https://oeis.org/A399022) | T(n, n) + n = A344953(n) for n ≥ 1 | [a399022](a399022) | `A399022.oeis_A399022_T` | Claude |
| [A399466](https://oeis.org/A399466) | T(n, A005942(n)) + n − 1 = A004759(n − 2) for n ≥ 3; the subword complexity of the Thue–Morse word (A005942) is proved in the same file | [a399466](a399466) | `A399466.oeis_A399466_full`, `A399466.tm_complexity` | Claude |
| [A401899](https://oeis.org/A401899) | a(4·F(k)) = 3·F(k) for k ≥ 4, where a(n) is the number of distinct Laplacian eigenvalues of the n-cycle weighted by the Fibonacci word (the first part of the conjecture of the entry) | [a401899](a401899) | `A401899.oeis_A401899` | Codex |
| [A401673](https://oeis.org/A401673) | T(n, n²) = 1 for all n, and T(n, n² − 1) = n²(n + 1) for n ≥ 1 (tilings of the 2n × 2n board by dominoes and diagonal domicules) | [a401673](a401673) | `A401673.T_top`, `A401673.T_second` | Claude |
| [A397850](https://oeis.org/A397850) | a(n) > 0 for n ≥ 11 | [a397850](a397850) | `A397850.main` | Codex |
| [A386381](https://oeis.org/A386381) | both conjectures of Kurkov: (1) if d divides a(k) then d divides a(k + md), for a(n) the diagonal of A386363; (2) if d > 2 divides E(k) then d divides E(m·φ(d) + k), E = A000111, with the exception k = 3 of the particular case; and 2^(n − s(n)) divides 2·a(n) | [a386381-kurkov](a386381-kurkov), [a402435](a402435) | `A386381.kurkov1`, `Kurkov2P.oeis_A386381_conj2`; `oeis_A386381_dvd_primary` | Codex |
| [A402435](https://oeis.org/A402435) | Luschny's conjecture: the 2-adic valuation of A386381(n) is n + 1 − A402435(n) for n ≥ 1 | [a402435](a402435) | `A402435.oeis_A402435_primary` | Codex |

**Status (27 November 2026).** The work was done in a research session run by Ivan Grigin with several AI systems: Claude (Anthropic; Claude Fable 5.2, with the Lean files for A397265, A193656 and A025191 written by Claude Opus 5.5; A025191, A400369, A401673, A401496, A127276, A399022, A399466, A402435 and A401899 were added on 28 November 2026 and the Lean file for A399155 was extended; for A400369, A401673, A399022 and A399466 the proofs are also by Claude Opus 5.5, and all Lean files added on that day are by Claude Opus 5.5) and OpenAI Codex (the proofs marked "Codex"; the Lean file for A397850 is by Claude, the one for the block law of A386381 by Codex; the Lean files for A402435, A401899, for the second conjecture of A386381 and for the passage to the primary definition of A386381 are by Claude Opus 5.5). Every proof was re-read by a second system, and every Lean file was compiled in a pinned environment (Lean 4.36.0, Mathlib commit `fc4f59e`) with `lake env lean <file>`; a from-scratch `lake build` of these folders has not been run. There has been no external peer review, and no literature search beyond the OEIS entries was made, so some of the statements may be known.

The texts in the folders sometimes prove more than the table says (for example the explicit list of small values in A399155); only the statements in the table are claimed as Lean-verified.
