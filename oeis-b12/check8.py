# Fav 5.2, 29.11.2026.  Eighth batch of OEIS-B5.  Independent check of the DEFINITIONS used in the
# Lean files A377100, A382437, A381005 (written from the OEIS entries and the Lean definitions, not
# from the helpers' scripts) against the data terms of the live OEIS entries (JSON files fetched
# from oeis.org; directory given as argument), and of the proved statements on small cases.
# Exact arithmetic, standard library only.
import json, sys
from fractions import Fraction as Fr
from math import comb, gcd
S = sys.argv[1]
def entry(i):
    d = json.load(open(f"{S}/{i}.json")); r = d["results"][0] if isinstance(d, dict) else d[0]
    return [int(x) for x in r["data"].split(",")], int(str(r["offset"]).split(",")[0])

# ---- A377100: A(x) = A(x^3)/A(x^2) + A(x)^2, A = x + ...   (the iteration of the entry's PARI program)
N = 330
a = [0, 1] + [0] * (N - 1)
for m in range(2, N + 1):
    # A(x^3)/A(x^2) = x * P(x^3)/P(x^2) with A = x P, P(0) = 1; only coefficients below m are needed
    P3 = [0] * (N + 1); P2 = [0] * (N + 1)
    for i in range(1, m):
        if 3 * (i - 1) <= N: P3[3 * (i - 1)] = a[i]
        if 2 * (i - 1) <= N: P2[2 * (i - 1)] = a[i]
    q = [0] * m                                  # q = P3 / P2 up to x^(m-1)
    for t in range(m):
        q[t] = P3[t] - sum(P2[s] * q[t - s] for s in range(2, t + 1, 2))
    sq = sum(a[i] * a[m - i] for i in range(1, m))
    a[m] = q[m - 1] + sq
d, o = entry("A377100"); assert o == 1 and a[1:len(d) + 1] == d
assert all(a[n] % 3 == 1 for n in range(1, N + 1))
print("A377100: functional equation = data (%d terms); a(n) = 1 (mod 3) for 1 <= n <= %d" % (len(d), N))

# ---- A382437: a(n) = a(n-1)^2 + 4 a(n-1), a(0) = 2, and the conjectured sum
rec = [2]
for n in range(1, 11): rec.append(rec[-1] ** 2 + 4 * rec[-1])
d, o = entry("A382437"); assert o == 0 and rec[:len(d)] == d
def E(M): return sum(Fr(M * 2 ** k * comb(M + k - 1, 2 * k - 1), k) for k in range(1, M + 1))
assert all(E(2 ** n) == rec[n] for n in range(0, 11))
T = [1, 2]                                       # Chebyshev T_m(2)
for m in range(2, 400): T.append(4 * T[-1] - T[-2])
assert all(E(M) == 2 * T[M] - 2 for M in range(1, 400))
print("A382437: recurrence = data (%d terms) = the conjectured sum for n <= 10; sum = 2 T_M(2) - 2 for M < 400" % len(d))

# ---- A381005 / A381006 / A381007: the triangles are Pythagorean and primitive
la = lambda n: 2 ** (4 * n) + 2 ** (2 * n + 1)
sb = lambda n: 2 ** (4 * n) - 2 ** (4 * n - 2) - 2 ** (2 * n) - 1
hc = lambda n: 2 ** (4 * n) + 2 ** (4 * n - 2) + 2 ** (2 * n) + 1
d5, o5 = entry("A381005"); d6, o6 = entry("A381006"); d7, o7 = entry("A381007"); assert o5 == o6 == o7 == 1
assert [sb(n) for n in range(1, len(d5) + 1)] == d5 and [la(n) for n in range(1, len(d6) + 1)] == d6
assert [hc(n) for n in range(1, len(d7) + 1)] == d7
assert all(sb(n) ** 2 + la(n) ** 2 == hc(n) ** 2 and gcd(sb(n), la(n)) == 1 for n in range(1, 3000))
print("A381005-A381007: formulas = data (%d, %d, %d terms); Pythagorean and primitive for n < 3000" % (len(d5), len(d6), len(d7)))
print("ALL OK")
