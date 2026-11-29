# 29 November 2026.  Independent check of the DEFINITIONS used in the four Lean files
# (written from the Lean definitions, not from the author's scripts) against the data terms
# of the OEIS entries (JSON files fetched from oeis.org; directory given as argument), and of the
# proved statements on small cases.  Exact arithmetic.
import json, sys
from fractions import Fraction as Fr
from math import factorial, gcd, prod, isqrt
S = sys.argv[1]
def entry(i):
    d = json.load(open(f"{S}/{i}.json")); r = d["results"][0] if isinstance(d, dict) else d[0]
    return [int(x) for x in r["data"].split(",")], int(str(r["offset"]).split(",")[0])
def v2(m):
    c = 0
    while m % 2 == 0: m //= 2; c += 1
    return c
# ---- A398189 / A398187
T = lambda n, k: sum(factorial(n - k) // factorial(j) * n ** j for j in range(n - k + 1))
d87, _ = entry("A398187"); d89, _ = entry("A398189")
tri = [(n, k) for n in range(60) for k in range(n + 1)]
assert [T(n, k) for n, k in tri[:len(d87)]] == d87
assert [v2(T(n, k)) for n, k in tri[:len(d89)]] == d89
for n in range(1, 70):
    for k in range(n + 1):
        t = v2(T(n, k))
        if n % 2 == 0: assert t == v2(factorial(n - k))
        elif k == 0: assert t == 1
        elif k % 2 == 1: assert t == 0
        elif k % 16 != 14: assert t == v2(k + 2)
print("A398187/A398189: definition = data (%d, %d terms); four cases for n < 70" % (len(d87), len(d89)))
# ---- A399232
def a232(n): return sum(pow(k, 4 * n + 1, 2 * n + 1) for k in range(1, 4 * n + 3))
def rad(m):
    r, p = 1, 2
    while p * p <= m:
        if m % p == 0:
            r *= p
            while m % p == 0: m //= p
        p += 1
    return r * (m if m > 1 else 1)
d, off = entry("A399232")
assert [a232(n) for n in range(off, off + len(d))] == d
for n in range(1, 400):
    m = 2 * n + 1; a = a232(n)
    assert a < m * m and (m * m) % (m * m - a) == 0 and rad(m) == m * m // (m * m - a)
    assert (a == m * (m - 1)) == (rad(m) == m)
print("A399232: definition = data (%d terms); rad formula and squarefree criterion for n < 400" % len(d))
# ---- A400216-8: helix by reflection
def refl(p, a, b, c):
    u = [b[i] - a[i] for i in range(3)]; w = [c[i] - a[i] for i in range(3)]
    nrm = [u[1]*w[2]-u[2]*w[1], u[2]*w[0]-u[0]*w[2], u[0]*w[1]-u[1]*w[0]]
    t = sum((p[i] - a[i]) * nrm[i] for i in range(3)) / sum(x * x for x in nrm)
    return tuple(p[i] - 2 * t * nrm[i] for i in range(3))
v = [tuple(map(Fr, x)) for x in [(-1,-1,-1), (-1,1,1), (1,-1,1), (1,1,-1)]]
dx, _ = entry("A400216"); dy, _ = entry("A400217"); dz, _ = entry("A400218")
N = max(len(dx), len(dy), len(dz))
while len(v) < N: v.append(refl(v[-4], v[-3], v[-2], v[-1]))
sc = lambda n: 1 if n <= 3 else 3 ** (n - 3)
for c, dat in enumerate((dx, dy, dz)):
    vals = [v[n][c] * sc(n) for n in range(len(dat))]
    assert all(x.denominator == 1 for x in vals) and [int(x) for x in vals] == dat
def gf_check(num, den, seq):          # den * sum seq x^n = num, coefficientwise
    for n in range(len(seq)):
        lhs = sum(den[i] * seq[n - i] for i in range(len(den)) if n - i >= 0)
        assert lhs == (num[n] if n < len(num) else 0), n
den1 = [1, -2, -6, -18, 81]           # (3x-1)^2 (9x^2+4x+1)
gf_check([-1, 1, 9, 23, -66, -84, 54], den1, dx)
gf_check([-1, 3, 3, 15, -90, 84, -54], den1, dy)
gf_check([1, 0, -5, -24, 26, 18], [-1, -1, 3, 27], dz)
print("A400216-8: reflection helix = data (%d, %d, %d terms); the three g.f. on all data terms" % (len(dx), len(dy), len(dz)))
# ---- A401375 / A244669
def divisors(n): return [d for d in range(1, n + 1) if n % d == 0]
def sigma(n): return sum(divisors(n))
def a375(n): return max(d for d in divisors(sigma(n)) if gcd(d, n) == 1)
def a669(n): return (Fr(prod(divisors(n)), sigma(n))).denominator
d1, o1 = entry("A401375"); d2, o2 = entry("A244669")
assert [a375(n) for n in range(o1, o1 + len(d1))] == d1
assert [a669(n) for n in range(o2, o2 + len(d2))] == d2
assert all(a669(n) % a375(n) == 0 for n in range(1, 1500))
print("A401375, A244669: definitions = data (%d, %d terms); divisibility for n < 1500" % (len(d1), len(d2)))
print("ALL OK")
