# Fav 5.2, 29.11.2026.  Sixth batch of OEIS-B5.  Independent check of the DEFINITIONS used in the
# Lean files A373308, A373016, A374571, A394666, A385590, A395088, A390871, A372706 (written from the
# OEIS entries and the Lean definitions, not from the helpers' scripts) against the data terms of the
# live OEIS entries (JSON files fetched from oeis.org; directory given as argument), and of the
# proved statements on small cases.  Exact arithmetic, standard library only.
import json, sys
from fractions import Fraction as Fr
from math import isqrt, comb, factorial
S = sys.argv[1]
def entry(i):
    d = json.load(open(f"{S}/{i}.json")); r = d["results"][0] if isinstance(d, dict) else d[0]
    return [int(x) for x in r["data"].split(",")], int(str(r["offset"]).split(",")[0])

# ---- A373308: coefficients of prod_{k>=0} (1 - x^(2^k))^3; Thue-Morse A001285
N = 3600; c = [1] + [0] * N; p = 1
while p <= N:
    for _ in range(3):
        for i in range(N, p - 1, -1): c[i] -= c[i - p]
    p *= 2
d, o = entry("A373308"); assert o == 0 and c[:len(d)] == d
tm = lambda n: 1 + bin(n).count("1") % 2
d285, o = entry("A001285"); assert o == 0 and [tm(n) for n in range(len(d285))] == d285
for n in range(N // 3):
    assert (c[3 * n] - tm(n)) % 3 == 0 and c[3 * n + 1] % 3 == 0 and c[3 * n + 2] % 3 == 0
print("A373308: definition = data (%d terms); both congruences for n < %d" % (len(d), N // 3))

# ---- A373016: least k >= 1 with 3n^2 + 2n + k a square; fixed points = positive terms of A007654
def a016(n):
    t = 3 * n * n + 2 * n; k = 1
    while isqrt(t + k) ** 2 != t + k: k += 1
    return k
d, o = entry("A373016"); assert o == 1 and [a016(n) for n in range(1, len(d) + 1)] == d
def var(k): return sum((Fr(i) - Fr(k + 1, 2)) ** 2 for i in range(1, k + 1)) / (k - 1)
assert all(var(k) == Fr(k * (k + 1), 12) for k in range(2, 200))       # sample variance of 1..k
def in654(k): v = k * (k + 1); return k != 1 and v % 12 == 0 and isqrt(v // 12) ** 2 == v // 12
def fast(n): t = 3 * n * n + 2 * n; return (isqrt(t) + 1) ** 2 - t
assert all(fast(n) == a016(n) for n in range(1, 400))
fixed = [k for k in range(1, 400000) if fast(k) == k]
d654, _ = entry("A007654")
assert fixed == [k for k in d654 if 0 < k < 400000] == [k for k in range(1, 400000) if in654(k)]
print("A373016: definition = data (%d terms); fixed points below 400000 are %s = positive terms of A007654" % (len(d), fixed))

# ---- A374571: A(x) = A(x^2) - x A(x^2)^2, a(0) = 1; odd exactly at Fibbinary n
M = 2400; a = [1]
for n in range(1, M):
    if n % 2 == 0: a.append(a[n // 2])
    else:
        h = n // 2; a.append(-sum(a[k] * a[h - k] for k in range(h + 1)))
L = 200; A = [1] + [0] * (L - 1)                     # independent: iterate the functional equation
for _ in range(10):
    B = [0] * L
    for i in range(0, L, 2): B[i] = A[i // 2]
    B2 = [0] * L
    for i in range(0, L, 2):
        if B[i]:
            for j2 in range(0, L - i, 2): B2[i + j2] += B[i] * B[j2]
    A = [B[i] - (B2[i - 1] if i else 0) for i in range(L)]
d, o = entry("A374571"); assert o == 0 and a[:len(d)] == d and A == a[:L]
assert all((a[n] % 2 == 1) == (n & (n >> 1) == 0) for n in range(1, M))
d714, _ = entry("A003714"); assert [n for n in range(0, 100000) if n & (n >> 1) == 0][:len(d714)] == d714
print("A374571: recursion = functional equation = data (%d terms); odd iff Fibbinary for 0 < n < %d" % (len(d), M))

# ---- A394666: n! mod (2n-1)
def prime(m): return m > 1 and all(m % q for q in range(2, isqrt(m) + 1))
d, o = entry("A394666"); assert o == 1
f = 1; vals = []
for n in range(1, 3000):
    f *= n; vals.append(f % (2 * n - 1))
assert vals[:len(d)] == d and vals[0] == 0
assert all((vals[n - 1] == 0) == (n > 5 and not prime(2 * n - 1)) for n in range(2, 3000))
print("A394666: definition = data (%d terms); the conjecture for 2 <= n < 3000; a(1) = 0 (the statement fails at n = 1)" % len(d))

# ---- A385590: T(n,k) from Fibonacci numbers; alternating binomial sum
Fb = [0, 1]
while len(Fb) < 60: Fb.append(Fb[-1] + Fb[-2])
def T(n, k):
    i = max(i for i in range(2, 60) if Fb[i] <= n)
    return Fb[i - 1] ** 2 + 1 - (i - 1) % 2 + (n - Fb[i]) * Fb[i - 2] + (k - 1) * Fb[i - 1]
d, o = entry("A385590"); assert o == 1
assert [T(n, k) for n in range(1, 14) for k in range(1, n + 1)][:len(d)] == d
for n in range(1, 300):
    s = sum((-1) ** k * comb(n - 1, k - 1) * T(n, k) for k in range(1, n + 1))
    assert s == (0 if n > 2 else (-1) ** n)
print("A385590: definition = data (%d terms); alternating sum for n < 300" % len(d))

# ---- A395088: fixed point of 0 -> 011, 1 -> 0; lengths of the runs of 0's
w = [0]
while len(w) < 600000: w = [y for x in w for y in ((0, 1, 1) if x == 0 else (0,))]
d, o = entry("A395088"); assert o == 0 and w[:len(d)] == d
runs = []; i = 0
while i < len(w) - 4:
    if w[i] == 0:
        j = i
        while w[j] == 0: j += 1
        runs.append(j - i); i = j
    else: i += 1
assert runs[0] == 1 and all(runs[n - 1] == 3 - 2 * w[n - 2] for n in range(2, len(runs) + 1))
print("A395088: definition = data (%d terms); c(1) = 1 and c(n) = 3 - 2a(n-2) for the first %d runs" % (len(d), len(runs)))

# ---- A390871: k with k^2 - r^2 = 2^m - 1, 0 <= m <= k, 0 <= r < k
def term(k):
    for m in range(0, min(k, 2 * k.bit_length() + 2) + 1):
        v = k * k + 1 - 2 ** m
        if v >= 0 and isqrt(v) ** 2 == v and isqrt(v) < k: return True
    return False
d, o = entry("A390871"); assert o == 1
K = min(max(d), 60000); terms = [k for k in range(1, K + 1) if term(k)]
assert terms == [k for k in d if k <= K] and all(k % 4 == 0 for k in terms if k >= 4)
print("A390871: definition = data (%d of %d terms, k <= %d); 4 | k for k >= 4" % (len(terms), len(d), K))

# ---- A372706: sum_{k<=n} mu(nk) = mu(n) * A112399(n)
Q = 400; sieve = list(range(Q * Q + 1)); mu = [1] * (Q * Q + 1); mu[0] = 0
for p in range(2, Q * Q + 1):
    if sieve[p] == p:                                  # p prime
        for m in range(p, Q * Q + 1, p):
            mu[m] = -mu[m]
            while sieve[m] % p == 0: sieve[m] //= p
        for m in range(p * p, Q * Q + 1, p * p): mu[m] = 0
from math import gcd
a706 = lambda n: sum(mu[n * k] for k in range(1, n + 1))
a399 = lambda n: sum(mu[k] for k in range(1, n + 1) if gcd(k, n) == 1)
d706, o1 = entry("A372706"); d399, o2 = entry("A112399"); assert o1 == 1 and o2 == 1
assert [a706(n) for n in range(1, len(d706) + 1)] == d706 and [a399(n) for n in range(1, len(d399) + 1)] == d399
assert all(a706(n) == mu[n] * a399(n) for n in range(1, Q + 1))
print("A372706: definitions = data (%d, %d terms); a(n) = mu(n) * A112399(n) for n <= %d" % (len(d706), len(d399), Q))
print("ALL OK")
