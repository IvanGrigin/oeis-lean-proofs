# Fav 5.2, 29.11.2026.  Seventh batch of OEIS-B5.  Independent check of the DEFINITIONS used in the
# Lean files A373226, A380056, A375439, A370261, A371898 (written from the OEIS entries and the Lean
# definitions, not from the helpers' scripts) against the data terms of the live OEIS entries
# (JSON files fetched from oeis.org; directory given as argument), and of the proved statements on
# small cases.  Exact arithmetic, standard library only.
import json, sys
from fractions import Fraction as Fr
from math import isqrt, comb, factorial
S = sys.argv[1]
def entry(i):
    d = json.load(open(f"{S}/{i}.json")); r = d["results"][0] if isinstance(d, dict) else d[0]
    return [int(x) for x in r["data"].split(",")], int(str(r["offset"]).split(",")[0])

# ---- A373226: diagonal Vicsek fractal, centre n x n window (the construction of the entry's program)
def vicsek(K):
    M = [[1]]
    for _ in range(K):
        s = len(M); N = [[0] * (3 * s) for _ in range(3 * s)]
        for i in range(s):
            for j in range(s):
                if M[i][j]:
                    for di, dj in ((0, 0), (0, 2), (1, 1), (2, 0), (2, 2)): N[3 * i + di][3 * j + dj] = 1
        M = N
    return M
def count(M, n):                         # as in the program: centre len//2, offsets -h..h or -h..h-1
    c = len(M) // 2; h = n // 2; rng = range(-h, h + 1) if n % 2 else range(-h, h)
    return sum(M[c + i][c + j] for i in rng for j in rng)
M5 = vicsek(5)                           # 243 x 243
d, o = entry("A373226"); assert o == 0
assert [count(M5, n) for n in range(len(d))] == d
assert all(count(vicsek(K), n) == count(M5, n) for K in (3, 4) for n in range(0, 3 ** K - 1))   # independent of K
def F(i, j):                             # the digit rule used in Lean
    while i or j:
        if (i % 3) % 2 != (j % 3) % 2: return 0
        i //= 3; j //= 3
    return 1
assert all(M5[i][j] == F(i, j) for i in range(243) for j in range(243))
assert all(count(M5, 3 * n) == 5 * count(M5, n) for n in range(0, 81))
print("A373226: program of the entry = data (%d terms) = digit rule; a(3n) = 5a(n) for n <= 80" % len(d))

# ---- A380056: e.g.f. (exp(x) - 1)/cos(2x)
L = 140
cos2 = [Fr((-1) ** (k // 2) * 2 ** k, factorial(k)) if k % 2 == 0 else Fr(0) for k in range(L + 1)]
sec = [Fr(1)] + [Fr(0)] * L
for n in range(1, L + 1): sec[n] = -sum(cos2[k] * sec[n - k] for k in range(1, n + 1))
ex = [Fr(0)] + [Fr(1, factorial(k)) for k in range(1, L + 1)]
a = [factorial(n) * sum(ex[k] * sec[n - k] for k in range(n + 1)) for n in range(L + 1)]
d, o = entry("A380056"); assert o == 1 and a[1:len(d) + 1] == d
assert all(x.denominator == 1 and x % 4 == 1 for x in a[1:])
print("A380056: definition = data (%d terms); a(n) = 1 (mod 4) for 1 <= n <= %d" % (len(d), L))

# ---- A375439: A(x) = x + x^2 + (2 A(x)^3 + A(x^3))/3
N = 260; b = [Fr(0)] * (N + 1); sq = [Fr(0)] * (N + 1)      # sq[m] = [x^m] A(x)^2
for n in range(1, N + 1):
    if n >= 3: sq[n - 1] = sum(b[j2] * b[n - 1 - j2] for j2 in range(1, n - 1))   # uses b[1..n-2] only
    cube = sum(b[i] * sq[n - i] for i in range(1, n - 1))    # [x^n] A^3: a(n) itself does not enter, as a(0) = 0
    b[n] = (n == 1) + (n == 2) + Fr(2 * cube + (b[n // 3] if n % 3 == 0 else 0), 3)
d, o = entry("A375439"); assert o == 1 and b[1:len(d) + 1] == d
p3 = set(); t = 1
while t <= N: p3 |= {t, 2 * t}; t *= 3
assert all(x.denominator == 1 for x in b) and all((b[n] % 2 == 1) == (n in p3) for n in range(N + 1))
print("A375439: functional equation = data (%d terms); integral, and odd iff n = 3^k or 2*3^k, for n <= %d" % (len(d), N))

# ---- A370261 / A370259: Chebyshev T(n, n+1)
def cheb(n, x):
    t0, t1 = 1, x
    for _ in range(n): t0, t1 = t1, 2 * x * t1 - t0
    return t0
d259, o1 = entry("A370259"); d261, o2 = entry("A370261"); assert o1 == 1 and o2 == 1
assert [(cheb(n, n + 1) - 1) // n ** 3 for n in range(1, len(d259) + 1)] == d259
assert all((cheb(n, n + 1) - 1) % n ** 3 == 0 for n in range(1, 200))
vals = []
for n in range(1, 400):
    num = cheb(2 * n, 2 * n + 1) - 1; den = (n + 1) * (2 * n) ** 3
    assert num % den == 0 and isqrt(num // den) ** 2 == num // den
    vals.append(isqrt(num // den))
assert vals[:len(d261)] == d261
print("A370261: definitions = data (%d, %d terms); the square root is an integer for n < 400" % (len(d259), len(d261)))

# ---- A371898: T(n,k) = n k (T(n-1,k-1) + T(n-1,k)), T(n,0) = 1; alternating row sums = derangements
R = 160; T = [[1]]
for n in range(1, R + 1):
    prev = T[-1] + [0]; T.append([1] + [n * k * (prev[k - 1] + prev[k]) for k in range(1, n + 1)])
d, o = entry("A371898"); assert o == 0 and [x for row in T for x in row][:len(d)] == d
der = [1, 0]
for n in range(2, R + 1): der.append((n - 1) * (der[-1] + der[-2]))
d166, _ = entry("A000166"); assert der[:len(d166)] == d166
assert all(sum((-1) ** (n - k) * T[n][k] for k in range(n + 1)) == der[n] for n in range(R + 1))
print("A371898: definition = data (%d terms); alternating row sums = A000166 for n <= %d" % (len(d), R))
print("ALL OK")
