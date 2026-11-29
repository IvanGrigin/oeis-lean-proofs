# Fav 5.2, 29.11.2026.  Fourth batch of OEIS-B5.  Independent check of the DEFINITIONS used in the
# Lean files A395754 (with A395721), A394694, A395426 (written from the OEIS entries and the Lean
# definitions, not from the helper's scripts) against the data terms of the live OEIS entries
# (JSON files fetched from oeis.org; directory given as argument), and of the proved statements on
# small cases.  Exact integer arithmetic, standard library only.
import json, sys
from math import isqrt
S = sys.argv[1]
def entry(i):
    d = json.load(open(f"{S}/{i}.json")); r = d["results"][0] if isinstance(d, dict) else d[0]
    return [int(x) for x in r["data"].split(",")], int(str(r["offset"]).split(",")[0])

# ---- A395754 / A395721: m = n-th squarefree number; k in [1, m^2) with rad(k) | m and rad(k+1) | m
def squarefree(m): return all(m % (p * p) for p in range(2, isqrt(m) + 1))
sq = [m for m in range(1, 400) if squarefree(m)]
d117, o = entry("A005117"); assert o == 1 and sq[:len(d117)] == d117[:len(sq)]
def Sset(m):
    N = m * m + 1; r = [1] * (N + 1)
    for p in range(2, N + 1):
        if r[p] == 1:
            for q in range(p, N + 1, p): r[q] *= p
    return [k for k in range(1, m * m) if m % r[k] == 0 and m % r[k + 1] == 0]
d754, o1 = entry("A395754"); d721, o2 = entry("A395721"); assert o1 == 1 and o2 == 1
for n in range(1, max(len(d754), len(d721)) + 1):
    m = sq[n - 1]; T = Sset(m)
    if n <= len(d754): assert len(T) == d754[n - 1], n
    if n <= len(d721): assert (max(T) if T else -1) == d721[n - 1], n
    if m % 2: assert T == []
print("A395754/A395721: definition = data (%d, %d terms); empty set for odd m" % (len(d754), len(d721)))

# ---- A394694: occurrences of n in the triangle T(i,j) = i + (i-1)(j-1), 1 <= j <= i
tri, _ = entry("A081493")
assert [i + (i - 1) * (j - 1) for i in range(1, 13) for j in range(1, i + 1)][:len(tri)] == tri
def a_lit(n): return sum(1 for i in range(1, n + 1) for j in range(1, i + 1) if i + (i - 1) * (j - 1) == n)
def a_fast(n):                           # the same count, solving for j
    c = 1 if n == 1 else 0
    for i in range(2, n + 1):
        if (n - i) % (i - 1) == 0 and (n - i) // (i - 1) + 1 <= i: c += 1
    return c
d, o = entry("A394694"); assert o == 1
assert [a_lit(n) for n in range(1, len(d) + 1)] == d
assert all(a_lit(n) == a_fast(n) for n in range(1, 200))
for n in range(2, 4000):
    N = n - 1; t = isqrt(N)
    tau = sum(1 for x in range(1, N + 1) if N % x == 0)
    assert 2 * a_fast(n) == tau + (t * t == N) + 2 * (t * (t + 1) == N), n
print("A394694: definition = data (%d terms); 2a(n) = d(n-1) + [square] + 2[pronic] for 2 <= n < 4000" % len(d))

# ---- A395426: subsets of the n x k grid up to translation (union-find over all in-grid translates)
def T(n, k):
    cells = [(i, j) for i in range(n) for j in range(k)]; idx = {c: t for t, c in enumerate(cells)}
    par = list(range(1 << (n * k)))
    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for s in range(1 << (n * k)):
        pts = [cells[t] for t in range(n * k) if s >> t & 1]
        for di in range(-n + 1, n):
            for dj in range(-k + 1, k):
                q = [(i + di, j + dj) for i, j in pts]
                if all(c in idx for c in q):
                    a, b = find(s), find(sum(1 << idx[c] for c in q))
                    if a != b: par[a] = b
    return len({find(s) for s in range(1 << (n * k))})
F = lambda n, k: 2 ** (n * k) - 2 ** (n * (k - 1)) - 2 ** ((n - 1) * k) + 2 ** ((n - 1) * (k - 1)) + 1
d, o = entry("A395426"); assert o == 1
pairs = [(n, k) for n in range(1, 12) for k in range(1, n + 1)]
assert [F(n, k) for n, k in pairs[:len(d)]] == d
small = [(n, k) for n in range(1, 5) for k in range(1, 5) if n * k <= 12]
for n, k in small:
    assert T(n, k) == F(n, k), (n, k)
    if n >= k: assert T(n, k) == d[n * (n - 1) // 2 + k - 1]
print("A395426: formula = all %d data terms; brute force = formula for the %d grids with n, k <= 4, nk <= 12" % (len(d), len(small)))
print("ALL OK")
