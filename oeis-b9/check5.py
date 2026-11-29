# Fav 5.2, 29.11.2026.  Fifth batch of OEIS-B5.  Independent check of the DEFINITIONS used in the
# Lean files A394431, A394694b, A387098, A391566 (written from the OEIS entries and the Lean
# definitions, not from the helper's scripts) against the data terms of the live OEIS entries
# (JSON files fetched from oeis.org; directory given as argument), and of the proved statements on
# small cases.  Exact integer arithmetic, standard library only.
import json, sys
from itertools import combinations
S = sys.argv[1]
def entry(i):
    d = json.load(open(f"{S}/{i}.json")); r = d["results"][0] if isinstance(d, dict) else d[0]
    return [int(x) for x in r["data"].split(",")], int(str(r["offset"]).split(",")[0])

# ---- A394431: smallest base 1 < b < n with the largest digit sum of n; a(1) = a(2) = 1
def ds(b, n):
    s = 0
    while n: s += n % b; n //= b
    return s
def a431(n):
    if n <= 2: return 1
    v = [ds(b, n) for b in range(2, n)]; return 2 + v.index(max(v))
d, o = entry("A394431"); assert o == 1
assert [a431(n) for n in range(1, len(d) + 1)] == d
assert all(a431(n) == (n + 2) // 2 == -(-(n + 1) // 2) for n in range(9, 2500))
print("A394431: definition = data (%d terms); a(n) = ceiling((n+1)/2) for 8 < n < 2500" % len(d))

# ---- A394694 (second conjecture), A033831, A209297
def tau(m): return sum(1 for x in range(1, m + 1) if m % x == 0)
def a694(n): return sum(1 for i in range(1, n + 1) for j in range(1, i + 1) if i + (i - 1) * (j - 1) == n)
def a831(m): return sum(1 for x in range(1, m + 1) if m % x == 0 and x >= 3 and m // x <= x - 2)
def occ(n): return sum(1 for i in range(1, n + 1) for k in range(1, i + 1) if k * i + k - i == n)
d831, o = entry("A033831"); assert o == 1 and [a831(m) for m in range(1, len(d831) + 1)] == d831
d297, _ = entry("A209297")
assert [k * i + k - i for i in range(1, 13) for k in range(1, i + 1)][:len(d297)] == d297
d694, _ = entry("A394694"); assert [a694(n) for n in range(1, len(d694) + 1)] == d694
for n in range(2, 500):
    assert a694(n) + a831(n - 1) == tau(n - 1) and occ(n) == a831(n - 1), n
print("A394694: a(n) + A033831(n-1) = d(n-1) and occurrences of n in A209297 = A033831(n-1) for 2 <= n < 500 "
      "(A033831: %d data terms, A209297: %d)" % (len(d831), len(d297)))

# ---- A387098: k non-attacking kings in each row and each column of the n x n board
def T(n, k):
    if k == 0: return 1
    rows = [c for c in combinations(range(n), k) if all(c[i + 1] - c[i] >= 2 for i in range(k - 1))]
    cnt = [0] * n
    def rec(r, prev):
        if r == n: return 1 if all(x == k for x in cnt) else 0
        if any(cnt[c] + (n - r) < k for c in range(n)): return 0
        tot = 0
        for c in rows:
            if any(cnt[x] >= k for x in c): continue
            if any(abs(x - y) <= 1 for x in c for y in prev): continue
            for x in c: cnt[x] += 1
            tot += rec(r + 1, c)
            for x in c: cnt[x] -= 1
        return tot
    return rec(0, ())
d, o = entry("A387098"); assert o == 1
flat = [T(n, k) for n in range(1, 10) for k in range(0, n // 4 + (n == 1) + 1)]
assert flat == d[:len(flat)]
zeros = [(n, k) for k in range(1, 4) for n in range(1, 4 * k) if (n, k) != (1, 1)]
assert all(T(n, k) == 0 for n, k in zeros) and T(1, 1) == 1 and T(4, 1) == 2 and T(8, 2) == 2
print("A387098: definition = data for rows n <= 9 (%d terms); T(n,k) = 0 for the %d pairs n < 4k, k <= 3" % (len(flat), len(zeros)))

# ---- A391566 / A391346: Stern polynomials, B(5,x) = 2x + 1 divides B(k,x) in Q[x]
B = {0: [], 1: [1]}
def stern(n):
    if n not in B:
        h = n // 2
        if n % 2 == 0: B[n] = [0] + stern(h)
        else:
            p, q = stern(h), stern(h + 1); m = max(len(p), len(q))
            B[n] = [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(m)]
    return B[n]
assert stern(5) == [1, 2] and stern(35) == [1, 3, 3, 2]
def div5(k):                              # B(k)(-1/2) = 0, cleared of denominators
    c = stern(k); dg = len(c) - 1
    return sum(c[i] * (-1) ** i * 2 ** (dg - i) for i in range(len(c))) == 0
N = 6000
P = [k for k in range(1, N) if div5(k)]; Q = [k for k in range(1, N // 5) if div5(5 * k)]
d566, o1 = entry("A391566"); d346, o2 = entry("A391346"); assert o1 == 1 and o2 == 1
assert P[:len(d566)] == d566 and Q[:len(d346)] == d346
assert all(k % 5 == 0 for k in P) and P[:len(Q)] == [5 * k for k in Q][:len(P)]
assert all(sum(c * 2 ** i for i, c in enumerate(stern(k))) == k for k in range(N))    # B(k,2) = k
print("A391566/A391346: definitions = data (%d, %d terms); A391566(n) = 5*A391346(n) for all %d members below %d"
      % (len(d566), len(d346), len(P), N))
print("ALL OK")
