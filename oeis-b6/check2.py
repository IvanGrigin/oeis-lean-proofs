# Fav 5.2, 29.11.2026.  Second batch of OEIS-B5.  Independent check of the DEFINITIONS used in
# the Lean files A401709, A399232 (iii), A400194, A395896, A385302, ColoredPartitions (written from
# the Lean definitions, not from the helpers' scripts) against the data terms of the live OEIS
# entries (JSON files fetched from oeis.org; directory given as argument), and of the proved
# statements on small cases.  Exact integer arithmetic, standard library only.
import json, sys
from math import gcd, lcm, prod, isqrt
S = sys.argv[1]
def entry(i):
    d = json.load(open(f"{S}/{i}.json")); r = d["results"][0] if isinstance(d, dict) else d[0]
    return [int(x) for x in r["data"].split(",")], int(str(r["offset"]).split(",")[0])
def divisors(n): return [d for d in range(1, n + 1) if n % d == 0]
def rad(m):
    r, p = 1, 2
    while p * p <= m:
        if m % p == 0:
            r *= p
            while m % p == 0: m //= p
        p += 1
    return r * (m if m > 1 else 1)

# ---- A401709: a(n) = sigma(n)/d, d = largest divisor of sigma(n) coprime to n; A306682 = gcd(sigma, pod)
def sigma(n): return sum(divisors(n))
def a709(n):
    s = sigma(n); return s // max(e for e in divisors(s) if gcd(e, n) == 1)
def a682(n): return gcd(sigma(n), prod(divisors(n)))
d709, o = entry("A401709"); d682, o2 = entry("A306682"); assert o == 1 and o2 == 1
assert [a709(n) for n in range(1, len(d709) + 1)] == d709
assert [a682(n) for n in range(1, len(d682) + 1)] == d682
assert all(a709(n) % a682(n) == 0 for n in range(1, 1500))
print("A401709/A306682: definition = data (%d, %d terms); divisibility for n < 1500" % (len(d709), len(d682)))

# ---- A399232 (iii): a(n) is not x(x-1) when 2n+1 is not squarefree
def a232(n): return sum(pow(k, 4 * n + 1, 2 * n + 1) for k in range(1, 4 * n + 3))
d, o = entry("A399232"); assert o == 1
assert [a232(n) for n in range(1, len(d) + 1)] == d
cnt = 0
for n in range(1, 1200):
    m = 2 * n + 1
    if rad(m) != m:
        v = a232(n); x = (1 + isqrt(1 + 4 * v)) // 2; cnt += 1
        assert x * (x - 1) != v and (x + 1) * x != v and (x - 1) * (x - 2) != v
print("A399232: definition = data (%d terms); (iii) for the %d non-squarefree 2n+1 with n < 1200" % (len(d), cnt))

# ---- A400194 / A400195, literally as in the Lean file: Cut, below, blk
def blocks(n):
    D = divisors(n)
    cuts = [(e, f) for e in D for f in D
            if e < f and not any(e < g < f for g in D) and 2 * e < f]
    below = lambda d: len([c for c in cuts if c[1] <= d])
    return [[x for x in D if below(x) == below(d)] for d in D]
def a194(n): return max(len(b) for b in blocks(n))
def a195(n): return max(len([x for x in b if x % 2]) for b in blocks(n))
def v2(m):
    c = 0
    while m % 2 == 0: m //= 2; c += 1
    return c
d194, o = entry("A400194"); d195, o2 = entry("A400195"); assert o == 1 and o2 == 1
assert [a194(n) for n in range(1, len(d194) + 1)] == d194
assert [a195(n) for n in range(1, len(d195) + 1)] == d195
assert all(a194(n) == (v2(n) + 1) * a195(n) for n in range(1, 1500))
print("A400194/A400195: definition = data (%d, %d terms); identity for n < 1500" % (len(d194), len(d195)))

# ---- A395896, literally: m = product of prime(i+1) over the 1-bits i of n; k in [1, m^2)
PR = [2, 3, 5, 7, 11, 13]
def m565(n): return prod(PR[i] for i in range(n.bit_length()) if n >> i & 1)
d565, o = entry("A019565"); assert o == 0
assert [m565(n) for n in range(32)] == d565[:32]
def a896(n):
    m = m565(n); N = m * m + 1
    r = [1] * (N + 1)                      # radical sieve
    for p in range(2, N + 1):
        if r[p] == 1:
            for q in range(p, N + 1, p): r[q] *= p
    return sum(1 for k in range(1, m * m) if m % r[k] == 0 and m % r[k + 1] == 0)
d896, o = entry("A395896"); assert o == 0
T = min(len(d896), 32)
v = [a896(n) for n in range(T)]
assert v == d896[:T] and all(v[n] == 0 for n in range(0, T, 2))
print("A395896: definition = data (first %d terms); zero at even n" % T)

# ---- A385302: lcm{n^k - 1 : 1 <= k <= n} = prod Phi_k(n)
def phi_vals(n, K):                        # Phi_k(n) by exact division, k = 1..K
    ph = {}
    for k in range(1, K + 1):
        q = n ** k - 1
        for dd in divisors(k)[:-1]:
            assert q % ph[dd] == 0; q //= ph[dd]
        ph[k] = q
    return ph
def A302(n): return lcm(*[n ** k - 1 for k in range(1, n + 1)]) if n else 1
d302, o = entry("A385302"); assert o == 0
assert [A302(n) for n in range(len(d302))] == d302
assert A302(0) == 1 and A302(1) == 0       # empty product; Phi_1(1) = 0
for n in range(2, 40):
    assert A302(n) == prod(phi_vals(n, n).values())
print("A385302: definition = data (%d terms); product formula for n < 40" % len(d302))

# ---- Coloured partitions, literally: multisets of pairs (part, colour), parts >= 1 summing to n
def colparts(m, n):
    pairs = [(p, c) for p in range(1, n + 1) for c in range(m)]
    def rec(rest, i):
        if rest == 0: yield (); return
        for j in range(i, len(pairs)):
            if pairs[j][0] <= rest:
                for t in rec(rest - pairs[j][0], j): yield (pairs[j],) + t
    return rec(n, 0)
def stats(m, n):
    A = [0] * m; N = 0; D = {dd: 0 for dd in (1, 2, 3, 4)}
    for M in colparts(m, n):
        N += 1; A[sum(c for _, c in M) % m] += 1
        for dd in D: D[dd] += all(p % dd == 0 for p, _ in M)
    return A, N, D
def series(dd, k, L):                      # coefficients of prod_j (1 - x^(dd j))^(-k)
    c = [1] + [0] * L
    for _ in range(k):
        for j in range(dd, L + 1, dd):
            for i in range(j, L + 1): c[i] += c[i - j]
    return c
L = 11
E = {i: entry(i)[0] for i in ("A392002", "A389343", "A390208", "A390217", "A387957")}
for m in (2, 3, 4):
    for n in range(L + 1):
        A, N, D = stats(m, n)
        assert N == series(1, m, L)[n] == D[1]
        for dd in (2, 3, 4):
            if m % dd == 0: assert D[dd] == series(dd, m, L)[n]      # Dentry dd m, same colours
        if m == 2:
            assert A[1] == E["A392002"][n]
        if m == 3:
            assert A[0] == E["A389343"][n] and A[1] == E["A390208"][n] == A[2]
        if m == 4:
            assert A[0] == E["A390217"][n] and A[1] == E["A387957"][n] == A[3]
# the identities use Dentry d k with k colours (k != m): count them from the definition as well
def Dentry(dd, k, n): return sum(1 for M in colparts(k, n) if all(p % dd == 0 for p, _ in M))
def Nentry(k, n): return sum(1 for _ in colparts(k, n))
def Aentry(m, r, n): return sum(1 for M in colparts(m, n) if sum(c for _, c in M) % m == r)
for n in range(L + 1):
    assert 2 * Aentry(2, 1, n) + Dentry(2, 1, n) == Nentry(2, n)
    assert 3 * Aentry(3, 0, n) == Nentry(3, n) + 2 * Dentry(3, 1, n)
    assert 3 * Aentry(3, 1, n) + Dentry(3, 1, n) == Nentry(3, n)
    assert 4 * Aentry(4, 0, n) == Nentry(4, n) + Dentry(2, 2, n) + 2 * Dentry(4, 1, n)
    assert 4 * Aentry(4, 1, n) + Dentry(2, 2, n) == Nentry(4, n)
    for dd, k in ((2, 1), (3, 1), (2, 2), (4, 1)):
        assert Dentry(dd, k, n) == series(dd, k, L)[n]
print("A392002, A389343, A390208, A390217, A387957: definition = data and the five identities for n <= %d" % L)
print("ALL OK")
