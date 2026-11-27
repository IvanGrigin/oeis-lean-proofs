"""OEIS-B4: exact checks for A397265, A193656, A127276, A025191."""
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb, factorial
from itertools import permutations, product

# ---------------- A397265: a(n) = A007808(n) - n! -------------------------------------
@lru_cache(maxsize=None)
def r(m, n, k):
    if k < 0:
        return 0
    if n == 0:
        return int(k == 0)
    return (sum(comb(n, i) * r(m, n - i, k) for i in range(1, min(m - 1, n) + 1))
            + sum(comb(n, i) * r(m, n - i, k - 1) for i in range(m, n + 1)))

def weak_orders_one_tie(n):
    """Brute force: weak orders of n runners with exactly one block of size >= 2."""
    count = 0
    for ranks in product(range(n), repeat=n):
        used = sorted(set(ranks))
        if used != list(range(len(used))):
            continue
        sizes = [ranks.count(v) for v in used]
        count += sum(1 for s in sizes if s >= 2) == 1
    return count

A007808 = [1, 1]                                   # a(0), a(1); a(k+1) = (k+1) a(k) + a(1) + ... + a(k)
for k in range(1, 60):
    A007808.append((k + 1) * A007808[k] + sum(A007808[1:k + 1]))
assert A007808[:12] == [1, 1, 3, 13, 69, 431, 3103, 25341, 231689, 2345851, 26065011, 315386633]
DATA = [0, 1, 7, 45, 311, 2383, 20301, 191369, 1982971, 22436211, 275469833, 3649696141]
assert [r(2, n, 1) for n in range(1, 13)] == DATA
for n in range(1, 8):
    assert weak_orders_one_tie(n) == r(2, n, 1), n
for n in range(1, 60):
    a = r(2, n, 1)
    assert a == sum(comb(n, s) * factorial(n - s + 1) for s in range(2, n + 1))
    assert a == A007808[n] - factorial(n)
    assert a == 1 - factorial(n) + n * sum(factorial(n) // factorial(s) for s in range(2, n + 1))
print('A397265: recurrence = brute force (n <= 7) = sum formula = A007808(n) - n! = closed form, n < 60')

# ---------------- A193656: Q-residue ---------------------------------------------------
def q_residue(p):
    """p = [p(0), ..., p(n)] (descending powers); Q = all-ones triangle; apply the downstep n times."""
    while len(p) > 1:
        n = len(p) - 1
        new = [0] * n                               # degree n-1
        for i in range(n):                          # p(i) * q(n-1-i, x), q(k, x) = x^k + ... + 1
            for j in range(n - 1 - i + 1):
                new[i + j] += p[i]
        new[-1] += p[n]
        p = new
    return p[0]

DATA = [1, 7, 43, 247, 1363, 7327, 38683, 201607, 1040803, 5335087, 27199723, 138095767]
for n in range(0, 40):
    # row n of the triangle p(n,k) = 2^(n-k) 5^k, as coefficients p(0..n) exactly as in the entry's program
    val = q_residue([2 ** (n - k) * 5 ** k for k in range(n + 1)])
    assert val == 3 * 5 ** n - 2 * 4 ** n, n
    if n < len(DATA):
        assert val == DATA[n]
print('A193656: Q-residue computed from the definition = 3*5^n - 2*4^n for n < 40')

# ---------------- A127276: Hankel transform of A127275 --------------------------------
def det(M):
    M = [[Fr(x) for x in row] for row in M]
    n, d = len(M), Fr(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]; d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            if f:
                M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return d

A127275 = [1, 1, 2, 4, 6, -4, -100, -664, -3514, -16916, -77388, -343144, -1490148, -6376616]
a = lambda n: comb(2 * n, n) - Fr(4 ** n, 4) + (Fr(1, 4) if n == 0 else 0)
assert [a(n) for n in range(14)] == A127275
# the coefficients really are those of (sqrt(1-4x) - x)/(1-4x): (1-4x) * A(x) + x = sqrt(1-4x)
N = 40
lhs = [a(n) - (4 * a(n - 1) if n else 0) + (1 if n == 1 else 0) for n in range(N)]
sq = [Fr(1)] + [Fr(-2 * comb(2 * n - 2, n - 1), n) for n in range(1, N)]       # sqrt(1-4x)
assert lhs == sq
DATA = [1, 1, -2, -16, -64, -208, -608, -1664, -4352, -11008, -27136, -65536, -155648]
for n in range(0, 31):
    h = det([[a(i + j) for j in range(n + 1)] for i in range(n + 1)])
    assert h == 2 ** n - Fr(n * (n + 1) * 2 ** n, 4), n
    assert det([[comb(2 * (i + j), i + j) for j in range(n + 1)] for i in range(n + 1)]) == 2 ** n
    if n < len(DATA):
        assert h == DATA[n]
print('A127276: Hankel determinants = 2^n - n(n+1)2^(n-2) for n <= 30; central binomial Hankel = 2^n')

# ---------------- A025191: half-row sums of A025177 ------------------------------------
N4 = 200
tri = [[1]]
for n in range(1, N4):
    prev = tri[-1]
    g = lambda k: prev[k] if 0 <= k < len(prev) else 0
    tri.append([g(k - 2) + g(k - 1) + g(k) for k in range(2 * n + 1)])
T = [[1], [1, 0, 1]]
for n in range(2, N4):
    prev = T[-1]
    g = lambda k: prev[k] if 0 <= k < len(prev) else 0
    T.append([g(k - 2) + g(k - 1) + g(k) for k in range(2 * n + 1)])
assert sum(T[:6], []) == [1,1,0,1,1,1,2,1,1,1,2,4,4,4,2,1,1,3,7,10,12,10,7,3,1,1,4,11,20,29,32,29,20,11,4,1]
S = [sum(tri[n][:n + 1]) for n in range(N4)]
assert S[:14] == [1,2,6,17,50,147,435,1290,3834,11411,34001,101400,302615,903632]
A081673 = [3 ** n - 1 + tri[n][n] for n in range(N4)]
assert A081673[:14] == [1,3,11,33,99,293,869,2579,7667,22821,68001,202799,605229,1807263]
a = [sum(T[n][:n + 1]) for n in range(N4)]
assert a[:15] == [1,1,4,11,33,97,288,855,2544,7577,22590,67399,201215,601017,1795966]
for n in range(1, N4):
    assert a[n] == S[n] - S[n - 1] and 2 * a[n] == A081673[n] - A081673[n - 1], n
print(f'A025191: a(n) = A027914(n) - A027914(n-1) = (A081673(n) - A081673(n-1))/2 for 1 <= n < {N4}')
