"""A400474 check: a(n) = (n^2 - 4n + c)/3, c = 6,-3,4,3,0,-5 for n = 0..5 mod 6.

Exact integer / sympy arithmetic.  Usage: python verify.py [b400474.txt]
"""
import sys
from itertools import product
import sympy as sp

C = {0: 6, 1: -3, 2: 4, 3: 3, 4: 0, 5: -5}


def conj(n):
    v = n * n - 4 * n + C[n % 6]
    assert v % 3 == 0
    return v // 3


def count_direct(n, p, q, r):        # the OEIS program's cnt(): integer angles x,y,z (units pi/n)
    t = 0
    for x in range(p + 1, n):
        for y in range(q + 1, n):
            z = 2 * n - x - y
            if r < z < n and x != y != z != x:
                t += 1
    return t


def feasible(n):                     # floors (p,q,r) of real angles A,B,C > 0 with A+B+C = n
    for s in (n - 2, n - 1, n):
        m = 0 if s < n else 1
        for p in range(m, n):
            for q in range(m, n - p):
                r = s - p - q
                if r >= m:
                    yield p, q, r


def a_brute(n):
    return max(count_direct(n, *t) for t in feasible(n))


def distinct_total(n):               # ordered triples of distinct positive integers with sum n
    return (n - 1) * (n - 2) // 2 - 3 * ((n - 1) // 2) + 2 * (n % 3 == 0)


def g(n, k):                         # Lemma 3: ordered (v,w), v+w=k, distinct, both != u = n-k
    return k - 1 - (k % 2 == 0) - 2 * (2 * k >= n + 1) + 2 * (3 * k == 2 * n)


def g_direct(n, k):
    u = n - k
    return sum(1 for v in range(1, k) if v != k - v and v != u and k - v != u)


def E(n, p):
    return sum(g(n, k) for k in range(3, p + 1))


def E0(p):                           # sum_{k<=p} G(k), G(k) = k-1-[k even]
    return p * (p - 1) // 2 - p // 2


def a_closed(n):                     # Theorem: balanced floors
    t, rho = divmod(n - 2, 3)
    return distinct_total(n) - (3 - rho) * E0(t) - rho * E0(t + 1)


def main():
    # 1. Lemma 3 (g) and Lemma 2 (inclusion-exclusion) against direct counting
    for n in range(3, 201):
        assert all(g(n, k) == g_direct(n, k) for k in range(3, n)), n
    for n in range(3, 41):
        for p, q, r in feasible(n):
            assert count_direct(n, p, q, r) == distinct_total(n) - E(n, p) - E(n, q) - E(n, r), (n, p, q, r)
    print("Lemmas 2-3: N(p,q,r) = T(n) - E(p) - E(q) - E(r) for all feasible floors, n <= 40; g formula n <= 200")

    # 2. brute force of the OEIS program vs closed form
    for n in range(3, 61):
        assert a_brute(n) == a_closed(n) == conj(n), n
    print("brute force over all feasible floor triples = closed form = conjecture, 3 <= n <= 60")

    # 3. Lemma 4/5: minimum of E(p)+E(q)+E(r) over p+q+r = n-2 is at the balanced triple
    for n in range(3, 401):
        t, rho = divmod(n - 2, 3)
        best = min(E(n, p) + E(n, q) + E(n, n - 2 - p - q)
                   for p in range(n - 1) for q in range(n - 1 - p))
        assert best == (3 - rho) * E0(t) + rho * E0(t + 1), n
    print("minimum over p+q+r=n-2 attained by balanced floors, 3 <= n <= 400")

    # 4. symbolic identity in every class n = 12j + i
    j = sp.symbols("j", integer=True, nonnegative=True)
    for i in range(12):
        n = 12 * j + i
        t0, rho = divmod(i - 2, 3)               # n-2 = 3t + rho with t = 4j + t0
        t = 4 * j + t0
        E0s = lambda p, par: p * (p - 1) / 2 - (p - par) / 2   # floor(p/2) with p = par mod 2
        par_t = t0 % 2
        total = (n - 1) * (n - 2) / 2 - 3 * (6 * j + (i - 1) // 2) + 2 * (i % 3 == 0)
        closed = total - (3 - rho) * E0s(t, par_t) - rho * E0s(t + 1, 1 - par_t)
        assert sp.expand(closed - (n ** 2 - 4 * n + C[i % 6]) / 3) == 0, i
    print("closed form == (n^2-4n+c)/3 as polynomials in j for n = 12j+i, i = 0..11")
    for n in range(3, 2001):
        assert a_closed(n) == conj(n), n

    # 5. b-file
    if len(sys.argv) > 1:
        cnt = 0
        for line in open(sys.argv[1]):
            if line.strip() and not line.startswith("#"):
                n, v = map(int, line.split())
                assert v == conj(n) == a_closed(n), n
                cnt += 1
        print(f"b-file: {cnt} terms match")


if __name__ == "__main__":
    main()
