"""Exact checks for three OEIS statements: A402341 (2-adic valuation of central coefficients),
A401159 (binary matrices with at most two 1's per line), A399155 (smallest versus largest prime factor).

Standard Python 3 only.  Run:  python3 verify.py
"""
from itertools import product
from math import comb

A402341 = [1, 1, 16, 192, 2736, 39280, 577744, 8582336, 128912240, 1947652092, 29632604816,
           452466790336, 6942916764720, 106788367505456, 1648570691046736, 25491847538274240,
           395320344293410544, 6137695417757646851, 95516115829966102480, 1487718892458984362752]
A401159_ROWS = [[2], [4, 16], [7, 49, 265], [11, 121, 1081, 7343], [16, 256, 3481, 37441, 304186],
                [22, 484, 9367, 149311, 1859926, 17525812], [29, 841, 22009], [37, 1369, 46585],
                [46, 2116, 90811]]
A399155 = [0, 0, 0, 0, 1, 0, 1, 1, 3, 0, 2, 0, 5, 4, 5, 0, 5, 0, 6, 7, 9, 0, 8, 6, 11, 8, 10, 0, 9, 0,
           9, 13, 15, 11, 14, 0, 17, 16, 14, 0, 15, 0, 18, 15, 21, 0, 16, 15, 17, 22, 22, 0, 23, 21,
           20, 25, 27, 0, 24, 0, 29, 22, 29, 26, 27, 0, 30, 31, 25, 0, 32, 0, 35, 26, 34]


def v2(x):
    assert x != 0
    return (x & -x).bit_length() - 1


def s2(x):
    return bin(x).count('1')


# ---------------------------------------------------------------- A402341
def central_coefficients(m, nmax):
    """Central coefficients of (1 + x + ... + x^(2^m - 1))^n for n = 0..nmax."""
    width = 2 ** m
    poly, out = [1], []
    for n in range(nmax + 1):
        out.append(poly[(width - 1) * n // 2])
        new, window = [0] * (len(poly) + width - 1), 0     # multiply by 1 + x + ... + x^(width-1)
        for i in range(len(new)):
            if i < len(poly):
                window += poly[i]
            if i >= width:
                window -= poly[i - width]
            new[i] = window
        poly = new
    return out


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def ell(k):
    """ell_k(w): L_k(u) = u^(2^k) ell_k(u^-2), where L_k(y + 1/y) = y^(2^k) + y^(-2^k)."""
    p = [1, -2]                                            # ell_1 = 1 - 2w
    for i in range(1, k):
        p = pmul(p, p)
        p[2 ** i] -= 2                                     # ell_{i+1} = ell_i^2 - 2 w^(2^i)
        while p[-1] == 0:
            p.pop()
    return p


def in_A(p):
    """Constant term 1 and v2(coefficient of w^j) >= s2(j) + 1 for all j >= 1."""
    return p[0] == 1 and all(c == 0 or v2(c) >= s2(j) + 1 for j, c in enumerate(p) if j)


# ---------------------------------------------------------------- A401159
def brute_matrices(n, m):
    count = 0
    for bits in product((0, 1), repeat=n * m):
        rows = [bits[i * m:(i + 1) * m] for i in range(n)]
        if all(sum(r) <= 2 for r in rows) and all(sum(r[j] for r in rows) <= 2 for j in range(m)):
            count += 1
    return count


# ---------------------------------------------------------------- A399155
def sieve_factors(limit):
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    gpf = [0] * (limit + 1)
    for i in range(2, limit + 1):
        q = i // spf[i]
        gpf[i] = spf[i] if q == 1 else max(spf[i], gpf[q])
    return spf, gpf


if __name__ == '__main__':
    # A402341 and its generalisation
    for m, nmax in [(1, 600), (2, 600), (3, 500), (4, 500), (5, 300), (6, 200)]:
        c = central_coefficients(m, nmax)
        if m == 4:
            assert c[:len(A402341)] == A402341
        for n in range(2, nmax + 1, 2):
            assert v2(c[n]) == s2((2 ** m - 1) * n // 2), (m, n)
    print('A402341: v2(central coefficient) = s2((2^m-1) n/2) for even n; m = 1..6, n up to 600/600/500/500/300/200')
    for k in range(1, 9):
        p = ell(k)
        assert len(p) == 2 ** (k - 1) + 1 and abs(p[-1]) == 2
        assert all(v2(cj) >= s2(j) + 1 for j, cj in enumerate(p) if 0 < j < 2 ** (k - 1) and cj)
        assert in_A(pmul(p, p))
    for m in range(2, 6):                                   # G_m^(2N) lies in A
        g = [1]
        for k in range(1, m):
            g = pmul(g, ell(k))
        g2 = pmul(g, g)
        power = [1]
        for big_n in range(1, 8):
            power = pmul(power, g2)
            assert in_A(power), (m, big_n)
    print('A402341: the lemmas on ell_k and on the class A hold for k <= 8, m <= 5, N <= 7')

    # A401159
    for n in range(1, 10):
        t2 = (1 + n * (n + 1) // 2) ** 2
        t3n = 8 + 8 * n + 22 * n ** 2 + 13 * n ** 3 + n ** 4 + 3 * n ** 5 + n ** 6
        assert t3n % 8 == 0
        row = A401159_ROWS[n - 1]
        if n >= 2:
            assert row[1] == t2, n
        if n >= 3:
            assert row[2] == t3n // 8, n
        if n <= 5:
            assert brute_matrices(n, 2) == t2 and brute_matrices(n, 3) == t3n // 8, n
    print('A401159: T(n,2) and T(n,3) agree with the entry for n <= 9 and with brute force for n <= 5')

    # A399155
    LIMIT = 200000
    spf, gpf = sieve_factors(LIMIT)
    f, g = [0] * (LIMIT + 1), [0] * (LIMIT + 1)
    for n in range(2, LIMIT + 1):
        f[n] = 1 + f[n - spf[n]]
        g[n] = 1 + g[n - gpf[n]]
    a = [f[n] - g[n] for n in range(LIMIT + 1)]
    assert a[2:2 + len(A399155)] == A399155
    occurrences = {}
    for n in range(2, LIMIT + 1):
        assert a[n] >= 0
        assert (a[n] == 0) == (n == 4 or spf[n] == n)
        assert 5 * g[n] <= 2 * n + 2
        if n % 2 == 0:
            assert f[n] == n // 2 and 10 * a[n] >= n - 4
        else:
            assert f[n] == 1 + (n - spf[n]) // 2
            if spf[n] != n:
                assert 10 * a[n] + 5 * spf[n] >= n + 6
        occurrences.setdefault(a[n], []).append(n)
    small = {k: occurrences.get(k, []) for k in range(1, 11)}
    assert small[1] == [6, 8, 9] and small[2] == [12] and small[3] == [10] and small[4] == [15]
    assert all(max(v) <= 10 * k + 30 for k, v in small.items() if v)
    print('A399155: a(n) >= 0, zeros, bounds for n <=', LIMIT, '; a(n) = k for k = 1..10 at', small)
