"""A395009: exact check of a(n) = n - F_m (m = least odd index with phi^-m <= {phi n}).

All comparisons are exact: a number (a + b*sqrt5)/2 is stored as the integer pair (a, b).
"""
from math import isqrt
import sys

def sign(a, b):
    """Sign of a + b*sqrt(5) for integers a, b."""
    if a >= 0 and b >= 0:
        return 1 if (a or b) else 0
    if a <= 0 and b <= 0:
        return -1
    s = a * a - 5 * b * b          # a, b of opposite signs
    return (1 if s > 0 else -1) * (1 if a > 0 else -1)

def frac(n):
    """{phi n} as a pair: (n - 2*floor(phi n) + n*sqrt5)/2."""
    fl = (n + isqrt(5 * n * n)) // 2
    return (n - 2 * fl, n)

def less(x, y):
    return sign(x[0] - y[0], x[1] - y[1]) < 0

def brute(n, fr):
    for k in range(n - 1, 0, -1):
        if less(fr[k], fr[n]):
            return k
    return 0

def formula(n, fr, fib):
    m = 1
    while True:                    # phi^-m = F_m*phi - F_{m+1} for odd m
        p = (fib[m] - 2 * fib[m + 1], fib[m])
        if not less(fr[n], p):     # phi^-m <= {phi n}
            return n - fib[m]
        m += 2

N = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
fib = [0, 1]
while len(fib) < 80:
    fib.append(fib[-1] + fib[-2])
fr = [None] + [frac(n) for n in range(1, N + 1)]
bfile = {int(l.split()[0]): int(l.split()[1]) for l in open('b395009.txt') if l.strip() and l[0] != '#'}
odd_fib = {fib[m] for m in range(1, 80, 2)}
zeros = []
for n in range(1, N + 1):
    b, f = brute(n, fr), formula(n, fr, fib)
    assert b == f, (n, b, f)
    if n in bfile:
        assert b == bfile[n], (n, b, bfile[n])
    assert (b == 0) == (n in odd_fib), n
    if b == 0:
        zeros.append(n)
    # one-sided lemma: 0 < d < F_m (m odd >= 3)  =>  {phi d} >= phi^-(m-2)
for m in range(3, 22, 2):
    p = (fib[m - 2] - 2 * fib[m - 1], fib[m - 2])
    for d in range(1, min(fib[m], N + 1)):
        assert not less(fr[d], p), (m, d)
print(f'n = 1..{N}: brute force = formula = b-file ({len(bfile)} terms); zeros: {zeros}')
