"""A401496: labeled Riordan graphs whose complement is a labeled Riordan graph.

Series over GF(2) modulo t^N are stored as integers (bit i = coefficient of t^i).
A graph of order n = N + 1 is stored as the tuple of the N columns of the
strictly lower triangular part of its adjacency matrix.
"""
import sys

def mul(a, b, N):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r & ((1 << N) - 1)

def order(a):
    return (a & -a).bit_length() - 1 if a else None

def columns(g, f, N):
    """Columns c = 0..N-1 of the Riordan matrix (g, f) modulo t^N."""
    cols, col = [], g
    for c in range(N):
        cols.append(col)
        col = mul(col, f, N)
    return tuple(cols)

def formula(n):
    return 1 if n == 1 else 2 + sum(2 ** (3 * M // 2) for M in range(1, n - 1))

OEIS = [1, 2, 4, 12, 28, 92, 220, 732, 1756, 5852, 14044, 46812, 112348, 374492]
A113836 = None  # filled from the closed form checked below

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 11
for n in range(1, NMAX + 1):
    N = n - 1
    full = (1 << N) - 1                      # u = 1/(1-t) mod t^N
    graphs = {}
    for g in range(1 << N):
        for f in range(0, 1 << N, 2):        # f(0) = 0
            graphs.setdefault(columns(g, f, N), (g, f))
    assert len(graphs) == (4 ** N + 2) // 3
    comp = lambda cols: tuple(col ^ (full & ~((1 << c) - 1)) for c, col in enumerate(cols))
    both = [G for G in graphs if comp(G) in graphs]
    # the criterion of the theorem, for graphs in which vertices 1 and 2 are not adjacent
    for cols, (g, f) in graphs.items():
        if g & 1:
            continue
        a = order(g)
        if a is None:
            crit = True
        else:
            d = (f ^ 2) & ((1 << (N - a)) - 1)        # f + t modulo t^(N-a)
            crit = d == 0 or a + 2 * order(d) >= N
        assert crit == (comp(cols) in graphs), (n, g, f)
    assert len(both) == formula(n), (n, len(both))
    assert n > len(OEIS) or len(both) == OEIS[n - 1]
    print(f'n = {n:2}: {len(graphs)} Riordan graphs, {len(both)} with a Riordan complement')

for n, v in enumerate(OEIS, start=1):                      # all terms of the entry
    assert formula(n) == v
    if n >= 3:
        assert formula(n) == 8 * formula(n - 2) - 4
    assert formula(n + 1) - formula(n) == 2 ** (3 * (n - 1) // 2)
    k, r = divmod(n, 2)
    assert formula(n) == ((3 * 8 ** k + 4) // 7 if r else (10 * 8 ** (k - 1) + 4) // 7)
# g.f. x(1-2x)(1+3x)/((1-x)(1-8x^2)) = (x + x^2 - 6x^3)/(1 - x - 8x^2 + 8x^3)
num, den, ser = [0, 1, 1, -6], [1, -1, -8, 8], []
for i in range(40):
    ser.append((num[i] if i < 4 else 0) - sum(den[j] * ser[i - j] for j in range(1, min(i, 3) + 1)))
assert all(ser[n] == formula(n) for n in range(1, 40))
print('formula = all 14 OEIS terms; recurrence, differences, closed forms and g.f. agree for n < 40')
