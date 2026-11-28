"""A401673 check (Opus A). Exact integers only.
Run from the lab root:  .venv/bin/python research/A401673/opus-a/verify.py
1. Own transfer matrix (cell pairings of the 2n x 2n board: right, down,
   down-left, down-right; weight x per diagonal piece) reproduces the b-file
   rows for n <= N_TM, including row sums and T(n,0).
2. Brute force of the lemmas of PROOF.md for n <= N_LEM: the diagonal graph on
   black cells has exactly one perfect matching, and after deleting EE(a,b) and
   OO(c,d) it has Delannoy D(c-a,d-b) perfect matchings (0 unless c>=a, d>=b);
   the same for white cells via the column reflection; and the sum over pairs
   of disjoint orthogonal dominoes of N_black*N_white equals n^2(n+1).
3. The b-file (rows n=0..10) satisfies T(n,n^2)=1 and T(n,n^2-1)=n^2(n+1)."""
import os, platform
from functools import lru_cache
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
N_TM, N_LEM = 5, 6

def rows_from_bfile():
    vals = [int(l.split()[1]) for l in open(os.path.join(HERE, "b401673.txt"))
            if l.strip() and not l.startswith("#")]
    rows, i = [], 0
    for n in range(11):
        rows.append(vals[i:i + n * n + 1]); i += n * n + 1
    assert i == len(vals)
    return rows

def tm_poly(h, w):
    """Coefficient list in x of tilings of h x w by dominoes and diagonal domicules."""
    states = {0: {0: 1}}
    for p in range(h * w):
        r, c = divmod(p, w)
        moves = []
        if c + 1 < w: moves.append((1, 0))
        if r + 1 < h:
            if c > 0: moves.append((w - 1, 1))
            moves.append((w, 0))
            if c + 1 < w: moves.append((w + 1, 1))
        new = {}
        for s, poly in states.items():
            if s & 1:
                outs = [(s >> 1, 0)]
            else:
                outs = [((s | (1 << d)) >> 1, e) for d, e in moves if not (s >> d) & 1]
            for t, e in outs:
                tp = new.setdefault(t, {})
                for k, v in poly.items():
                    tp[k + e] = tp.get(k + e, 0) + v
        states = new
    poly = states.get(0, {})
    return [poly.get(k, 0) for k in range(max(poly) + 1)] if poly else [0]

def delannoy(a, b):
    return sum(comb(a, k) * comb(b, k) * 2 ** k for k in range(min(a, b) + 1))

def count_pm(vertices, adj):
    vs = sorted(vertices); idx = {v: i for i, v in enumerate(vs)}
    nb = [[idx[u] for u in adj(v) if u in idx] for v in vs]
    @lru_cache(maxsize=None)
    def f(mask):
        if mask == 0: return 1
        i = (mask & -mask).bit_length() - 1
        return sum(f(mask & ~(1 << i) & ~(1 << j)) for j in nb[i] if (mask >> j) & 1)
    return f((1 << len(vs)) - 1)

def lemmas(n):
    N = 2 * n
    diag = lambda v: [(v[0] + di, v[1] + dj) for di in (-1, 1) for dj in (-1, 1)]
    black = {(i, j) for i in range(N) for j in range(N) if (i + j) % 2 == 0}
    white = {(i, j) for i in range(N) for j in range(N) if (i + j) % 2 == 1}
    assert count_pm(black, diag) == 1 and count_pm(white, diag) == 1
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(n):
                    exp = delannoy(c - a, d - b) if c >= a and d >= b else 0
                    got = count_pm(black - {(2 * a, 2 * b), (2 * c + 1, 2 * d + 1)}, diag)
                    assert got == exp, (n, a, b, c, d, got, exp)
                    expw = delannoy(c - a, b - d) if c >= a and b >= d else 0
                    gotw = count_pm(white - {(2 * a, 2 * b + 1), (2 * c + 1, 2 * d)}, diag)
                    assert gotw == expw, (n, a, b, c, d, gotw, expw)
    # all pairs of disjoint orthogonal dominoes, counted by brute force matchings
    doms = [((i, j), (i, j + 1)) for i in range(N) for j in range(N - 1)] + \
           [((i, j), (i + 1, j)) for i in range(N - 1) for j in range(N)]
    total = 0
    for x in range(len(doms)):
        for y in range(x + 1, len(doms)):
            cells = set(doms[x]) | set(doms[y])
            if len(cells) < 4: continue
            nbk = count_pm(black - cells, diag)
            if nbk: total += nbk * count_pm(white - cells, diag)
    assert total == n * n * (n + 1), (n, total)

def main():
    print("python", platform.python_version())
    rows = rows_from_bfile()
    assert rows[1] == [2, 1] and rows[2] == [36, 126, 105, 12, 1] and \
        rows[3] == [6728, 84132, 413932, 934213, 1000638, 491689, 99554, 6638, 36, 1]
    print("b-file rows 0..3 agree with the %e triangle")
    for n in range(N_TM + 1):
        q = tm_poly(2 * n, 2 * n) if n else [1]
        assert all(v == 0 for v in q[1::2]), n           # even number of diagonal pieces
        assert q[0::2] == rows[n], n
    print(f"own transfer matrix == b-file rows for n <= {N_TM} (odd coefficients vanish)")
    for n in range(1, N_LEM + 1):
        lemmas(n)
    print(f"lemmas (unique diagonal matching, Delannoy counts black/white, n^2(n+1) sum) OK for n <= {N_LEM}")
    for n in range(11):
        assert rows[n][n * n] == 1, n
        if n >= 1: assert rows[n][n * n - 1] == n * n * (n + 1), n
    print("b-file: T(n,n^2)=1 for n<=10, T(n,n^2-1)=n^2(n+1) for 1<=n<=10")
    print("ALL CHECKS PASSED")

if __name__ == "__main__":
    main()
