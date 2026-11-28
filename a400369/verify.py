"""A400369 check: a(k) <= a(n) + 1 for all k < n.

Exact integer arithmetic throughout.  Usage: python verify.py
"""
import itertools, random
from math import comb, isqrt
import numpy as np

DATA = [int(x) for x in (
    "3,4,5,4,5,6,5,6,6,5,6,6,6,7,7,6,7,7,7,6,7,7,7,8,7,7,8,8,8,7,8,8,8,8,"
    "7,8,9,8,8,8,8,9,9,8,8,9,9,9,9,8,9,9,9,9,9,8,9,9,9,9,10,9,9,9,9,9,10,"
    "10,10,9,9,10,10,10,10,10,9,10,10,10,10,10,10,9,10,10,10,10,10,10,10,10").split(",")]


def triangles(N, edges):
    adj = [0] * N
    for i, j in edges:
        assert i != j
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return sum(bin(adj[i] & adj[j] & ~((1 << (j + 1)) - 1)).count("1")
               for i in range(N) for j in range(i + 1, N) if adj[i] >> j & 1)


# ---------- 1. exhaustive triangle-count sets on N <= 8 vertices ----------
def classes(N):
    """Isomorphism classes of graphs on N vertices (as edge bitmasks), by vertex
    extension plus exact canonical form (minimum over all N! relabellings)."""
    if N == 1:
        return [0]
    prev = classes(N - 1)
    pairs = list(itertools.combinations(range(N), 2))
    idx = {p: i for i, p in enumerate(pairs)}
    ppairs = list(itertools.combinations(range(N - 1), 2))
    perms = np.array(list(itertools.permutations(range(N))), dtype=np.int64)
    emap = np.array([[idx[tuple(sorted((p[i], p[j])))] for (i, j) in pairs] for p in perms])
    weights = np.int64(1) << emap                        # perms x edges
    cands = set()
    for g in prev:
        base = sum(1 << idx[ppairs[e]] for e in range(len(ppairs)) if g >> e & 1)
        for S in range(1 << (N - 1)):
            m = base
            for v in range(N - 1):
                if S >> v & 1:
                    m |= 1 << idx[(v, N - 1)]
            cands.add(m)
    cands = np.array(sorted(cands), dtype=np.int64)
    bits = (cands[:, None] >> np.arange(len(pairs))) & 1  # cands x edges
    canon = set()
    for chunk in range(0, len(cands), 2000):
        b = bits[chunk:chunk + 2000]
        canon.update((b @ weights.T).min(axis=1).tolist())
    return sorted(canon)


def tri_set(N, cls):
    pairs = list(itertools.combinations(range(N), 2))
    out = set()
    for m in cls:
        out.add(triangles(N, [pairs[e] for e in range(len(pairs)) if m >> e & 1]))
    return out


def tri_set_extend(N, cls_prev):
    """Triangle counts on N vertices: t(H) + e(H[S]) over H on N-1 vertices, S subset."""
    pairs = list(itertools.combinations(range(N - 1), 2))
    out = set()
    for m in cls_prev:
        E = [pairs[e] for e in range(len(pairs)) if m >> e & 1]
        t = triangles(N - 1, E)
        for S in range(1 << (N - 1)):
            out.add(t + sum(1 for i, j in E if S >> i & 1 and S >> j & 1))
    return out


# ---------- 2. the K_a + two vertices family ----------
def family_cover(a):
    """r in [0, C(a,2)) reachable as C(b,2)+C(c,2)+t, max(0,b+c-a) <= t <= min(b,c)."""
    L = comb(a, 2)
    diff = np.zeros(L + 2, dtype=np.int64)
    for b in range(a + 1):
        for c in range(b + 1):
            base = comb(b, 2) + comb(c, 2)
            lo, hi = base + max(0, b + c - a), base + c
            if lo < L:
                diff[lo] += 1
                diff[min(hi, L - 1) + 1] -= 1
    cov = np.cumsum(diff)[:L] > 0
    return [int(r) for r in np.nonzero(~cov)[0]]


def family_graph(a, b, c, t):
    """K_a on 0..a-1, v=a adjacent to 0..b-1, w=a+1 adjacent to v and to a window of c
    vertices meeting 0..b-1 in exactly t vertices."""
    E = list(itertools.combinations(range(a), 2))
    E += [(x, a) for x in range(b)]
    S2 = list(range(b - t, b - t + c))
    assert len(S2) == c and max(S2, default=0) < a and len(set(S2) & set(range(b))) == t
    E += [(x, a + 1) for x in S2] + [(a, a + 1)]
    return E


def chain_cover(a):
    """The explicit construction of the proof (Steps A and B). Returns covered set."""
    L = comb(a, 2)
    got = set()
    h = a // 2
    for b in range(h + 1):                              # Step A
        for c in range(b + 1):
            got.update(range(comb(b, 2) + comb(c, 2), comb(b, 2) + comb(c + 1, 2) + 1))
    u = a
    while True:                                         # Step B
        top = (2 * a - u) // 3 + 2                      # W = largest w = u (mod 2), w <= (2a-u)/3 + 2
        W = top if (top - u) % 2 == 0 else top - 1
        for w in range(u % 2, W + 1, 2):
            b, c = (u + w) // 2, (u - w) // 2
            assert b <= a and c >= u - a
            P = comb(b, 2) + comb(c, 2)
            got.update(range(P + u - a, P + c + 1))
        if u * u >= 2 * a * a - 2 * a - 3:
            break
        u += 1
    return all(r in got for r in range(L))


EXCEPTIONS = {  # a: (r, missing edges of K_{a+2}) -- found by local search, verified below
    9: (32, [(0, 9), (0, 10), (1, 9), (4, 7), (6, 9), (8, 10)]),
    10: (44, [(0, 2), (0, 3), (0, 9), (3, 9), (4, 7), (10, 11)]),
    11: (52, [(0, 4), (0, 8), (1, 3), (4, 6), (5, 8), (7, 8), (8, 9)]),
    15: (103, [(1, 12), (2, 10), (2, 11), (3, 11), (5, 9), (6, 10), (6, 12), (10, 11), (11, 12)]),
    19: (161, [(1, 9), (2, 11), (2, 13), (2, 17), (3, 4), (3, 10), (4, 8), (7, 15), (9, 17), (10, 20), (12, 20)]),
    21: (203, [(1, 20), (2, 10), (5, 7), (6, 12), (7, 8), (7, 17), (7, 18), (7, 21), (9, 18), (9, 22), (12, 14), (14, 19)]),
}


def local_search(N, target, seed):
    rnd = random.Random(seed)
    adj = [[int(i != j and (max(i, j) < N - 2 or rnd.random() < 0.6)) for j in range(N)] for i in range(N)]
    for i in range(N):
        for j in range(i):
            adj[i][j] = adj[j][i]
    cur = triangles(N, [(i, j) for i in range(N) for j in range(i + 1, N) if adj[i][j]])
    for _ in range(100000):
        if cur == target:
            return [(i, j) for i in range(N) for j in range(i + 1, N) if adj[i][j]]
        i, j = rnd.sample(range(N), 2)
        common = sum(1 for k in range(N) if adj[i][k] and adj[j][k])
        nxt = cur - common if adj[i][j] else cur + common
        if abs(nxt - target) <= abs(cur - target) or rnd.random() < 0.05:
            adj[i][j] = adj[j][i] = 1 - adj[i][j]
            cur = nxt
    return None


def main():
    # 1. exhaustive sets
    known = {}
    cls = {}
    for N in range(1, 8):
        cls[N] = classes(N)
        known[N] = tri_set(N, cls[N])
    assert [len(cls[N]) for N in range(1, 8)] == [1, 2, 4, 11, 34, 156, 1044]
    known[8] = tri_set_extend(8, cls[7])
    for N in range(2, 9):
        assert known[N - 1] <= known[N]
    exact = {}
    for n in range(1, len(DATA) + 1):
        mn = next((N for N in range(3, 9) if n in known[N]), None)
        if mn is not None:
            assert DATA[n - 1] == mn, n
            exact[n] = mn
        else:
            assert DATA[n - 1] >= 9, n
    print(f"exhaustive: graph classes on 1..7 vertices = 1,2,4,11,34,156,1044; triangle counts on <= 8 vertices computed")
    print(f"data: a(n) confirmed exactly for {len(exact)} terms with a(n) <= 8; "
          f"the other {len(DATA) - len(exact)} terms are >= 9 as listed")
    # upper bounds for the rest by explicit graphs
    for n in range(1, len(DATA) + 1):
        if n not in exact:
            E = next(E for s in range(100) if (E := local_search(DATA[n - 1], n, s)))
            assert triangles(DATA[n - 1], E) == n
    print("data: for every n <= 92 with a(n) >= 9 an explicit graph on a(n) vertices with n triangles was found "
          "(so terms equal to 9 are exact; terms equal to 10 are exact only if no 9-vertex graph works, not checked)")
    ok = all(DATA[k - 1] <= DATA[n - 1] + 1 for n in range(1, len(DATA) + 1) for k in range(1, n))
    print(f"data: a(k) <= a(n)+1 for all k < n <= 92: {ok}")
    assert ok

    # 2. family coverage and exceptions
    A1 = 400
    exc = {}
    for a in range(3, A1 + 1):
        miss = family_cover(a)
        if miss:
            exc[a] = miss
    assert exc == {a: [r] for a, (r, _) in EXCEPTIONS.items()}, exc
    print(f"family K_a + 2 vertices covers [0, C(a,2)) for 3 <= a <= {A1} except {exc}")
    for a, (r, miss) in EXCEPTIONS.items():
        N = a + 2
        E = [p for p in itertools.combinations(range(N), 2) if p not in set(miss)]
        assert triangles(N, E) == comb(a, 3) + r
    print("exceptions: explicit graphs on a+2 vertices with C(a,3)+r triangles verified")
    # spot-check the family realisation itself
    for a in range(3, 25):
        for b in range(a + 1):
            for c in range(b + 1):
                for t in range(max(0, b + c - a), c + 1):
                    assert triangles(a + 2, family_graph(a, b, c, t)) == comb(a, 3) + comb(b, 2) + comb(c, 2) + t
    print("family: triangle count C(a,3)+C(b,2)+C(c,2)+t verified on explicit graphs for a <= 24")

    # 3. the explicit construction of the proof
    for a in range(60, 1201):
        assert chain_cover(a), a
    print("proof construction (Steps A, B) covers [0, C(a,2)) for 60 <= a <= 1200")
    # the inequality of Step B for all a >= 60 is proved in PROOF.md; check its exact form here too
    for a in range(60, 20001):
        u = a
        while u * u < 2 * a * a - 2 * a - 3:
            assert 2 * a - u >= 6
            Wlow = (2 * a - u) // 3                     # W >= floor((2a-u)/3) (see proof)
            assert 4 * (u - a) + 1 <= (Wlow - 1) ** 2, (a, u)
            u += 1
    print("Step B inequality 4(u-a)+1 <= (floor((2a-u)/3)-1)^2 holds for all u used, 60 <= a <= 20000")


if __name__ == "__main__":
    main()
