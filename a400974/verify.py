"""A400974 check: a(n) = A001511(n) * A384230(n).

Everything is exact integer arithmetic.  Usage:
    python verify.py [N] [b400974.txt]
N (default 100000) is the range for the internal identities; the optional
b-file is Paolo Xausa's table of A400974 for n = 1..10000.
"""
import sys
from bisect import bisect_right
from math import isqrt
from sympy import divisors


def r_of(n):                                   # A003056: max r with r(r+1)/2 <= n
    r = (isqrt(8 * n + 1) - 1) // 2
    assert r * (r + 1) // 2 <= n < (r + 1) * (r + 2) // 2
    return r


def sublists(n):                               # 2-dense sublists (Split[Divisors[n], #2 <= 2 #&])
    out = [[1]]
    for d in divisors(n)[1:]:
        if d <= 2 * out[-1][-1]:
            out[-1].append(d)
        else:
            out.append([d])
    return out


def a400974(n):                                # definition of A400974
    s = sublists(n)
    return len(s[len(s) // 2]) if len(s) % 2 else 0


def ruler(n):                                  # A001511
    return (n & -n).bit_length()


def t237048(n, k):
    return int(n % k == 0) if k % 2 else int((n - k // 2) % k == 0)


def widths(n):                                 # row n of A249223 (widths on legs 1..r)
    w, out = 0, []
    for k in range(1, r_of(n) + 1):
        w += (-1) ** (k + 1) * t237048(n, k)
        out.append(w)
    return out


def subparts_of(seq):
    """Hoft's algorithm (A279387 Mathematica): count subparts per layer
    in a list of positive widths with consecutive duplicates removed."""
    cnt, stack = {}, [seq]
    while stack:
        top = stack.pop()
        ft = top[0]
        cnt[ft] = cnt.get(ft, 0) + 1
        piece = []
        for v in top + [ft]:
            if v == ft:
                if piece:
                    stack.append(piece)
                piece = []
            else:
                piece.append(v)
    return cnt


def dedupe(xs):
    return [x for i, x in enumerate(xs) if i == 0 or x != xs[i - 1]]


def parts(n):
    """Parts of the symmetric representation of sigma(n) as maximal runs of
    positive entries of row n of A262045; returns (runs, index of central run or None)."""
    w = widths(n)
    full = w + w[::-1]
    runs, cur, start = [], [], None
    for i, x in enumerate(full + [0]):
        if x > 0:
            if not cur:
                start = i
            cur.append(x)
        elif cur:
            runs.append((start, cur))
            cur = []
    r = len(w)
    cen = None
    for j, (s, run) in enumerate(runs):
        if s <= r - 1 and s + len(run) - 1 >= r:  # contains 0-based positions r-1 and r
            cen = j
    return runs, cen


def a384230(n):                                # Hoft model, central part only
    runs, cen = parts(n)
    if cen is None:
        return 0
    seq = runs[cen][1]
    h = len(seq) // 2                          # central run is symmetric; drop doubled centre
    return sum(subparts_of(dedupe(seq[:h] + seq[h + 1:])).values())


def a384230_steps(n):                          # Lemma 4: ups + downs on [a, r]
    w = [0] + widths(n)
    r = len(w) - 1
    if w[r] == 0:
        return 0
    a = r
    while a > 1 and w[a - 1] > 0:
        a -= 1
    return sum(1 for k in range(a, r + 1) if w[k] != w[k - 1]), a


def odd_in_central(n):
    s = sublists(n)
    return sum(d % 2 for d in s[len(s) // 2]) if len(s) % 2 else 0


def s235791(m, k):                            # A235791 formula ceil((m+1)/k - (k+1)/2), exact
    return -((-(2 * (m + 1) - k * (k + 1))) // (2 * k))


def leg_offsets(n):
    """Coordinate of the k-th segment of Dyck path n (x for odd k, y for even k)
    minus that of path n-1, both computed from the segment lengths of A237591;
    Prop. G(i) says it equals w_k."""
    def coords(m, R):
        seg = [s235791(m, i) - (max(s235791(m, i + 1), 0) if i == r_of(m) else s235791(m, i + 1))
               for i in range(1, r_of(m) + 1)] if m else []
        seg += [0] * (R + 1)
        out, x, y = [], m, 0
        for k in range(1, R + 1):              # segment k: vertical if k odd, horizontal if even
            out.append(x if k % 2 else y)
            if k % 2:
                y += seg[k - 1]
            else:
                x -= seg[k - 1]
        return out
    R = r_of(n)
    return [p - q for p, q in zip(coords(n, R), coords(n - 1, R))]


def geometric_parts(n):
    """Cells between the Dyck paths of rows n-1 and n of A237593, split into
    edge-connected components; sizes ordered from the (n,0) end."""
    def heights(m):
        h = [0] * (n + 1)
        if m == 0:
            return h
        r = r_of(m)
        seg = []
        for k in range(1, r + 1):              # A237591 via A235791 = ceil((m+1)/k - (k+1)/2)
            c1 = -((-(2 * (m + 1) - k * (k + 1))) // (2 * k))
            c2 = -((-(2 * (m + 1) - (k + 1) * (k + 2))) // (2 * (k + 1)))
            seg.append(c1 - max(c2, 0) if k == r else c1 - c2)
        row = seg + seg[::-1]
        assert sum(row) == 2 * m
        x, y = m, 0
        for i, L in enumerate(row):
            if i % 2 == 0:
                y += L
            else:
                for c in range(x - L, x):
                    h[c] = y
                x -= L
        assert (x, y) == (0, m)
        return h
    lo, hi = heights(n - 1), heights(n)
    cells = {(x, y) for x in range(n) for y in range(lo[x], hi[x])}
    assert all(lo[x] <= hi[x] for x in range(n))
    comps, seen = [], set()
    for c in sorted(cells, key=lambda c: (-c[0], c[1])):
        if c in seen:
            continue
        stack, comp = [c], []
        seen.add(c)
        while stack:
            x, y = stack.pop()
            comp.append((x, y))
            for nb in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
                if nb in cells and nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        comps.append(comp)
    diag = [any(x == y for x, y in comp) for comp in comps]
    return [len(c) for c in comps], diag


DATA = {
    "A384230": "1,1,0,1,0,2,0,1,1,0,0,2,0,0,2,1,0,3,0,2,0,0,0,2,1,0,0,2,0,4,0,1,0,0,2,3,0,0,0,2,0,4,0,0,4,0,0,2,1,1,0,0,0,4,0,2,0,0,0,4,0,0,2,1,0,4,0,0,0,2,0,3,0,0,0,0,2,0,0,2,1,0,0,4,0,0,0",
    "A400974": "1,2,0,3,0,4,0,4,1,0,0,6,0,0,2,5,0,6,0,6,0,0,0,8,1,0,0,6,0,8,0,6,0,0,2,9,0,0,0,8,0,8,0,0,4,0,0,10,1,2,0,0,0,8,0,8,0,0,0,12,0,0,2,7,0,8,0,0,0,4,0,12,0,0,0,0,2,0,0,10,1,0,0,12",
    "A279387": "1,1,2,1,2,1,1,2,1,3,2,2,1,1,2,2,3,1,1,2,1,2,2,1,1,4,2,2,1,1,3,2,4,1,1,2,1,3,2,1,4,2,3,1,1,2,2,2,4,1,1,2,1,3,2,2,3,3,2,2,1,1,3,3,4,2,2,1,3,4,1,1,4,2,2,1,1,2,2,2,5,1,1,4,1,3,2,2,4,3,1,2,1,1,1,2,2",
    "A280940": "1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,3,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,4,1,1,1,1,1,1,1",
    "A067742": "1,1,0,1,0,2,0,1,1,0,0,2,0,0,2,1,0,1,0,2,0,0,0,2,1,0,0,2,0,2,0,1,0,0,2,1,0,0,0,2,0,2,0,0,2,0,0,2,1,1,0,0,0,2,0,2,0,0,0,2,0,0,2,1,0,2,0,0,0,2,0,3,0,0,0,0,2,0,0,2,1,0,0,2,0,0,0,2,0,2,2,0,0,0,0,2,0,1,2,1,0,0,0,2,0",
    "A237270": "1,3,2,2,7,3,3,12,4,4,15,5,3,5,9,9,6,6,28,7,7,12,12,8,8,8,31,9,9,39,10,10,42,11,5,5,11,18,18,12,12,60,13,5,13,21,21,14,6,6,14,56,15,15,72,16,16,63,17,7,7,17,27,27,18,12,18,91,19,19,30,30,20,8,8,20,90",
}


def flat(rows, length):
    out, n = [], 1
    while len(out) < length:
        out += rows(n)
        n += 1
    return out[:length]


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    bfile = sys.argv[2] if len(sys.argv) > 2 else None
    D = {k: [int(x) for x in v.split(",")] for k, v in DATA.items()}

    # 1. OEIS data
    assert [a384230(n) for n in range(1, len(D["A384230"]) + 1)] == D["A384230"]
    assert [a400974(n) for n in range(1, len(D["A400974"]) + 1)] == D["A400974"]
    assert [widths(n)[-1] for n in range(1, len(D["A067742"]) + 1)] == D["A067742"]

    def layer_row(n):                          # A279387 row n, all parts
        runs, cen = parts(n)
        cnt = {}
        for j, (_, run) in enumerate(runs):
            seq = run
            if j == cen:
                h = len(run) // 2
                seq = run[:h] + run[h + 1:]
            for lev, c in subparts_of(dedupe(seq)).items():
                cnt[lev] = cnt.get(lev, 0) + c
        # mirrored non-central runs are separate parts and are already in runs
        return [cnt[i] for i in range(1, max(cnt) + 1)]

    def part_row(n):                           # A280940 row n
        runs, cen = parts(n)
        out = []
        for j, (_, run) in enumerate(runs):
            seq = run
            if j == cen:
                h = len(run) // 2
                seq = run[:h] + run[h + 1:]
            out.append(sum(subparts_of(dedupe(seq)).values()))
        return out

    assert flat(layer_row, len(D["A279387"])) == D["A279387"]
    assert flat(part_row, len(D["A280940"])) == D["A280940"]
    print("OEIS data: A384230 (87), A400974 (84), A067742 (105), A279387 (97), A280940 (62) terms match")

    # 2. b-file of A400974
    if bfile:
        cnt = 0
        for line in open(bfile):
            if line.strip() and not line.startswith("#"):
                n, v = map(int, line.split())
                assert a400974(n) == v, n
                cnt += 1
        print(f"b-file: {cnt} terms of A400974 match the definition")

    # 3. geometric identification of parts (cells between Dyck paths)
    NG = min(N, 3000)
    for n in range(1, NG + 1):
        sizes, diag = geometric_parts(n)
        runs, cen = parts(n)
        assert len(sizes) == len(runs), n
        assert (cen is not None) == any(diag), n
        if cen is not None:
            assert diag.index(True) == cen and diag.count(True) == 1, n
    assert all(leg_offsets(n) == widths(n) for n in range(1, N + 1))
    print(f"geometry: Prop. G(i) segment offsets equal widths for n <= {N}")
    print(f"geometry: Prop. G(ii) for n <= {NG} the edge-connected components of the cells between "
          "Dyck paths n-1, n are as many as the runs, and the diagonal one is the central run")
    assert flat(lambda n: geometric_parts(n)[0], len(D["A237270"])) == D["A237270"]
    print("geometry: component sizes reproduce A237270 data (77 terms)")

    # 4. identities for n <= N
    bad = []
    for n in range(1, N + 1):
        lhs, rhs = a400974(n), ruler(n) * a384230(n)
        s = sublists(n)
        steps = a384230_steps(n)
        st = steps[0] if steps else 0
        w = widths(n)
        dv = divisors(n)
        assert all(w[k - 1] == bisect_right(dv, k) - bisect_right(dv, k // 2) for k in range(1, len(w) + 1)), n  # Lemma 2
        cen_ok = (len(s) % 2 == 1) == (w[-1] > 0)                  # Lemma 3
        if steps:
            a = steps[1]
            cen = s[len(s) // 2]
            assert cen[0] == a and cen[-1] * a == n, n           # Lemma 3: a = min C, max C = n/a
            assert odd_in_central(n) == sum(1 for d in divisors(n) if d % 2 and a <= d <= 2 * n // a), n
        assert cen_ok, n
        assert st == a384230(n) == odd_in_central(n), n           # Lemmas 4, 5 (Observation)
        assert all(len(t) == ruler(n) * sum(d % 2 for d in t) for t in s), n   # Lemma 1
        if lhs != rhs:
            bad.append(n)
    print(f"identities for n <= {N}: Lemmas 1-5, Observation, conjecture; failures: {bad}")
    assert not bad


if __name__ == "__main__":
    main()
