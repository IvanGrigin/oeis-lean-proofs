"""A399022 check (Opus A). Exact integer arithmetic only.
Run from the lab root:  .venv/bin/python research/A399022/opus-a/verify.py
Checks, in the ranges printed in run.log:
 1. A341258 words by Kimberling's definition (exact floor(i*phi)) reproduce the
    A341258 data; positions of words ending in 1 reproduce the A344953 data.
 2. Lemma A: those positions are exactly the union of the blocks
    [F(k+3)-1, F(k+3)+F(k)-2], hence A344953(n) = n + F(j+1) - 1 for
    F(j) <= n < F(j+1); the four floor inequalities of the proof hold exactly.
 3. The rows of A399022 (b-file) are the first-occurrence offsets in the
    Fibonacci word A003849, computed by brute force.
 4. Lemma B: L(e) (longest suffix of f[0..e] occurring earlier) equals
    g(e) = e+1-F(m-1) on F(m)-2 <= e <= F(m+1)-3, and each row equals
    {e-n+1 : e >= n-1, g(e) < n}.
 5. Theorem: T(n,n) + n = A344953(n) for n >= 1 (b-file rows and closed form)."""
import os, platform
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
A341258_S = [0,1,0,0,0,1,1,0,0,0,0,1,1,0,0,1,0,1,0,1,0,0,0,0,0,0,0,1,1,1,0,1,0,0,
             0,1,1,1,0,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,0,0,1,1,1,0,0,1,1,0,1,0,1,1,
             0,0,1,0,0,0,0,1,0,1,1,0,1,0,1,0,0,0]
F = [0, 1]
while len(F) < 120: F.append(F[-1] + F[-2])

def low(i):   # floor(i*phi), exact
    return (i + isqrt(5 * i * i)) // 2

def words(N):
    """w(1..N) of A341258: w(1)=0, w(2)=1, w(s(i))=0w(i-1), w(t(i))=1w(i-1), n>=3."""
    w = {1: (0,), 2: (1,)}
    i = 1
    while True:
        s = low(i); t = s + i            # t(i) = floor(i*phi^2) = s(i) + i
        if s > N: break
        if s >= 3: w[s] = (0,) + w[i - 1]
        if 3 <= t <= N: w[t] = (1,) + w[i - 1]
        i += 1
    assert sorted(w) == list(range(1, N + 1))   # Beatty partition in this range
    return w

def in_blocks(x):
    k = 1
    while F[k + 3] - 1 <= x:
        if x <= F[k + 3] + F[k] - 2: return True
        k += 1
    return False

def fibword(N):
    w = [0]
    while len(w) < N:
        w = [c for x in w for c in ((0, 1) if x == 0 else (0,))]
    return w[:N]

def m_of(e):
    m = 3
    while not (F[m] - 2 <= e <= F[m + 1] - 3): m += 1
    return m

def g(e): return e + 1 - F[m_of(e) - 1]

def lrs(s, E):
    out = []; L = 0
    for e in range(E):
        l = L + 1
        while l > 0 and s[e - l + 1:e + 1] not in s[:e]: l -= 1
        out.append(l); L = l
    return out

def first_occ(s, n, limit):
    seen = {}
    for i in range(limit - n + 1):
        seen.setdefault(s[i:i + n], i)
    return sorted(seen.values())

def main():
    print("python", platform.python_version())
    # 1
    W = words(30000)
    cat = [c for n in range(1, 200) for c in W[n]]
    assert cat[:len(A341258_S)] == A341258_S
    print(f"A341258: concatenated words agree with the {len(A341258_S)} data terms")
    b344953 = [int(l.split()[1]) for l in open(os.path.join(HERE, "b344953.txt")) if l.strip() and not l.startswith("#")]
    E = [n for n in range(1, 30001) if W[n][-1] == 1]
    assert E[:len(b344953)] == b344953
    print(f"A344953 by definition agrees with its {len(b344953)} data terms")
    # 2
    assert all((n in set(E)) == in_blocks(n) for n in range(1, 30001))
    for idx, val in enumerate(E, 1):
        j = max(i for i in range(2, 60) if F[i] <= idx)
        assert val == idx + F[j + 1] - 1
    print(f"Lemma A: ending-in-1 positions = union of Fibonacci blocks, and A344953(n) = n+F(j+1)-1, for words up to 30000 ({len(E)} terms)")
    for k in range(0, 100):
        if k >= 1:
            assert low(F[k + 3]) >= F[k + 4] - 1
            assert low(F[k + 3] + F[k] - 1) <= F[k + 4] + F[k + 1] - 2
        assert low(F[k + 3] + F[k]) >= F[k + 4] + F[k + 1] - 1
        assert low(F[k + 4] - 1) <= F[k + 5] - 2
    print("floor inequalities (i)-(iv) of Lemma A hold exactly for k < 100 (proved for all k in PROOF.md)")
    # 3, 4, 5
    vals = [int(l.split()[1]) for l in open(os.path.join(HERE, "b399022.txt")) if l.strip() and not l.startswith("#")]
    rows = []; i = 0; n = 0
    while i + n + 1 <= len(vals):
        rows.append(vals[i:i + n + 1]); i += n + 1; n += 1
    NR = len(rows) - 1
    f = fibword(4000); s = "".join(map(str, f))
    for n in range(NR + 1):
        assert first_occ(s, n, 4000) == rows[n], n
    print(f"b-file rows n = 0..{NR} = first occurrences in the Fibonacci word (brute force); each row has n+1 entries")
    Lv = lrs(s, 3000)
    assert all(Lv[e] == g(e) for e in range(3000))
    print("Lemma B: L(e) = g(e) for e < 3000")
    for n in range(1, NR + 1):
        assert [e - n + 1 for e in range(n - 1, 4000) if g(e) < n] == rows[n], n
        j = max(i for i in range(2, 60) if F[i] <= n)
        assert rows[n][-1] == F[j + 1] - 1 and rows[n][-1] + n == n + F[j + 1] - 1
        assert rows[n][-1] + n == E[n - 1]
    print(f"rows = {{e-n+1 : e >= n-1, g(e) < n}} and T(n,n)+n = A344953(n) = n+F(j+1)-1 for 1 <= n <= {NR}")
    print("ALL CHECKS PASSED")

if __name__ == "__main__":
    main()
