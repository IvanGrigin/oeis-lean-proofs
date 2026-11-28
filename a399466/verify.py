"""A399466 check (Opus A). Exact integer arithmetic only.
Run from the lab root:  .venv/bin/python research/A399466/opus-a/verify.py
Checks, in the ranges printed in run.log:
 1. The rows of A399466 (b-file, split by the complexity p(n) = A005942(n),
    computed from the Brlek / de Luca-Varricchio recurrence) are the
    first-occurrence offsets in the Thue-Morse word, by brute force.
 2. The five explicit earlier occurrences of PROOF.md (blocks of length h=2^a)
    hold for a = 1..8, and L(e) = g(e) for e < 4096 (g as in PROOF.md).
 3. Counting identity sum_{v<n} mult(v) - (n-1) = p(n).
 4. Each row equals {e-n+1 : e >= n-1, g(e) < n}, and
    T(n,p(n)) + n - 1 = A004759(n-2) = n-2 + 6*2^floor(log2(n-2)) for n >= 3."""
import os, platform

HERE = os.path.dirname(os.path.abspath(__file__))
G_SMALL = [0, 0, 1, 1, 2, 2, 1, 2]           # L(e) for e < 8, checked below

def p(n, memo={0: 1, 1: 2, 2: 4, 3: 6, 4: 10}):
    if n not in memo:
        k = n // 2
        memo[n] = p(k) + p(k + 1) if n % 2 == 0 else 2 * p(k + 1)
    return memo[n]

def tm(N): return "".join(str(bin(i).count("1") & 1) for i in range(N))

def g(e):
    if e < 8: return G_SMALL[e]
    h = 1
    while 8 * h <= e: h *= 2
    if e < 5 * h: c = 3 * h
    elif e < 6 * h: c = 4 * h
    elif e < 6 * h + h // 2: c = 5 * h
    elif e < 7 * h: c = 5 * h + h // 2
    else: c = 6 * h
    return e - c + 1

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

def A004759(k): return k + (3 << k.bit_length())

def main():
    print("python", platform.python_version())
    vals = [int(l.split()[1]) for l in open(os.path.join(HERE, "b399466.txt")) if l.strip() and not l.startswith("#")]
    rows = []; i = 0; n = 0
    while i + p(n) <= len(vals):
        rows.append(vals[i:i + p(n)]); i += p(n); n += 1
    NR = len(rows) - 1
    assert all(r == sorted(set(r)) for r in rows)
    print(f"b-file split into rows n = 0..{NR} by p(n) (recurrence of A005942); {i} of {len(vals)} terms used")
    t = tm(6000)
    for n in range(NR + 1):
        assert first_occ(t, n, 6000) == rows[n], n
    print(f"rows n = 0..{NR} = first occurrences in Thue-Morse (brute force), so p(n) = row length there")
    for a in range(1, 9):
        h = 2 ** a
        for (lo, hi, c, cp) in [(4*h, 5*h, 3*h, 0), (5*h, 6*h, 4*h, 2*h), (6*h, 6*h + h//2, 5*h, 3*h//2),
                                (6*h + h//2, 7*h, 5*h + h//2, h), (7*h, 8*h, 6*h, 0)]:
            seg = t[c:hi]                     # longest suffix needed in this piece
            assert t[cp:cp + len(seg)] == seg and cp < c, (a, lo)
    print("explicit earlier occurrences (five pieces) verified for h = 2..256")
    Lv = lrs(t, 4096)
    assert all(Lv[e] == g(e) for e in range(4096))
    print("L(e) = g(e) for e < 4096")
    mult = {}
    for e in range(8 * 4096):
        mult[g(e)] = mult.get(g(e), 0) + 1
    for n in range(3, 4097):
        assert sum(mult.get(v, 0) for v in range(n)) - (n - 1) == p(n), n
        h = 1
        while 2 * h < n: h *= 2               # n in [h+1, 2h]
        assert p(n + 1) - p(n) == (4 if 2 * n <= 3 * h else 2), n
    print("counting identity sum_{v<n} mult(v) - (n-1) = p(n), and p(n+1)-p(n) in {4,2} pattern, for 3 <= n <= 4096")
    for n in range(3, NR + 1):
        assert [e - n + 1 for e in range(n - 1, 6000) if g(e) < n] == rows[n], n
        assert rows[n][-1] + n - 1 == A004759(n - 2), n
    for n in range(3, 4097):
        E = max(e for e in range(n - 1, 8 * 4096) if g(e) < n)
        assert E == A004759(n - 2), n
    seq = [m for m in range(1, 70000) if bin(m)[2:5] == "111"]
    assert seq[:4096] == [A004759(k) for k in range(1, 4097)]
    print("A004759(k) = k + 6*2^floor(log2 k) agrees with its definition (binary expansion starts 111) for k <= 4096")
    print(f"rows = {{e-n+1 : g(e) < n}} and T(n,p(n))+n-1 = A004759(n-2) for 3 <= n <= {NR} (b-file); "
          f"max formula from g for 3 <= n <= 4096")
    print("ALL CHECKS PASSED")

if __name__ == "__main__":
    main()
