# Fav 5.2, 29.11.2026.  Third batch of OEIS-B5.  Independent check of the DEFINITIONS used in the
# Lean files A401248, A386969, A386705, A386642 (written from the OEIS entries and the Lean
# definitions, not from the helpers' scripts) against the data terms of the live OEIS entries
# (JSON files fetched from oeis.org; directory given as argument), and of the proved statements on
# small cases.  Exact integer arithmetic, standard library only.
import json, sys
from itertools import product
from math import comb
S = sys.argv[1]
def entry(i):
    d = json.load(open(f"{S}/{i}.json")); r = d["results"][0] if isinstance(d, dict) else d[0]
    return [int(x) for x in r["data"].split(",")], int(str(r["offset"]).split(",")[0])

# ---- A401248 / A401249 / A384222 / A384225: 2-dense sublists straight from the entries' wording
def sublists(n):
    D = [d for d in range(1, n + 1) if n % d == 0]; out = [[D[0]]]
    for x in D[1:]:
        if x <= 2 * out[-1][-1]: out[-1].append(x)
        else: out.append([x])
    return out
def cut_blocks(n):                       # the Lean description: Cut, below, blk
    D = [d for d in range(1, n + 1) if n % d == 0]
    cuts = [(e, f) for e in D for f in D if e < f and not any(e < g < f for g in D) and 2 * e < f]
    below = lambda d: len([c for c in cuts if c[1] <= d])
    return [[x for x in D if below(x) == below(d)] for d in D]
odd = lambda b: len([x for x in b if x % 2])
d248, o1 = entry("A401248"); d249, o2 = entry("A401249"); assert o1 == 1 and o2 == 1
t222, _ = entry("A384222"); t225, _ = entry("A384225")
flat = [len(b) for n in range(1, 60) for b in sublists(n)]
flato = [odd(b) for n in range(1, 60) for b in sublists(n)]
assert flat[:len(t222)] == t222 and flato[:len(t225)] == t225
assert [min(len(b) for b in sublists(n)) for n in range(1, len(d248) + 1)] == d248
assert [min(odd(b) for b in sublists(n)) for n in range(1, len(d249) + 1)] == d249
for n in range(1, 400):                  # the cut description gives the same sublists
    assert sorted(set(map(tuple, cut_blocks(n)))) == sorted(map(tuple, sublists(n)))
for n in range(1, 4000):
    sl = sublists(n); D = sl[0]; L = D[-1]
    assert len(D) == min(len(b) for b in sl) and odd(D) == min(odd(b) for b in sl)
    assert D == [d for d in range(1, L + 1) if L % d == 0]          # D = divisors of L
print("A401248/A401249: definitions = data (%d, %d terms; triangles A384222, A384225: %d, %d terms); "
      "first sublist is a shortest one for n < 4000" % (len(d248), len(d249), len(t222), len(t225)))

# ---- A386969: a(0) = 0; a(n) = a(n-1) - n if nonnegative and new, else a(n-1) + n + 3
a = [0]; seen = {0}
for n in range(1, 3000):
    y = a[-1] - n
    if y < 0 or y in seen: y = a[-1] + n + 3
    a.append(y); seen.add(y)
d, o = entry("A386969"); assert o == 0 and a[:len(d)] == d
for n in range(3, 3000):
    assert a[n] == (n + 5 if n % 2 else 2 * n + 7)
    assert 2 * a[n] == (3 + (-1) ** n) * n + 12 + 2 * (-1) ** n
num = [0, 4, 2, 0, 11, -2, -9]           # x(4+2x+11x^3-2x^4-9x^5); (1-x^2)^2 = 1 - 2x^2 + x^4
for n in range(2990):
    lhs = a[n] - 2 * (a[n - 2] if n >= 2 else 0) + (a[n - 4] if n >= 4 else 0)
    assert lhs == (num[n] if n < 7 else 0)
print("A386969: definition = data (%d terms); the three formulas and the g.f. for n < 3000" % len(d))

# ---- A386705: even v of bit length 2n, each run of 0's as long as the run of 1's before it
def ok(v):
    w = bin(v)[2:]; runs = []
    for ch in w:
        if runs and runs[-1][0] == ch: runs[-1][1] += 1
        else: runs.append([ch, 1])
    if v % 2: return False
    return all(runs[i][0] == '1' and runs[i + 1][0] == '0' and runs[i][1] == runs[i + 1][1]
               for i in range(0, len(runs), 2)) and len(runs) % 2 == 0
d, o = entry("A386705"); assert o == 1
for n in range(1, 11):
    T = [v for v in range(2 ** (2 * n - 1), 4 ** n) if ok(v)]
    assert len(T) == 2 ** (n - 1) and sum(T) == d[n - 1]
A = lambda n: (7 * 8 ** n - (3 * n + 7) * 2 ** n) // 18
assert [A(n) for n in range(1, len(d) + 1)] == d
assert all(18 * d[n - 1] + (3 * n + 7) * 2 ** n == 7 * 8 ** n for n in range(1, len(d) + 1))
assert all(d[n] == 12 * d[n - 1] - 36 * d[n - 2] + 32 * d[n - 3] for n in range(3, len(d)))
print("A386705: definition = data for n <= 10 (brute force); closed form and recurrence on all %d terms" % len(d))

# ---- A386642: n dice with n sides, sorted; m = maximum; the m-th die from the right shows 1
def a642(n):
    c = 0
    for r in product(range(1, n + 1), repeat=n):
        s = sorted(r); c += s[n - max(r)] == 1
    return c
def conj(n):
    return sum((n - k + 1) ** n - sum(comb(n, j) * (n - k) ** (n - j) for j in range(k)) - (n - k) ** n
               + sum(comb(n, j) * (n - k - 1) ** (n - j) for j in range(k)) for k in range(1, n + 1)) + 1
d, o = entry("A386642"); assert o == 1
assert [a642(n) for n in range(1, 8)] == d[:7]
assert [conj(n) for n in range(1, len(d) + 1)] == d
print("A386642: definition = data for n <= 7 (brute force); the conjectured formula on all %d terms" % len(d))
print("ALL OK")
