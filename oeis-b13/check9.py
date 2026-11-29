# Fav 5.2, 29.11.2026.  Ninth batch of OEIS-B5.  Independent check of the DEFINITIONS used in the
# Lean files A378575 (with A378576), A374570, A373312, A381737 (written from the OEIS entries and the
# Lean definitions, not from the helpers' scripts) against the data terms of the live OEIS entries
# (JSON files fetched from oeis.org; directory given as argument), and of the proved statements on
# small cases.  Exact integer arithmetic, standard library only.
import json, sys
S = sys.argv[1]
def entry(i):
    d = json.load(open(f"{S}/{i}.json")); r = d["results"][0] if isinstance(d, dict) else d[0]
    return [int(x) for x in r["data"].split(",")], int(str(r["offset"]).split(",")[0])
N = 34                                        # all series are truncated after x^N
def mul(p, q):
    r = [0] * (N + 1)
    for i, x in enumerate(p):
        if x:
            for j in range(N + 1 - i):
                if q[j]: r[i + j] += x * q[j]
    return r
def comp(f, g):                               # f(g(x)), g(0) = 0, by Horner
    r = [0] * (N + 1)
    for c in reversed(f):
        r = mul(r, g); r[0] += c
    return r
X = [0, 1] + [0] * (N - 1)
pow2 = lambda n: n > 0 and n & (n - 1) == 0

# ---- A378575 / A378576: A = x + x * A^(l-fold composition), l = 5, 6   (the iteration of the PARI program)
for name, l in (("A378575", 5), ("A378576", 6)):
    A = X[:]
    for _ in range(N):
        G = X[:]
        for _ in range(l): G = comp(A, G)
        A = [0, 1] + G[1:N]                   # x + x*G
    G = X[:]
    for _ in range(l): G = comp(A, G)
    assert A == [0, 1] + G[1:N]               # a fixed point up to x^N
    d, o = entry(name); assert o == 1 and A[1:len(d) + 1] == d
    assert all(A[n] % (l - 1) == 1 for n in range(1, N + 1))
    print("%s: functional equation = data (%d terms); a(n) = 1 (mod %d) for 1 <= n <= %d" % (name, len(d), l - 1, N))

# ---- A374570: A(x)^2 = A(A(x) C(x)), C = x + C^2 (Catalan), a(1) = 1
C = [0] * (N + 1); C[1] = 1
for n in range(2, N + 1): C[n] = sum(C[i] * C[n - i] for i in range(1, n))
def solve(defect):                            # coefficients one by one; the defect is affine in the new one
    A = [0, 1] + [0] * (N - 1)
    for n in range(2, N):
        A[n] = 0; d0 = defect(A)[n + 1]; A[n] = 1; d1 = defect(A)[n + 1]
        assert d1 - d0 in (1, -1)
        A[n] = -d0 * (d1 - d0)
        assert defect(A)[n + 1] == 0
    return A
A = solve(lambda A: [u - v for u, v in zip(comp(A, mul(A, C)), mul(A, A))])
d, o = entry("A374570"); assert o == 1 and A[1:len(d) + 1] == d
assert all((A[n] % 2 == 1) == pow2(n - 1) for n in range(2, N))
print("A374570: functional equation = data (%d terms); odd iff n = 2^k + 1 for 2 <= n < %d" % (len(d), N))

# ---- A373312: A(x)^2 = A(x A(x)/(1 - A(x))^2), a(1) = 1
def W(A):
    inv = [1] + [0] * N                       # 1/(1 - A) = 1 + A + A^2 + ...
    P = [1] + [0] * N
    for _ in range(N):
        P = mul(P, A); inv = [u + v for u, v in zip(inv, P)]
    return mul(mul(X, A), mul(inv, inv))
A = solve(lambda A: [u - v for u, v in zip(comp(A, W(A)), mul(A, A))])
d, o = entry("A373312"); assert o == 1 and A[1:len(d) + 1] == d
assert all((A[n] % 2 == 1) == pow2(n + 1) for n in range(1, N))
print("A373312: functional equation = data (%d terms); odd iff n = 2^k - 1 for 1 <= n < %d" % (len(d), N))

# ---- A381737: Hermite polynomials whose largest |coefficient| appears twice
K = 1450; h0, h1 = [1], [0, 2]; terms = []
for k in range(1, K):
    m = max(abs(c) for c in h1)
    if sum(1 for c in h1 if abs(c) == m) == 2: terms.append(k)
    nxt = [0] + [2 * c for c in h1]                                 # 2x H_k
    for i, c in enumerate(h0): nxt[i] -= 2 * k * c                  # - 2k H_(k-1)
    h0, h1 = h1, nxt
d, o = entry("A381737"); assert o == 1 and terms == [x for x in d if x < K]
assert terms == [2 * n * (n + 2) + (n + 1) * (-1) ** (n + 1) for n in range(1, len(terms) + 1)]
print("A381737: definition = data (%d terms, k < %d) = the conjectured formula" % (len(terms), K))
print("ALL OK")
