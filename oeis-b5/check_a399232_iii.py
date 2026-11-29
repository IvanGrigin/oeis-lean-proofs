# Numerical checks of the lemmas behind A399232 (iii).
# r odd squarefree >= 3, t = 2r-1, D = r(r-1), U_0=0, U_1=1, U_{k+1} = 2t U_k - U_{k-1}.
from sympy import factorint, primefactors, isprime
from math import isqrt, gcd
def U(r, K):
    t = 2*r-1; u = [0, 1]
    for k in range(1, K): u.append(2*t*u[k] - u[k-1])
    return u
sqf_odd = [r for r in range(3, 400, 2) if all(e == 1 for e in factorint(r).values())]
for r in sqf_odd:
    u = U(r, 40); t = 2*r-1; D = r*(r-1); e = 2*r
    # Pell: (X_k, 2U_k) solve X^2 - D Y^2 = 1, X_k from same recurrence
    X = [1, t]
    for k in range(1, 39): X.append(2*t*X[k] - X[k-1])
    assert all(X[k]**2 - D*(2*u[k])**2 == 1 for k in range(39))
    # fundamental: no Y=1 solution
    assert isqrt(D+1)**2 != D+1
    for p in primefactors(r):
        assert all((u[k] - (-1)**(k-1)*k) % p == 0 for k in range(1, 40))          # lemma (a)
    assert all(u[k] % u[d] == 0 for d in range(1, 13) for k in range(d, 40, d))   # lemma (b)
    assert all((u[k] % 2 == 1) == (k % 2 == 1) for k in range(40))                # lemma (c)
    assert all((3*u[k] - (-1)**(k-1)*(3*k - e*(k**3-k))) % (e*e) == 0 for k in range(1, 40))  # lemma (e)
    for p in primefactors(r):
        if p >= 5 and p < 40: assert u[p] % (p*p) == p % (p*p) and u[p] > p          # U_p = p (mod p^2), U_p > p
    if r % 3 == 0: assert u[3] == (4*r-3)*(4*r-1) and (4*r-1) % 3 != 0
print("all lemma checks pass for", len(sqf_odd), "odd squarefree r < 400")
# direct statement: r(r-1)s^2 = x(x-1) has no solution with s>1, primes(s) subset primes(r)
cnt = 0
for r in sqf_odd[:60]:
    for s in range(3, 3000, 2):
        if set(primefactors(s)) <= set(primefactors(r)):
            A = r*(r-1)*s*s; x = (1 + isqrt(1+4*A))//2; cnt += 1
            assert x*(x-1) != A
print("direct check: no solutions,", cnt, "pairs (r,s)")
