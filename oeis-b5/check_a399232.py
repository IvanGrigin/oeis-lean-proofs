# A399232: a(n) = sum_{k=1..4n+2} k^(4n+1) mod (2n+1). Checks the three comments for n < 3000.
from sympy import primefactors
from math import prod, isqrt
def a(n):
    m = 2*n+1
    return sum(pow(k, 4*n+1, m) for k in range(1, 4*n+3))
bad = 0
for n in range(3000):
    m = 2*n+1; r = prod(primefactors(m)) if m > 1 else 1; A = a(n)
    assert A == m*(m - m//r)                       # key identity (proved in Lean: a_eq)
    assert m*m - A > 0 and m*m // (m*m - A) == r   # comment 1 (proved: oeis_A399232_rad)
    assert (A == m*(m-1)) == (r == m)              # comment 2a (proved: oeis_A399232_sqf)
    x = (1 + isqrt(1 + 4*A))//2
    assert (x*(x-1) == A) == (r == m)              # comment 2b (NOT proved in Lean)
print("A399232: all checks pass for n < 3000")
