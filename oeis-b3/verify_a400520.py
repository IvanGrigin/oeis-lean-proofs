"""A400520: the witness of Theorem 2 for n <= 2000, and a direct search for small terms."""
from math import isqrt

def sq(x): return isqrt(x) ** 2 == x
def tri(x): return sq(8 * x + 1)

# terms a(0..51) shown in the OEIS entry
OEIS = [1,1,18,1,9,3,6,5,15,1,12,48,3,315,100980,1,33,72,2,945,6,195,24,26520,5,49,23460,12,50490,1435,
        4,4488,5017320,16,36,1,1,560019,49544003448,105,3,1015,33660,4972379765496,12,91,13260,17282830224,
        11,25,960498,24]

def good(n, k):
    return (sq(n * k) or sq(n * k + 1)) and (tri(n * k) or tri(n * k + 1))

for n in range(1, 2001):                       # witness from the proof
    s0, s1, j = 0, 1, 1
    while s1 % n:
        s0, s1, j = s1, 6 * s1 - s0, j + 1
    k = s1 * s1 // n
    assert k >= 1 and sq(n * k) and tri(n * k), n
print('n = 1..2000: n divides some s_j, and n*k = s_j^2 is a square triangular number')

LIMIT = 2 * 10**6
checked = 0
for n, a in enumerate(OEIS):
    assert good(n, a), n                       # every listed term is admissible
    if a <= LIMIT:                             # ... and minimal, when the search is short
        assert not any(good(n, k) for k in range(1, a)), n
        checked += 1
print(f'all {len(OEIS)} listed terms are admissible; minimality confirmed for the {checked} terms <= {LIMIT}')
