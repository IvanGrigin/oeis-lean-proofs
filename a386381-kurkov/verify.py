"""Exact counterexample search using the two defining integer triangles."""
from itertools import accumulate
from math import gcd
from platform import python_version


def triangle_diagonals(limit):
    zigzag, weighted = [1], [1]
    ent, kur = [1], [1]
    for n in range(1, limit + 1):
        ent = [0, *accumulate(reversed(ent))]
        increments = ((n - 2) * kur[n - j] for j in range(2, n + 1))
        kur = [0, *accumulate(increments, initial=kur[-1])]
        zigzag.append(ent[-1])
        weighted.append(kur[-1])
    return weighted, zigzag


def scan(values, divisor, step):
    residues = [v % divisor for v in values]
    tests = 0
    for k, r in enumerate(residues):
        if r == 0:
            for j in range(k + step, len(values), step):
                if residues[j]:
                    raise AssertionError((divisor, k, (j - k) // step, j, residues[j]))
                tests += 1
    return tests


def main():
    limit, max_d = 600, 250
    a, e = triangle_diagonals(limit)
    assert a[:7] == [1, 1, 1, 2, 8, 56, 640]
    assert e[:8] == [1, 1, 1, 2, 5, 16, 61, 272]
    print('Python', python_version(), '| standard library | deterministic exact arithmetic')
    print(f'All positive shifts with both indices in 0..{limit}, divisors up to {max_d}')
    counts = [0, 0]
    block_tests = 0
    for d in range(1, max_d + 1):
        counts[0] += scan(a, d, d)
        for k in range(1, limit - d + 1):
            assert (a[k + d] - a[d + 1] * a[k]) % d == 0
            block_tests += 1
        if d > 2:
            phi = sum(gcd(i, d) == 1 for i in range(1, d + 1))
            counts[1] += scan(e, d, phi)
    print('Conjectures 1 and 2, nonvacuous triples tested:', *counts)
    print('One-block multiplicative congruences tested:', block_tests)
    print('Excluded d=2: E(3) =', e[3], 'and E(4) =', e[4])
    print('PASS')


if __name__ == '__main__':
    main()
