"""Exact checks for the A402435 proof. Run from the laboratory root."""
from fractions import Fraction
from math import comb, factorial, prod
from pathlib import Path
import platform
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BFILE = ROOT / "research/OEIS-B3/fav-5.2/b386381.txt"
PERIOD = (1, 2, 8, 7, 9, 10, 12, 7, 9, 2, 8, 7, 9, 10, 12, 15)


def residue(value, modulus):
    return value.numerator * pow(value.denominator, -1, modulus) % modulus


def tangent_coefficients(count):
    coeffs = [Fraction(1)]
    for r in range(1, count):
        square = sum(coeffs[i] * coeffs[r - 1 - i] for i in range(r))
        coeffs.append(square / (2 * r + 1))
    return coeffs


def coefficient(h, r, tangent):
    m = 2 * h + 1
    if r == 0:
        return (h + 1) * (m * m + 1)
    d = m - 2 * r
    product = prod((h - j) * (2 * (h - j) + 1) for j in range(r))
    bracket = (2 * d + 1) * d * d * tangent[r] - tangent[r - 1]
    return product**2 * bracket / 4


def verify_certificate():
    tangent = tangent_coefficients(4)
    printed_rows = []
    for line in (HERE / "PROOF.md").read_text().splitlines():
        if line.startswith("|") and line[1:2].isdigit():
            printed_rows.append(tuple(map(int, line.strip("|").split("|"))))
    assert len(printed_rows) == 16
    for h in range(16):
        coeffs = [residue(coefficient(h, r, tangent), 16) for r in range(4)]
        dot = sum(c * PERIOD[(h - r) % 16] for r, c in enumerate(coeffs)) % 16
        assert dot == PERIOD[(h + 1) % 16]
        assert printed_rows[h] == (h, PERIOD[h], *coeffs, dot)
    print("Certificate: all 16 printed rows, coefficients and cyclic transitions verified.")


def diagonal(limit):
    """Original triangle A386363, over the integers."""
    row = [1]
    values = [1]
    for n in range(1, limit + 1):
        new = [0, row[-1]]
        for k in range(2, n + 1):
            new.append(new[-1] + (n - 2) * row[n - k])
        row = new
        values.append(row[-1])
    return values


def convolution(limit):
    """Given convolution; generate the zigzag numbers from their Entringer rows."""
    row = [1]
    zigzag = [1]
    for _ in range(limit):
        new = [0]
        for value in reversed(row):
            new.append(new[-1] + value)
        row = new
        zigzag.append(row[-1])
    weighted = [factorial(k) * value for k, value in enumerate(zigzag)]
    b = [1]
    for m in range(limit - 1):
        b.append(sum(comb(m, k)**2 * weighted[k] * b[m - k] for k in range(m + 1)))
    return [1] + b


def a402435(n):
    if n == 0:
        return 1
    if n % 2:
        return 1 + n.bit_count()
    return (3, 3, 2, 0, 3, 3, 2, 1)[n % 16 // 2]


def v2(positive):
    assert positive > 0
    return (positive & -positive).bit_length() - 1


def main():
    if not __debug__:
        raise RuntimeError("Checks require Python without -O")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    print(f"Python {platform.python_version()}; git HEAD {head}; standard library only.")
    verify_certificate()

    values = diagonal(1024)
    reference = dict(tuple(map(int, line.split())) for line in BFILE.read_text().splitlines()
                     if line.strip() and not line.startswith("#"))
    assert list(reference) == list(range(265))
    assert convolution(264) == list(reference.values()) == values[:265]
    print("Exact convolution = A386363 diagonal = local OEIS b-file for n=0..264.")

    # Check (2) over Q directly against the original integers.
    tangent = tangent_coefficients(65)
    w = [Fraction(values[2*h + 2], 1 << (2*h)) for h in range(66)]
    for h in range(65):
        assert w[h+1] == sum(coefficient(h, r, tangent) * w[h-r] for r in range(h+1))
    print("Untruncated rational recurrence (2): all 65 transitions h=0..64 verified.")

    for n, value in enumerate(values):
        assert v2(value) == n + 1 - a402435(n)
        assert v2(2 * value) >= n - n.bit_count()
        if n > 0 and n % 2 == 0:
            h = n // 2 - 1
            assert residue(Fraction(value, 1 << (2*h)), 16) == PERIOD[h % 16]
        if n % 2:
            m = n - 1
            sign = (-1)**((m // 8).bit_count())
            assert residue(Fraction(value, factorial(m)), 4) == sign % 4
    print("Exact A386363 diagonal: valuation and weaker bound for n=0..1024;")
    print("all W residues for h=0..511 and the mod-4 sign for even m=0..1022.")


if __name__ == "__main__":
    main()
