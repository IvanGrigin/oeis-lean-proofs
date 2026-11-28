"""Check the word and count distinct eigenvalues using exact integer matrices."""
from platform import python_version
import flint
from flint import fmpz_mat, fmpz_poly


def fibonacci(k):
    a, b = 0, 1
    for _ in range(k):
        a, b = b, a + b
    return a


def prefix(n):
    word = 'A'
    while len(word) < n:
        word = ''.join('AB' if c == 'A' else 'A' for c in word)
    return word[:n]


def quarter_trace(word):
    """Trace of the product of w*M(w), in Z[lambda]."""
    lam = fmpz_poly([0, 1])
    a, b, c, d = 1, 0, 0, 1
    for letter in word:
        w = 1 if letter == 'A' else 2
        a, b, c, d = (a*(w-lam) + b, w*(b-a*lam),
                      c*(w-lam) + d, w*(d-c*lam))
    return a + d


def multiplicities(word):
    n = len(word)
    laplacian = fmpz_mat(n, n)
    for i, letter in enumerate(word):
        j = (i + 1) % n
        w = 1 if letter == 'A' else 2
        laplacian[i, i] += w
        laplacian[j, j] += w
        laplacian[i, j] -= w
        laplacian[j, i] -= w
    poly = laplacian.charpoly()
    repeats = poly.gcd(poly.derivative())
    assert repeats.gcd(repeats.derivative()).degree() == 0
    trace = quarter_trace(word[:n//4])
    assert trace == (-1)**(n//4) * repeats
    return n - repeats.degree(), repeats.degree()


def main():
    print('Python', python_version(), '| python-flint', flint.__version__)
    print('k, F(k), cycle length, distinct eigenvalues, double eigenvalues')
    for k in range(4, 21):
        q = fibonacci(k)
        word = prefix(4 * q)
        u, v = word[:q], word[2*q:3*q]
        r = fibonacci(k - 2)
        assert word == u * 2 + v * 2 and v == u[r:] + u[:r]
        if k <= 11:
            distinct, doubles = multiplicities(word)
            assert (distinct, doubles) == (3*q, q)
            print(k, q, 4*q, distinct, doubles, flush=True)
    print('Four-block identity and rotation verified for 4 <= k <= 20.')
    print('Repeated factor equals the signed, scaled quarter trace for 4 <= k <= 11.')
    print('PASS')


if __name__ == '__main__':
    main()
