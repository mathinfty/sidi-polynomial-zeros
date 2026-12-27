"""Exact finite tests of the Wronskian and discriminant formulas.

Python 3.11 standard library. Run with assertions enabled.
"""

from fractions import Fraction as Q
from math import comb, factorial, prod
from itertools import combinations


def series_product(a, b, m):
    out = [Q(0)]*(m+1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            if i+j <= m:
                out[i+j] += v*w
    return out


def prime(a):
    return [i*v for i, v in enumerate(a) if i]


def simplex(rates, q, terms):
    """Integrate linear-form powers via exact simplex monomial moments."""
    # [s^l u^q] of prod_x (1+s*x-u/x)^(-1)
    n = len(rates)-1
    a = [[Q(0) for j in range(q+1)] for i in range(terms)]
    a[0][0] = Q(1)
    for x in rates:
        for i in range(terms):
            for j in range(q+1):
                if i:
                    a[i][j] -= x*a[i-1][j]
                if j:
                    a[i][j] += a[i][j-1]/x
    scale = factorial(n)**2 * factorial(q) / prod(rates)
    return [scale*row[q]/factorial(n+i+q) for i, row in enumerate(a)]


def wronskian(rates, q):
    # r = -q, hence G is an ordinary polynomial.
    n = len(rates)-1
    c = [factorial(n)/prod(y-x for y in rates if y != x) for x in rates]
    m = n+q+5
    moments = [sum(v*factorial(l)/x**(l+1) for x, v in zip(rates, c))
               for l in range(q+1)]
    G = [(-1)**l * comb(q, l) * moments[q-l] for l in range(q+1)]
    H = [sum(v*x**(-q-1)*(-x)**l for x, v in zip(rates, c))/factorial(l)
         for l in range(m+2)]
    w1 = series_product(H, prime(G), m)
    w2 = series_product(prime(H), G, m)
    W = [x-y for x, y in zip(w1, w2)]
    # Independent expansion of the finite-interval expression (3).
    U = [Q(0)]*(m-q)
    for i, j in combinations(range(n+1), 2):
        x, y = rates[i], rates[j]
        weight = c[i]*c[j]*(y-x)*(x*y)**(-q-1)
        for l in range(len(U)):
            moment = sum(comb(l, h)*(-x-y)**(l-h) *
                         (y**(q+h+1)-x**(q+h+1))/(q+h+1)
                         for h in range(l+1))
            U[l] += weight * moment / factorial(l)
    assert not any(U[:n-1]) and U[n-1]
    assert W == [Q(0)]*(q+1) + [(-1)**(q+1)*a for a in U]
    assert simplex(rates, q, 6) == [(-1)**q*v for v in W[n+q:]]


def determinant(A):
    """Fraction-free elimination with a row pivot."""
    sign, prev = 1, 1
    for m in range(len(A)-1):
        if not A[m][m]:
            k = next((i for i in range(m+1, len(A)) if A[i][m]), None)
            if k is None:
                return 0
            A[m], A[k] = A[k], A[m]
            sign = -sign
        pivot = A[m][m]
        for i in range(m+1, len(A)):
            for j in range(m+1, len(A)):
                value = pivot*A[i][j] - A[i][m]*A[m][j]
                assert value % prev == 0
                A[i][j] = value//prev
        prev = pivot
    return sign*A[-1][-1]


def disc(a):
    """Discriminant of a polynomial in ascending degree, by the resultant."""
    n = len(a)-1
    assert a[n]
    rows = []
    for p, count in [(a, n-1), (prime(a), n)]:
        for j in range(count):
            rows.append([0]*j + p[::-1] + [0]*(count-1-j))
    res = determinant(rows)
    assert res % a[n] == 0
    return (-1)**comb(n, 2)*res//a[n]


def E(n, q):
    return disc([comb(n, k)*q**comb(k, 2) for k in range(n+1)])


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cases = 0
    for n in [2, 3, 4, 6, 9]:
        for b in [Q(1, 13), Q(1), Q(83, 3)]:
            for q in [0, 1, 2, 3, 5, 9]:
                wronskian([b+k for k in range(n+1)], q)
                wronskian([b+k*k+Q(k, 7) for k in range(n+1)], q)
                cases += 2
    print(cases, "Wronskian series and vanishing-order tests passed")
    for n in [2, 3, 4]:
        bound = (2*n-2)*comb(n, 2)
        # More distinct samples than the degree bound, thus exact identities.
        for q in range(1, bound+2):
            expected = {
                2: 4*(1-q),
                3: 27*q**2*(1-q)**3*(q+3),
                4: 256*q**8*(1-q)**6*(q+2)**2*(q*q+2*q+9)
            }[n]
            assert E(n, q) == expected
        print("degree", n, "discriminant polynomial identity passed")
    count = 0
    for n in range(2, 12):
        for t in range(-3, n+5):
            # n! L_n^(t-n)(-z)
            c, co = 1, [1]
            for j in range(1, n+1):
                c *= t+1-j
                co.append(comb(n, j)*c)
            target = 1
            for k in range(1, n+1):
                target *= k**k*(t-n+k)**(k-1)
            assert disc(co[::-1]) == target
            count += 1
    print(count, "Laguerre discriminant tests passed")


if __name__ == "__main__":
    main()
