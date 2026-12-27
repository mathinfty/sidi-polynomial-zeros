"""Reproduce certified root counts for the Sidi polynomial test set.

Run with Python 3.11 or later, without -O. All interval endpoints are
integers in units of 1/S. Transcendental functions are not required.
Newton sums are evaluated by recursion, followed by symmetric elimination
of the Hermite matrix with one- and two-dimensional pivots.
"""

from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import json

S = 1


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def neg(x):
    return -x[1], -x[0]


def sub(x, y):
    return add(x, neg(y))


def mul(x, y):
    a, b = x
    c, d = y
    products = (a*c, a*d, b*c, b*d)
    return min(products)//S, -((-max(products))//S)


def inv(x):
    a, b = x
    if a <= 0 <= b:
        raise ZeroDivisionError
    return S*S//b, -((-S*S)//a)


def div(x, y):
    return mul(x, inv(y))


def rat(q):
    q = Q(q)*S
    return q.numerator//q.denominator, -((-q.numerator)//q.denominator)


def sqrtq(q):
    q = Q(q)*S*S
    a = isqrt(q.numerator//q.denominator)
    return (a, a) if a*a*q.denominator == q.numerator else (a, a+1)


def root_interval(x):
    assert x[0] >= 0
    a = isqrt(S*x[0])
    b = isqrt(S*x[1])
    return a, b + (b*b < S*x[1])


def coefficients(n, b, t):
    # Rescale z by 2**k and divide the polynomial by b**t.
    # Bit lengths choose a scale. The scale itself is exact.
    a, d = t.numerator, t.denominator
    assert d & (d-1) == 0
    end = ((b+n)/b)**a
    k = round(Q(end.denominator.bit_length() - end.numerator.bit_length(), n*d))
    out = []
    for j in range(n, -1, -1):
        q = ((b+j)/b)**a * Q(2)**(k*j*d)
        w = rat(q) if d == 1 else sqrtq(q)
        for _ in range(d.bit_length()-2):
            w = root_interval(w)
        out.append(tuple(v*comb(n, j) for v in w))
    return out


def lower(x):
    return max(x[0], -x[1], 0)


def signature(a):
    """Certify full rank and evaluate the Hermite signature."""
    p = [div(x, a[0]) for x in a]
    n = len(p)-1
    z = [rat(n)]
    for k in range(1, 2*n-1):
        v = mul(rat(k), p[k]) if k <= n else rat(0)
        for j in range(1, min(n, k-1)+1):
            v = add(v, mul(p[j], z[k-j]))
        z.append(neg(v))
    h = [[z[i+j] for j in range(n)] for i in range(n)]
    ix = list(range(n))
    sig = 0
    while ix:
        diag, i = max((lower(h[i][i]), i) for i in ix)
        off, j, k = max(((lower(h[j][k]), j, k)
                         for j in ix for k in ix if k < j), default=(0, -1, -1))
        if diag == off == 0:
            raise ZeroDivisionError
        if diag*2 >= off:
            ix.remove(i)
            d = h[i][i]
            sig += 1 if d[0] > 0 else -1
            for u in ix:
                left = div(h[u][i], d)
                for v in ix:
                    if v >= u:
                        h[u][v] = h[v][u] = sub(h[u][v], mul(left, h[i][v]))
        else:
            ix.remove(j)
            ix.remove(k)
            d, e, f = h[j][j], h[j][k], h[k][k]
            det = sub(mul(d, f), mul(e, e))
            if det[1] >= 0:
                raise ZeroDivisionError
            # Negative determinant certifies one sign of each kind.
            for u in ix:
                left = div(sub(mul(h[u][j], f), mul(h[u][k], e)), det)
                right = div(sub(mul(h[u][k], d), mul(h[u][j], e)), det)
                for v in ix:
                    if v >= u:
                        c = add(mul(left, h[j][v]), mul(right, h[k][v]))
                        h[u][v] = h[v][u] = sub(h[u][v], c)
    return sig


def cases():
    for n in [4,5,6,8,10,13,17,20]:
        for b in [Q(1,10**8),Q(1,7),Q(1),Q(8),Q(10**5)]:
            for t in [Q(-301),Q(-131,2),Q(-32),Q(-109,8),Q(-10),Q(-8),Q(-4),
                      Q(-3),Q(-129,64),Q(-2),Q(-127,64),Q(-33,32),Q(-1),
                      Q(-31,32),Q(-1,256),Q(1,256),Q(3,4),Q(257,256),
                      Q(511,256),Q(n-4)-Q(1,64),Q(n-3)-Q(1,64)]:
                yield n,b,t
    for n in [24,32,40]:
        for b in [Q(1,10**4),Q(1),Q(10**4)]:
            for t in [Q(-201,2),Q(-25),Q(-9,4),Q(-17,16),Q(1,8),Q(n//2)+Q(1,8)]:
                yield n,b,t

    for n in [2, 3, 7, 9, 12, 16, 25, 33]:
        for b in [Q(1, 64), Q(2, 3), Q(71)]:
            for t in [Q(n-2) - Q(1, 64), Q(n-2) + Q(1, 64),
                      Q(n-1), Q(n), Q(n) + Q(1, 2), Q(2*n)]:
                yield n, b, t


def main():
    global S
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    rows = []
    for n, b, t in dict.fromkeys(cases()):
        assert b > 0 and (t.denominator > 1 or t < 0 or t >= n-1)
        m = max(0, min(n, -((-t.numerator)//t.denominator)))
        expected = m + ((n-m) % 2)
        for bits in [256, 512, 1024, 2048, 4096, 8192, 16384, 32768]:
            S = 1 << bits
            try:
                v = signature(coefficients(n, b, t))
            except ZeroDivisionError:
                continue
            assert v == expected, (n, b, t, v, expected)
            rows.append([n, str(b), str(t), v, bits])
            break
        else:
            raise ArithmeticError((n, b, t))
    obj = dict(columns=['n', 'b', 't', 'real_root_count', 'fraction_bits'], samples=rows)
    data = json.dumps(obj, separators=(',', ':')).replace('],[', '],\n[')
    Path('counts.json').write_bytes((data + '\n').encode('utf8'))
    print(len(rows), 'certified samples,', sum(Q(x[2]) < -2 for x in rows),
          'below -2, max bits', max(x[-1] for x in rows))


if __name__ == '__main__':
    main()
