"""Reproduce the examples of the paper and test individual rounded operations."""
import csv
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys

# Inputs of the native grid, and its largest coefficient.
COUNTS = [(3, 10000), (4, 270400), (5, 6635776), (6, 151782400), (53, 1), (53, 1)]
PEAKS = {3: F(304, 73), 4: F(82, 17), 5: F(3664, 657), 6: F(15128, 2401)}


def rounder(p, away=False):
    """Rounding to nearest by integer division, ties to even or away from zero."""
    def rn(z):
        if not z:
            return F(0)
        z = F(z)
        n, d = abs(z.numerator), z.denominator
        k = n.bit_length() - d.bit_length()
        k -= (n << max(0, -k)) < (d << max(0, k))
        shift = k - p + 1
        g, h = 1 << max(shift, 0), 1 << max(-shift, 0)
        q, r = divmod(n * h, g * d)
        q += (2*r > g*d) or (2*r == g*d and (away or q & 1))
        return F(q*g if z > 0 else -q*g, h)
    return rn


def family(p):
    N = 2**p
    j = 2*(isqrt(N)//4 + 1)
    i = N//(4*j) + 1
    k = i+j+1
    L = 3*N//(4*i)+1
    L += (2*i-3-L) % 4
    d0 = 8*((10*(N+2*j)-12*j*j-1)//(16*j))
    m = d0-(4*i*j-N)-(L-2*i)-5
    u = F(1, N)
    return (1+2*k*u, u*(1-m*u), 1+2*j*u, -u*(1-L*u)), (i, j, L, d0, m)


def evaluate(p, values, construction=False, away=False, product=1, r=None):
    """Return the output pair and |ZY/X-1|/u^2.

    product=1 is the algorithm of the paper (DWTimesFP1). product=2 and 3 use
    DWTimesFP2 and DWTimesFP3 instead, for which the theorem is not claimed.
    """
    r = r or rounder(p, away)
    x, a, y, b = map(F, values)
    u = F(1, 1 << p)
    assert all(r(z) == z for z in values)
    assert r(x+a) == x and r(y+b) == y and x and y

    def fast(s, t):
        assert abs(s) >= abs(t)
        h = r(s+t)
        l = r(t-r(h-s))
        assert h+l == s+t and r(h+l) == h
        return h, l

    t = r(x/y)
    c = r(y*t)
    e = r(y*t-c)
    assert c+e == y*t
    v = r(b*t)
    if product == 1:
        s, f = fast(c, v)
        h, l = fast(s, r(e+f))
    else:
        h, l = fast(c, r(e + (v if product == 2 else b*t)))
    pi = r(x-h)
    assert pi == x-h
    d = r(a-l)
    delta = r(pi+d)
    g = r(delta/y)
    z, w = fast(t, g)
    # DWDivDW1 differs only in the correction: TwoSum(x,-h), then two subtractions.
    p1 = r(x-h)
    q1 = r(p1-x)
    p2 = r(r(x-r(p1-q1)) + r(-h-q1))
    assert p1+p2 == x-h
    d1 = r(p1+r(r(p2-l)+a))
    assert fast(t, r(d1/y)) == (z, w)
    pieces = (t*(y+b)-h-l, d-a+l, delta-pi-d, y*g-delta, b*g)
    assert sum(pieces) == (z+w)*(y+b)-(x+a)
    coeff = abs(sum(pieces)/(x+a))/u**2
    if away or product != 1:
        return (z, w), coeff
    assert coeff < F(17, 2)
    if 1 <= x < 2 and 1 <= y < 2:
        assert abs(pieces[0]) <= F(3, 2)*u**2
        if min(abs(a), abs(b*t)) > u/2:
            assert not pieces[1] or not pieces[2]
    if construction:
        _, (i, j, L, d0, m) = family(p)
        N = 2**p
        assert 2*i*L > 3*N//2 and (L-2*i+3) % 4 == 0
        assert 0 < 10*(N+2*j)-2*j*(d0+6*j) <= 16*j
        assert t == 1+2*i*u and -v/u == 1+(2*i-L-2)*u
        assert c == s == x and h == x-2*u
        assert pi+d == (3-(d0-2)*u)*u and delta == (3-d0*u)*u
        U = 3*N-d0-6*j+8
        V = F(2*j*(d0+6*j), N+2*j)
        assert [q/u**2 for q in pieces] == [
            F(2*i*L, N)-3, 0, -2, y*(8-V), -(1-L*u)*U*u]
    return (z, w), coeff


def fromhex(text):
    return F(float.fromhex(text))


def words(text):
    return tuple(map(fromhex, text.split()))


def boundaries():
    """Exact examples that break the bound under another tie rule, product or exponent range."""
    # Ties away from zero: the bound 17/2 fails.
    v = words("0x1.006d2p+0 -0x1.ffd99ep-25 0x1.000266p+0 0x1.ff6b4cp-25")
    _, even = evaluate(24, v)
    _, away = evaluate(24, v, away=True)
    assert away > F(17, 2) > even
    print(f"ties away, p=24: {away} = {float(away):.6f}; to even: {float(even):.6f}")
    # Other products in place of DWTimesFP1: the bound 17/2 fails.
    high = "0x1.000000712317dp+0 {} 0x1.00000016a09e8p+0 {}"
    for product, a, b in ((2, "0x1.fffff931d311ap-54", "-0x1.ffffffd2bec2cp-54"),
                          (3, "0x1.fffff90491d46p-54", "-0x1.ffffffffffffep-54")):
        v = words(high.format(a, b))
        _, own = evaluate(53, v)
        _, other = evaluate(53, v, product=product)
        assert other > F(17, 2) > own
        print(f"DWTimesFP{product}, p=53: {float(other):.10f}; DWTimesFP1: {float(own):.10f}")
    # Binary64 with its real exponent range: normal inputs, but g underflows.
    v = words("0x1p+0 0x1p-54 0x1.8p+1021 0x1p+967")
    _, ideal = evaluate(53, v)
    x, a, y, b = v
    r = lambda q: F(float(q))
    t = r(x/y)
    c = r(y*t)
    s = r(c+r(b*t))
    f = r(r(b*t)-r(s-c))
    k = r(f+r(y*t-c))
    h = r(s+k)
    delta = r(r(x-h)+r(a-r(k-r(h-s))))
    assert delta and t >= F(2)**-1022 and r(delta/y) == 0
    machine = abs(t*(y+b)/(x+a)-1)*4**53
    assert machine > 10**15 and ideal < 1
    print(f"underflow: {float(machine):.4e}; unbounded exponents: {float(ideal):.5f}")
    # Large values found by directed search, checked here one by one.
    for p, text, value in (
            (7, "0x1.04p+0 -0x1.f8p-8 0x1.2p+0 0x1.e8p-8", "7.404142"),
            (11, "0x1.0bcp+0 0x1.ff8p-12 0x1.054p+0 -0x1.f04p-12", "7.928622"),
            (24, "0x1.002004p+0 0x1.ffef74p-25 0x1.000ffcp+0 -0x1.ffd00ap-25", "8.492307"),
            (53, "0x1.0000005a83f84p+0 0x1.fffffff51282ep-54 "
                 "0x1.0000002cbe673p+0 -0x1.ffffff79c4ca7p-54", "8.499999744190")):
        _, c = evaluate(p, words(text))
        digits = len(value)-2
        assert f"{float(c):.{digits}f}" == value
        print(f"search value, p={p}: {value}")


def main():
    if not __debug__:
        raise SystemExit("Use ordinary Python with assertions enabled.")
    for p in range(4, 401):
        u = F(1, 2**p)
        r = rounder(p)
        assert r(1+u) == 1 and r(1+3*u) == 1+4*u and r(1-u/2) == 1
        if p < 7:
            continue
        data, _ = family(p)
        out, err = evaluate(p, data, True)
        if p in (7, 11, 16, 24, 53):
            print(f"family, p={p}: {float(err):.15f}")
        x, a, y, b = data
        if p >= 12:
            for dx, dy in ((1, -1), (-1, 1), (2, 0), (0, -2)):
                evaluate(p, (x, a+dx*u*u, y, b+dy*u*u))
        assert evaluate(p, (-2*x, -2*a, y/4, b/4))[0] == tuple(-8*t for t in out)
    print("family: all identities hold for every p from 7 to 400")
    boundaries()
    with Path(__file__).with_name("vectors.csv").open() as f:
        rows = list(csv.reader(f))
    assert len(rows) == 2
    old = (F(4503607118141812), F(4493737176494969, 2**53),
           F(4503600552333684), -F(562937972998161, 2**50))
    for row, inputs in zip(rows, (old, family(53)[0])):
        assert tuple(map(fromhex, row[:4])) == inputs
        (z, w), c = evaluate(53, inputs)
        print("binary64:", float(c), float(z).hex(), float(w).hex())
    if len(sys.argv) == 2:
        lines = Path(sys.argv[1]).read_text().splitlines()
        assert len(lines) == 6
        for line, (p, n) in zip(lines, COUNTS):
            fields = line.split()
            assert fields[:2] == [str(p), str(n)] and len(fields) == 8
            *v, z, w = map(fromhex, fields[2:])
            pair, err = evaluate(p, v)
            assert pair == (z, w)
            if p == 53:
                assert tuple(v) == (old if line == lines[4] else family(53)[0])
            else:
                assert err == PEAKS[p]
            print("native check", p, n, err)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
