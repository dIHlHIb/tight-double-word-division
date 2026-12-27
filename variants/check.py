"""Exact checks for the two short products. Python 3.12, standard library.
dIHlHIb. AI-assisted, no human review. MIT.
"""

from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O so the checks are active.")


def rn(p, z):
    """Round a rational, even at a midpoint. Exponents have no cutoffs."""
    a, b = abs(z.numerator), z.denominator
    k = a.bit_length() - b.bit_length()
    base = Q(2) ** k
    if abs(z) < base:
        base /= 2
    step = base / (1 << (p - 1))
    return round(z / step) * step


def run(p, fp, words):
    assert fp in (2, 3)
    x, a, y, b = words
    X, Y = x + a, y + b

    def R(z):
        return rn(p, z)

    def fast(s, f):
        h = R(s + f)
        l = R(f - R(h - s))
        assert abs(s) >= abs(f) and h + l == s + f
        return h, l

    assert all(R(v) == v for v in words) and (R(X), R(Y)) == (x, y)
    t = R(x / y)
    c = R(y * t)
    e = R(y * t - c)
    assert c + e == y * t
    r = R(e + (R(b * t) if fp == 2 else b * t))
    h, l = fast(c, r)
    pi, d = R(x - h), R(a - l)
    assert pi == x - h
    delta = R(pi + d)
    g = R(delta / y)
    z, w = fast(t, g)
    terms = (Y * t - h - l, d - a + l, delta - pi - d, y * g - delta, b * g)
    err = (z + w) * Y - X
    assert sum(terms) == err
    score = abs(err / X) * (1 << (2 * p))
    assert score < (10 if fp == 2 else 9)
    return score, (t, c, e, r, h, l, pi, d, delta, g), terms


def family(p, fp):
    n = 1 << p
    u = Q(1, n)
    U = u * u
    j = 2 * (isqrt(n) // 8 + 1)
    i = n // (4 * j) + 1
    q = 4 * i * j - n
    k = i + j + 1
    D = 8 * ((5 * (n + 2*j) - 6*j*j - 1) // (8*j))
    if fp == 2:
        first = n // (2*i) + 1
        L = first + (2*i - q - 4 - first) % 8
        C = 2*i - L - q - 4
        assert C % 8 == 0 and (L-8)*2*i <= n < L*2*i
    else:
        L = 2 + 2 * (i % 2)
        C = 2*i - L - q - 2
        assert C % 4 == 0
    m = D + C - 2
    assert 0 < q <= 4*j and 0 < C and 0 < L < n//2 and 0 < m < n//2
    # Compare to sqrt(n) without rounding a square root.
    assert (4*j-8)**2 <= n < (4*j)**2 and (100*j)**2 <= 26**2*n
    assert (i-1)**2 <= n < (i+8)**2 and k*k < 4*n
    assert (100*L)**2 <= 55**2*n and (45**2)*n < (100*(C+28))**2
    assert C*C < 9*n and 17**2*n < D*D < 20**2*n
    x, y = 1 + 2*k*u, 1 + 2*j*u
    words = (x, (n-m)*U, y, -(n-L)*U)
    score, trace, terms = run(p, fp, words)
    rho = 2*i*L*u
    V = Q(2*j*(D+6*j), n+2*j)
    H = 3*n - D - 6*j + 8
    assert (1 < rho <= 1+16*i*u < 2) if fp == 2 else (0 < rho <= 8*i*u < 1)
    assert 0 < 10-V <= Q(16*j, n+2*j) and 6 < V
    assert trace == (1+2*i*u, x, (q-n)*U, -(2*n+C)*U, x-2*u, -C*U,
                     2*u, (n-D+2)*U, (3*n-D)*U, H*U)
    assert tuple(s/U for s in terms) == (
        rho - (4 if fp == 2 else 2), 0, -2, y*(8-V), -(1-L*u)*H*u)
    return words, score


def margins():
    """Worst endpoints in the strict comparisons of the proof."""
    u = Q(1, 16)
    for s in (0, 1):
        K = 9+s
        assert 8+Q(s, 2) < K*(1-u/2)
        assert Q(17+s, 2) + 2*u < K*(1-u/2)
        assert 9+s+2*Q(3, 2) < K*(Q(3, 2)-u)
        assert 4*(K-3)-(K+8) == 3*K-20 > 0


def exhaustive(p, fp):
    """Integer interval cover. All pre-division words in units of 1/S.
    At the last division use 1/T to allow a nonzero dividend as small as 1/S.
    """
    n = 1 << p
    S = 16 * n**4
    T = 2 * n * S

    def R(a):
        k = abs(a).bit_length() - p
        if k <= 0:
            return a
        q, rem = divmod(a, 1 << k)
        half = 1 << (k-1)
        return (q + (rem > half or (rem == half and q % 2))) << k

    def quotient(a, b):
        # For a nonzero input, |a/b| >= n/2 in these units.
        if a == 0:
            return 0
        k = (abs(a) // b).bit_length() - p
        assert k >= 0
        step = b << k
        q, rem = divmod(a, step)
        return (q + (2*rem > step or (2*rem == step and q % 2))) << k

    W = n*n                         # S * u^2 / 16
    # p+4 binades from W up to (but excluding) S*u. Add S*u itself.
    lows = [j * (2*W << i) // n for i in range(p+4)
            for j in range(n//2, n)] + [S//n]
    signed = sorted({s*a for a in lows for s in (-1, 1)})
    highs = range(S, 2*S, 2*S//n)
    cells = {x: [(a, a) for a in signed if abs(a) > W and R(x+a) == x]
                + [(-W, W)] for x in highs}
    assert sum(map(len, cells.values())) == n//2 * ((p+4)*n - 1)
    best, denom = 0, 1
    for y in highs:
        gs = {}

        def corr(delta):
            if delta not in gs:
                gs[delta] = quotient(delta*T, y)
            return gs[delta]

        for x in highs:
            t = quotient(x*S, y)
            assert t % (S//n) == 0 and y*t % S == 0
            yt = y*t//S
            c = R(yt)
            e = yt-c
            assert R(e) == e

            def product(b):
                assert b*t % S == 0
                bt = b*t//S
                return R(e + (R(bt) if fp == 2 else bt))

            # Hulls of all b cells with identical endpoint values of r.
            groups = {}
            for bl, bh in cells[y]:
                key = product(bl), product(bh)
                l, h = groups.get(key, (bl, bh))
                groups[key] = min(bl, l), max(bh, h)
            for (rl, rh), (bl, bh) in groups.items():
                h = R(c+rl)
                assert h == R(c+rh) and c >= max(abs(rl), abs(rh))
                pi = x-h
                assert R(pi) == pi
                ll, lh = c+rl-h, c+rh-h
                assert R(ll) == ll and R(lh) == lh
                trial = t*(T//S)
                for al, ah in cells[x]:
                    lo = trial + corr(R(pi + R(al-lh)))
                    hi = lo if al == ah and rl == rh else trial + corr(R(pi + R(ah-ll)))
                    assert 0 < lo <= hi <= 2*trial
                    # Bound 1-ZY/X above, then ZY/X-1. Common factor n^2/T.
                    err = T*(x+ah) - lo*(y+bl)
                    if err * denom > best * (x+ah):
                        best, denom, arg = err, x+ah, (x, ah, y, bl)
                    err = hi*(y+bh) - T*(x+al)
                    if err * denom > best * (x+al):
                        best, denom, arg = err, x+al, (x, al, y, bh)
    upper = Q(best*n*n, denom*T)
    words = tuple(Q(v, S) for v in arg)
    assert run(p, fp, words)[0] == upper   # independent attainable lower bound
    print(f"p={p} FP{fp} maximum {upper} at", *words)


if __name__ == "__main__":
    margins()
    for fp in (2, 3):
        for p in range(16, 401):
            words, score = family(p, fp)
            if p == 53:
                print(f"p=53 FP{fp}", *(float(x).hex() for x in words))
                print(f"  {score} ≈ {score:.7f}")
                for order in (2, 3):
                    value = run(p, order, words)[0]
                    print(f"  with FP{order}: {value:.10f}")
        print(f"FP{fp} family passed for p=16 through 400")
        for p in (4, 5):
            exhaustive(p, fp)
