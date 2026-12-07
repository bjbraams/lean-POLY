# Minimal exact univariate polynomial arithmetic for the checks of this roadmap.
# A polynomial is a list of coefficients, lowest degree first, over Q (Fraction) or Z/p (int mod p),
# or over GF(2^k) (elements as ints, multiplication modulo an irreducible polynomial).
from fractions import Fraction
from itertools import product


class Ring:
    def __init__(self, p=None):
        self.p = p

    def norm(self, a):
        return a % self.p if self.p else a

    def inv(self, a):
        return pow(a, -1, self.p) if self.p else Fraction(1) / a

    def elems(self):
        return range(self.p)


class GF2k:
    """GF(2^k) with modulus polynomial mod (an int bit mask including the top bit)."""

    def __init__(self, k, mod):
        self.k, self.mod, self.p = k, mod, 2

    def mul(self, a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a >> self.k:
                a ^= self.mod
        return r

    def elems(self):
        return range(2 ** self.k)


def trim(f, R):
    f = [R.norm(c) for c in f]
    while f and f[-1] == 0:
        f.pop()
    return f


def add(f, g, R):
    n = max(len(f), len(g))
    return trim([(f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0) for i in range(n)], R)


def neg(f, R):
    return trim([-c for c in f], R)


def sub(f, g, R):
    return add(f, neg(g, R), R)


def mul(f, g, R):
    if not f or not g:
        return []
    r = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            r[i + j] += a * b
    return trim(r, R)


def scal(c, f, R):
    return trim([c * a for a in f], R)


def pw(f, n, R):
    r = [1]
    for _ in range(n):
        r = mul(r, f, R)
    return trim(r, R)


def comp(f, g, R):
    r = []
    for c in reversed(f):
        r = add(mul(r, g, R), [c], R)
    return r


def deg(f):
    return len(f) - 1  # -1 for zero polynomial


def natdeg(f):
    return max(len(f) - 1, 0)


def deriv(f, R):
    return trim([i * f[i] for i in range(1, len(f))], R)


def divmod_monic(f, h, R):
    """f = q h + r with h monic."""
    f = trim(list(f), R)
    q = [0] * max(len(f) - len(h) + 1, 1)
    while len(f) >= len(h) and f:
        c, d = f[-1], len(f) - len(h)
        q[d] = c
        f = sub(f, [0] * d + scal(c, h, R), R)
    return trim(q, R), f


def X(n=1):
    return [0] * n + [1]


def evalp(f, x, R):
    r = 0
    for c in reversed(f):
        r = R.norm(r * x + c)
    return r


def dickson(n, a, R):
    """Mathlib's dickson 1 a n: D0 = 2, D1 = X, D_{n+2} = X D_{n+1} - a D_n."""
    d0, d1 = trim([2], R), [0, 1]
    if n == 0:
        return d0
    for _ in range(n - 1):
        d0, d1 = d1, sub(mul([0, 1], d1, R), scal(a, d0, R), R)
    return d1


def cheb(n, R):
    t0, t1 = [1], [0, 1]
    if n == 0:
        return t0
    for _ in range(n - 1):
        t0, t1 = t1, sub(scal(2, mul([0, 1], t1, R), R), t0, R)
    return t1


def all_polys(R, d, monic=False, zero_const=False):
    """All polynomials of exact degree d over a finite ring."""
    for cs in product(R.elems(), repeat=d):
        if zero_const and d > 0 and cs[0] != 0:
            continue
        tops = [1] if monic else [c for c in R.elems() if c != 0]
        for t in tops:
            yield trim(list(cs) + [t], R)
