"""Integer polynomials as lists of ints (lowest degree first) for the checks."""
from fractions import Fraction

def trim(f):
    f = list(f)
    while f and f[-1] == 0: f.pop()
    return f
def deg(f): return len(trim(f)) - 1
def add(f, g):
    n = max(len(f), len(g)); return trim([(f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0) for i in range(n)])
def neg(f): return [-c for c in f]
def sub(f, g): return add(f, neg(g))
def mul(f, g):
    if not f or not g: return []
    r = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g): r[i + j] += a * b
    return trim(r)
def scal(c, f): return trim([c * x for x in f])
def mod(f, m): return trim([x % m for x in f]) if m else trim(f)
def divmod_monic(f, g):
    """f = q g + r with g monic, deg r < deg g (over Z)"""
    f = trim(f); g = trim(g); assert g[-1] == 1
    f = list(f); q = [0] * max(len(f) - len(g) + 1, 0)
    for k in range(len(f) - len(g), -1, -1):
        c = f[k + len(g) - 1]; q[k] = c
        for j, b in enumerate(g): f[k + j] -= c * b
    return trim(q), trim(f[:len(g) - 1])
def cdvd(m, f): return all(x % m == 0 for x in f) if m else not trim(f)
def dvd_mod(u, g, m):
    """u (monic) divides g modulo m: exists w with m | g - u w"""
    return cdvd(m, divmod_monic(g, u)[1])
def prod(fs):
    r = [1]
    for f in fs: r = mul(r, f)
    return r
def sqnorm(f): return sum(c * c for c in f)
def lc(f): f = trim(f); return f[-1] if f else 0
def content(f):
    from math import gcd
    g = 0
    for c in f: g = gcd(g, c)
    return g
def primpart(f):
    c = content(f); return [x // c for x in f] if c else []
def bmod(x, m):
    r = x % m
    return r - m if 2 * r >= m else r     # Int.bmod: in [-m/2, m/2)
def balanced(f, m): return trim([bmod(c, m) for c in f])
def to_sym(f, x):
    return sum(c * x ** i for i, c in enumerate(f))
def from_sym(e, x):
    import sympy
    P = sympy.Poly(e, x)
    cs = P.all_coeffs()[::-1]
    return trim([int(c) for c in cs])
