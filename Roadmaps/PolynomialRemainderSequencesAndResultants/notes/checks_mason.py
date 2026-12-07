"""Checks for Layer 5: Mason-Stothers (n0 form), Fermat for polynomials, Davenport."""
import sys, random, itertools
sys.path.insert(0, '.')
from common import *
random.seed(5)
def mk(e, p): return Poly(e, x, modulus=p) if p else Poly(e, x, domain='QQ')
def nd(a): return 0 if a.is_zero else a.degree()
def n0(f):
    """number of distinct roots in the algebraic closure = degree of the radical."""
    return sum(h.degree() for h, _ in f.factor_list()[1])
out = []
# Mason-Stothers on random coprime a, b with c = -(a+b), over Q and GF(p)
for p in [0, 5, 7]:
    bad = 0; cnt = 0
    for _ in range(80):
        a = mk(sum(random.randint(-3, 3) * x**k for k in range(random.randint(0, 6) + 1)), p)
        b = mk(sum(random.randint(-3, 3) * x**k for k in range(random.randint(0, 6) + 1)), p)
        if a.is_zero or b.is_zero or nd(a.gcd(b)) > 0: continue
        c = -(a + b)
        if c.is_zero: continue
        if a.diff(x).is_zero and b.diff(x).is_zero and c.diff(x).is_zero: continue
        cnt += 1
        if not max(nd(a), nd(b), nd(c)) + 1 <= n0(a * b * c): bad += 1
    out.append(f"Mason-Stothers over {'Q' if p == 0 else 'GF(' + str(p) + ')'}: {cnt} random coprime triples, violations {bad}")
# extremal and degenerate cases
a, b = mk(x**3, 0), mk(-(x + 1)**3, 0) + mk(3*x**2+3*x, 0)  # x^3 - (x+1)^3 + 3x^2+3x+1 = 0 -> c
a = mk(x**2, 0); b = mk(2*x + 1, 0); c = -(a + b)  # x^2 + 2x + 1 = (x+1)^2
out.append(f"equality case a = X^2, b = 2X + 1, c = -(X+1)^2: max deg + 1 = {max(nd(a),nd(b),nd(c))+1}, n0(abc) = {n0(a*b*c)}")
p = 5
a = mk(x**p, p); b = mk(1, p); c = -(a + b)   # c = -(x+1)^5 in char 5
out.append(f"negative control GF(5): a = X^5, b = 1, c = -(X^5 + 1) = -(X+1)^5: derivatives all 0: {a.diff(x).is_zero and c.diff(x).is_zero}; max deg + 1 = 6 > n0(abc) = {n0(a*b*c)}")
a = mk(1, 0); b = mk(1, 0); c = mk(-2, 0)
out.append(f"constants a = b = 1, c = -2: excluded by the derivative hypothesis (all derivatives 0); bound 1 <= n0 = {n0(a*b*c)} fails")
# Fermat: search coprime solutions u^n + v^n = w^n of small degree over GF(p)
def fermat_search(p, n, deg):
    polys = []
    for cs in itertools.product(range(p), repeat=deg + 1):
        e = sum(c * x**k for k, c in enumerate(cs))
        polys.append(mk(e, p))
    pw = {}
    for w in polys:
        if not w.is_zero: pw.setdefault(tuple((w**n).all_coeffs()), w)
    for u in polys:
        if u.is_zero: continue
        for v in polys:
            if v.is_zero or nd(u.gcd(v)) > 0: continue
            s = u**n + v**n
            if s.is_zero: continue
            if tuple(s.all_coeffs()) in pw and max(nd(u), nd(v)) > 0:
                return (u.as_expr(), v.as_expr(), pw[tuple(s.all_coeffs())].as_expr())
    return None
out.append(f"Fermat n = 3 over GF(5), deg <= 1, nonconstant coprime: solution {fermat_search(5, 3, 1)}")
out.append(f"Fermat n = 2 over Q: (X^2 - 1)^2 + (2X)^2 = (X^2 + 1)^2: {sp.expand((x**2-1)**2 + (2*x)**2 - (x**2+1)**2) == 0} (n = 2 allowed)")
out.append(f"negative control (n) = 0 in F: GF(3), n = 3: X^3 + 1 = (X + 1)^3: {mk(x**3 + 1, 3) == mk((x + 1)**3, 3)}, so n <= 2 fails without (n : F) != 0")
# Davenport
bad = 0; cnt = 0
for _ in range(300):
    f = mk(sum(random.randint(-3, 3) * x**k for k in range(random.randint(1, 4) + 1)), 0)
    g = mk(sum(random.randint(-3, 3) * x**k for k in range(random.randint(1, 6) + 1)), 0)
    if nd(f) < 1 or nd(g) < 1 or nd(f.gcd(g)) > 0: continue
    D = f**3 - g**2
    cnt += 1
    if D.is_zero or not nd(f) + 2 <= 2 * nd(D): bad += 1
out.append(f"Davenport over Q, {cnt} random coprime nonconstant pairs: violations {bad}")
f = mk(x**2 + 2, 0); g = mk(x**3 + 3*x, 0)
out.append(f"equality example: f^3 - g^2 = {(f**3 - g**2).as_expr()}, 2 * deg = {2 * nd(f**3 - g**2)} = deg f + 2 = {nd(f) + 2}")
f = mk(x**2 + 2, 3); g = mk(x**3 + 3*x, 3)
out.append(f"negative control 3 = 0 (GF(3)): f = X^2 + 2, g = X^3 + 3X = X^3: f^3 - g^2 = {(f**3 - g**2).as_expr()}; f, g coprime: {nd(f.gcd(g)) == 0}")
f = mk(x**2, 2); g = mk(x**3 + 1, 2)
out.append(f"negative control 2 = 0 (GF(2)): f = X^2, g = X^3 + 1: f^3 - g^2 = {(f**3 - g**2).as_expr()} (degree {nd(f**3-g**2)} < (deg f + 2)/2 = 2)")
print("\n".join(out))
