"""Layer 1 checks: S-polynomials (Mathlib convention), remainders, first and second criteria."""
import random
from itertools import product
from sympy import symbols, expand, Poly, groebner, reduced, LT, LM, LC, lcm, div, S
x, y, z = symbols('x y z')

def lt_parts(f, gens, order):
    P = Poly(f, *gens)
    e = P.monoms(order=order)[0]; c = P.coeff_monomial(e)
    return e, c

def mono(gens, e):
    r = S(1)
    for v, k in zip(gens, e):
        r *= v ** k
    return r

def spoly(f, g, gens, order):
    """Mathlib: monomial (deg g - deg f) (lc g) * f - monomial (deg f - deg g) (lc f) * g."""
    a, ca = lt_parts(f, gens, order); b, cb = lt_parts(g, gens, order)
    ba = tuple(max(0, bi - ai) for ai, bi in zip(a, b)); ab = tuple(max(0, ai - bi) for ai, bi in zip(a, b))
    return expand(cb * mono(gens, ba) * f - ca * mono(gens, ab) * g)

gens = (x, y, z)
print("CLO IVA §2.9, pp.106-107, grlex x>y>z: G = (yz+y, x^3+y, z^4)")
g1, g2, g3 = y*z + y, x**3 + y, z**4
s = spoly(g2, g3, gens, 'grlex')
print("  S(x^3+y, z^4) =", s)
q, r = reduced(s, [g1, g2, g3], *gens, order='grlex')
print("  division algorithm (order g1,g2,g3): quotients", q, "remainder", r)
print("  standard representation y*z^4 = y * g3, so 0 is also a remainder:", expand(y*g3 - s) == 0)
print("  first criterion: lm(g2)=x^3, lm(g3)=z^4 coprime ->", lt_parts(g2, gens, 'grlex')[0], lt_parts(g3, gens, 'grlex')[0])
print("  y is a remainder too: no leading monomial (yz, x^3, z^4) divides y -> remainders are not unique")

print("\nCLO p.107: y - x^2, z - x^3 in lex z>y>x is a Groebner basis by the first criterion")
gl = (z, y, x)
a, b = y - x**2, z - x**3
print("  leading monomials", lt_parts(a, gl, 'lex')[0], lt_parts(b, gl, 'lex')[0])
G = groebner([a, b], *gl, order='lex'); print("  reduced basis", G.exprs)

print("\nNegative control (non-disjoint leading monomials), lex x>y: G = {xy-1, y^2-1}")
s = spoly(x*y - 1, y**2 - 1, (x, y), 'lex'); print("  S =", s, "; reduced remainder", reduced(s, [x*y-1, y**2-1], x, y, order='lex')[1])

print("\nFirst criterion needs no zero divisors: search in (Z/4)[x,y], grlex, for g,h with coprime")
print("leading monomials such that S(g,h) has no standard representation by {g,h}.")
# Over Z/4: g = 2x + 1? lc must be nonzero. Take g = x + 2y? We brute force small polynomials.
mod = 4
mons = [(1,0),(0,1),(0,0)]  # x, y, 1  (grlex x > y > 1)
def polys(lead):
    # polynomials c*lead + lower terms with coefficients in Z/4
    lower = [m for m in [(2,0),(1,1),(0,2),(1,0),(0,1),(0,0)] if (sum(m), m) < (sum(lead), lead)]
    for c in range(1, mod):
        for cs in product(range(mod), repeat=len(lower)):
            yield {lead: c, **{m: v for m, v in zip(lower, cs) if v}}
def mul(p, q):
    r = {}
    for a, ca in p.items():
        for b, cb in q.items():
            e = (a[0]+b[0], a[1]+b[1]); r[e] = (r.get(e, 0) + ca*cb) % mod
    return {e: c for e, c in r.items() if c}
def sub(p, q):
    r = dict(p)
    for e, c in q.items(): r[e] = (r.get(e, 0) - c) % mod
    return {e: c for e, c in r.items() if c}
def key(e): return (sum(e), e)
def deg(p): return max(p, key=key) if p else None
def spol(g, h):
    a, b = deg(g), deg(h)
    ga = {(max(0,b[0]-a[0]), max(0,b[1]-a[1])): h[b]}; hb = {(max(0,a[0]-b[0]), max(0,a[1]-b[1])): g[a]}
    return sub(mul(ga, g), mul(hb, h))
def has_standard_rep(f, gens_, D):
    """Is f = q1 g + q2 h with deg(g)+deg(q1) <= deg f, deg(h)+deg(q2) <= deg f (grlex)? Solve mod 4 by brute force."""
    if not f: return True
    df = deg(f)
    def cand(g):
        dg = deg(g)
        ms = [(i, j) for i in range(4) for j in range(4) if key((i+dg[0], j+dg[1])) <= key(df)]
        return ms
    m1, m2 = cand(gens_[0]), cand(gens_[1])
    for c1 in product(range(mod), repeat=len(m1)):
        q1 = {m: c for m, c in zip(m1, c1) if c}
        rest = sub(f, mul(q1, gens_[0]))
        for c2 in product(range(mod), repeat=len(m2)):
            q2 = {m: c for m, c in zip(m2, c2) if c}
            if not sub(rest, mul(q2, gens_[1])):
                return True
    return False
found = None
for g in polys((1,0)):
    if found: break
    for h in polys((0,1)):
        s = spol(g, h)
        if s and not has_standard_rep(s, (g, h), 2):
            found = (g, h, s); break
print("  counterexample (dicts exponent->coefficient):", found)
