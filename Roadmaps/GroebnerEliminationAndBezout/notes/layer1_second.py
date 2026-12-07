"""Layer 1: the identity behind Buchberger's second criterion (BW Prop. 5.70, p. 224),
b S(g1,g2) = c s1 S(g1,p) + a s2 S(p,g2), with Mathlib's S-polynomial, on random examples."""
import random
from sympy import symbols, expand, Poly, S
x, y, z = symbols('x y z'); gens = (x, y, z); order = 'grlex'
random.seed(1)
def lt(f):
    P = Poly(f, *gens); e = P.monoms(order=order)[0]; return e, P.coeff_monomial(e)
def mono(e):
    r = S(1)
    for v, k in zip(gens, e): r *= v ** k
    return r
def spoly(f, g):
    a, ca = lt(f); b, cb = lt(g)
    return expand(cb*mono(tuple(max(0,bi-ai) for ai,bi in zip(a,b)))*f - ca*mono(tuple(max(0,ai-bi) for ai,bi in zip(a,b)))*g)
def rnd(lead):
    f = random.randint(1, 5) * mono(lead)
    for _ in range(3):
        e = tuple(random.randint(0, 2) for _ in gens)
        if (sum(e), e) < (sum(lead), lead): f += random.randint(-3, 3) * mono(e)
    return expand(f)
ok = 0
for trial in range(200):
    a1 = tuple(random.randint(0, 3) for _ in gens); a2 = tuple(random.randint(0, 3) for _ in gens)
    l = tuple(max(u, v) for u, v in zip(a1, a2))
    ap = tuple(random.randint(0, li) for li in l)          # deg p divides lcm
    g1, g2, p = rnd(a1), rnd(a2), rnd(ap)
    (e1, a), (ep, b), (e2, c) = lt(g1), lt(p), lt(g2)
    l1p = tuple(max(u, v) for u, v in zip(e1, ep)); lp2 = tuple(max(u, v) for u, v in zip(ep, e2))
    L = tuple(max(u, v) for u, v in zip(e1, e2))
    s1 = mono(tuple(Li - li for Li, li in zip(L, l1p))); s2 = mono(tuple(Li - li for Li, li in zip(L, lp2)))
    lhs = expand(b * spoly(g1, g2)); rhs = expand(c*s1*spoly(g1, p) + a*s2*spoly(p, g2))
    ok += (lhs == rhs)
print("identity holds in", ok, "of 200 random cases with lm(p) | lcm(lm g1, lm g2)")
# negative control: lm(p) not dividing the lcm, the shift s1 is not a monomial
g1, g2, p = x**2 + y, y**2 + z, z**3 + x
e1, ep, e2 = lt(g1)[0], lt(p)[0], lt(g2)[0]
L = tuple(max(u, v) for u, v in zip(e1, e2)); l1p = tuple(max(u, v) for u, v in zip(e1, ep))
print("negative control: lcm(g1,g2) =", L, " lcm(g1,p) =", l1p, " lcm(g1,p) divides lcm(g1,g2):",
      all(u <= v for u, v in zip(l1p, L)))
