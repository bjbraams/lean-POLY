"""Checks added in the fix round (run with python3 -I)."""
from itertools import product
from math import comb
from fractions import Fraction
from sympy import symbols, groebner, Poly, QQ, expand

x, y, z, w = symbols('x y z w')

print("== C01: (d+3)^(4^n) <= (d+2)^(8^n)")
for n in range(0, 4):
    fails = [d for d in range(0, 8) if (d + 3) ** (4 ** n) > (d + 2) ** (8 ** n)]
    print("n =", n, "fails at d in", fails)

print("== C05: reduced basis of (x^2, y^3, 1 - w(x-1)) by order")
gens = [x**2, y**3, 1 - w*(x - 1)]
for order in ['lex', 'grlex', 'grevlex']:
    for vs in [(x, y, w), (w, x, y)]:
        G = groebner(gens, *vs, order=order)
        print(order, vs, list(G.exprs))

print("== C11: chart index (first nonzero coordinate) and chart point")
def chart(v):
    i = next(j for j, c in enumerate(v) if c != 0)
    return i, tuple(Fraction(c, v[i]) for j, c in enumerate(v) if j != i)
def chart_last(v):
    i = max(j for j, c in enumerate(v) if c != 0)
    return i, tuple(Fraction(c, v[i]) for j, c in enumerate(v) if j != i)
for v in [(1, 2, 3), (0, 2, 4), (0, 0, 1), (2, 4, 6)]:
    print(v, "first:", chart(v), "last:", chart_last(v))

print("== F03: cones")
def multichoose(k, r):
    if k == 0:
        return 1 if r == 0 else 0
    return comb(k + r - 1, r)
def coneHF(a, k, zz):
    return multichoose(k, zz - a) if a <= zz else 0
def HF(P, zz):
    return sum(coneHF(a, k, zz) for a, k in P)
def fan(a, k):
    return [(a, 0)] + [(a + 1, j + 1) for j in range(k)]
ok = all(HF(fan(a, k), zz) == coneHF(a, k, zz)
         for a in range(4) for k in range(5) for zz in range(12))
print("fan has the Hilbert function of its cone (a<4, k<5, z<12):", ok)
# standard monomials of (x^2, y^3) in k[x, y]: cones 1, x, y, xy, y^2, xy^2 (dimension 0)
P = [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (3, 0)]
print("HF of standard monomials of (x^2,y^3):", [HF(P, zz) for zz in range(6)])
# standard monomials of (x^2, xy) in k[x, y]: the cone k[y] and the monomial x
P2 = [(0, 1), (1, 0)]
print("HF of standard monomials of (x^2,xy):", [HF(P2, zz) for zz in range(6)])
# decomposition of k[x,y] along (x^2, y^3): N(I) + x^2 N(0 : x^2) + y^3 N((x^2) : y^3)
# N(0 : x^2) = k[x,y] = cone (0,2); N((x^2):y^3) = N(x^2) = cones 1*k[y], x*k[y]
R = P + [(2, 2)] + [(3, 1), (4, 1)]
print("ring decomposition along (x^2, y^3):", [HF(R, zz) for zz in range(8)],
      [multichoose(2, zz) for zz in range(8)])
print("== F03: (max(d,1)+1)^(2^N) + 1 <= (d+2)^(3^N), N >= 1")
bad = [(N, d) for N in range(1, 6) for d in range(0, 30)
       if (max(d, 1) + 1) ** (2 ** N) + 1 > (d + 2) ** (3 ** N)]
print("violations:", bad)
print("N = 0:", [((max(d, 1) + 1) ** 1 + 1, (d + 2) ** 1) for d in range(3)])

print("== 6.5: Hilbert function of two coprime forms in three variables")
def hf2(m, n, d):
    c = lambda t: comb(t + 2, 2) if t >= 0 else 0
    return c(d) - c(d - m) - c(d - n) + c(d - m - n)
bad = [(m, n, d) for m in range(0, 7) for n in range(0, 7) for d in range(m + n, m + n + 6)
       if hf2(m, n, d) != m * n]
print("C(d+2,2)-C(d-m+2,2)-C(d-n+2,2)+C(d-m-n+2,2) = mn for d >= m+n, violations:", bad)
print("d = m+n-3 with m = n = 1:", hf2(1, 1, -1), " d = m+n-2, m=n=2:", hf2(2, 2, 2))

print("== 6.4/6.5: the chart l = 1 for the cubics of 6.5")
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from groebner_tools import quotient_dim, local_multiplicity
f = x**3 + y**3 - 2*x*y*z
g = 2*x**3 - 4*x**2*y + 3*x*y**2 + y**3 - 2*y**2*z
for l, name in [(z, "z"), (x + y + z, "x + y + z"), (2*x - y + 3*z, "2x - y + 3z")]:
    I = [f, g, l - 1]
    pts = [(0, 0, 1), (1, 1, 1), (4, -8, 7)]
    vals = [l.subs({x: p[0], y: p[1], z: p[2]}) for p in pts]
    dim = quotient_dim(I, (x, y, z))
    mult = [local_multiplicity(I, (x, y, z), tuple(c / v for c in p))
            for p, v in zip(pts, vals)]
    print("l =", name, " l(p) =", vals, " dim k[x,y,z]/(f,g,l-1) =", dim, " multiplicities", mult)
# a linear form vanishing at a common zero: l = x - y vanishes at [0:0:1] and [1:1:1]
I = [f, g, x - y - 1]
print("l = x - y: dim k[x,y,z]/(f,g,l-1) =", quotient_dim(I, (x, y, z)), "(not 9)")
