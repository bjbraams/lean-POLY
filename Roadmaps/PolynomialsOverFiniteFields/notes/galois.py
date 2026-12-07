"""Layer 7 check: the degree of the splitting field of any f over F_q is the lcm of the degrees
of its distinct monic irreducible factors (squarefree or not, constants and 0 included)."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ff import GF, lcm
from functools import reduce

for (p, r, D) in [(2, 1, 7), (3, 1, 5), (2, 2, 4), (5, 1, 3)]:
    F = GF(p, r); q = F.q
    cnt = nonsep = 0
    for m in range(0, D + 1):
        for f in F.monic_polys(m):
            fac = F.factor(f) if m >= 1 else {}
            L = reduce(lcm, [F.deg(g) for g in fac], 1)
            # splitting degree: least n >= 1 with every root in F_(q^n), i.e. rad(f) | X^(q^n) - X
            rad = (1,)
            for g in fac:
                rad = F.pmul(rad, g)
            n = 1
            if F.deg(rad) >= 1:
                xp = F.ppow((0, 1), q, rad)
                while F.pmod(F.psub(xp, (0, 1)), rad) != ():
                    xp = F.ppow(xp, q, rad)
                    n += 1
            assert n == L, (f, n, L)
            cnt += 1
            nonsep += any(e > 1 for e in fac.values())
    print(f"q={q}: {cnt} monic polynomials of degree <= {D} ({nonsep} not squarefree):",
          "splitting degree = lcm of distinct factor degrees")
print("f = 0 and constants: normalizedFactors = 0, lcm of the empty multiset = 1 = |Gal|")
