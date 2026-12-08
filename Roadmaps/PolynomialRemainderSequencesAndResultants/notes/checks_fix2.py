"""Fix after pre-review 2: 7.1 at formal degrees; all resultants are Sylvester determinants
(Mathlib's `Polynomial.sylvester`), never sympy.resultant."""
import random, itertools
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from common import x, coeff, natdeg, resultant_mathlib, discr_mathlib
a, b = sp.symbols('a b')
random.seed(7)
def has_common_root(f, g):
    f, g = sp.expand(f), sp.expand(g)
    if f == 0 and g == 0: return True
    if f == 0: return natdeg(g) > 0
    if g == 0: return natdeg(f) > 0
    return sp.gcd(sp.Poly(f, x), sp.Poly(g, x)).degree() > 0
def rpoly(d, lo=-2, hi=2):
    return sum(random.randint(lo, hi) * x**i for i in range(d + 1)) + 0 * x
# (1) phi = id over Q, formal degrees m >= deg f, n >= deg g, (m, n) != (0, 0)
bad = tot = 0; cnt = {(l, r): 0 for l in (0, 1) for r in (0, 1)}
for m, n in itertools.product(range(4), range(4)):
    if m == n == 0: continue
    for _ in range(120):
        f = rpoly(random.randint(0, m)); g = rpoly(random.randint(0, n))
        if random.random() < 0.3:   # force a common factor
            h = x - random.randint(-1, 1); f = sp.expand(f * h); g = sp.expand(g * h)
        if natdeg(f) > m or natdeg(g) > n: continue
        lhs = resultant_mathlib(f, g, m, n) == 0
        both = coeff(f, m) == 0 and coeff(g, n) == 0
        rhs = both or has_common_root(f, g)
        tot += 1; bad += lhs != rhs; cnt[(int(lhs), int(both))] += 1
print(f"(1) formal degrees over Q: {tot} cases, mismatches {bad}, (Res=0, both coeff vanish) counts {cnt}")
# (2) specialization Z[a] -> Q, a -> v, formal degrees
bad = tot = 0
for m, n in itertools.product(range(4), range(4)):
    if m == n == 0: continue
    for _ in range(40):
        f = sp.expand(rpoly(m) + a * rpoly(m)); g = sp.expand(rpoly(n) + a * rpoly(n))
        R = resultant_mathlib(f, g, m, n)
        for v in (-1, 0, 1):
            fv, gv = sp.expand(f.subs(a, v)), sp.expand(g.subs(a, v))
            lhs = sp.expand(R.subs(a, v)) == 0
            rhs = (coeff(fv, m) == 0 and coeff(gv, n) == 0) or has_common_root(fv, gv)
            tot += 1; bad += lhs != rhs
print(f"(2) specializations Z[a] -> Q at formal degrees: {tot} cases, mismatches {bad}")
# (3) the Checks of 7.1
print("Res_{1,2}(aX+1, X^2-1) =", resultant_mathlib(a*x + 1, x**2 - 1, 1, 2))
print("Res_{1,1}(aX, X-3) =", resultant_mathlib(a*x, x - 3, 1, 1))
print("Res_{2,1}(aX^2+1, aX+1) =", sp.factor(resultant_mathlib(a*x**2 + 1, a*x + 1, 2, 1)))
print("Res_{2,0}(X^2+1, b) =", resultant_mathlib(x**2 + 1, b + 0*x, 2, 0))
print("Res_{0,0}(a, b) =", resultant_mathlib(a + 0*x, b + 0*x, 0, 0))
print("Res_{2,2}(X, X+1) =", resultant_mathlib(x, x + 1, 2, 2), " Res_{1,1}(X, X+1) =", resultant_mathlib(x, x + 1, 1, 1))
print("Res_{2,2}(X, X^2+1) =", resultant_mathlib(x, x**2 + 1, 2, 2))
print("Res_{1,1}(1, 1) =", resultant_mathlib(1 + 0*x, 1 + 0*x, 1, 1), " Res_{1,0}(1, 1) =", resultant_mathlib(1 + 0*x, 1 + 0*x, 1, 0))
# ArithmeticDynamics 0.12 endpoint checks through dehomogenisation X1 = 1
print("AD 0.12: Res_{2,2}(X^2, X) =", resultant_mathlib(x**2, x, 2, 2), " Res_{2,2}(X^2, 1) =", resultant_mathlib(x**2, 1 + 0*x, 2, 2))
print("AD 0.12: Res_{3,3}(X(X^2+1), X^2+1) =", resultant_mathlib(x*(x**2+1), x**2 + 1, 3, 3))
# (4) binomial resultant, Sylvester, 0 <= r, s <= 7
bad = 0
for r in range(8):
    for s in range(8):
        d = sp.gcd(r, s)
        rhs = (-1)**((r + 1) * s) * ((a**(s // d) - b**(r // d))**d if d else 1)
        bad += sp.expand(resultant_mathlib(x**r - a, x**s - b, r, s) - rhs) != 0
print("(4) binomial resultant 0 <= r, s <= 7 by Sylvester determinants: mismatches", bad)
for r, s in ((1, 1), (2, 4), (2, 3), (0, 3), (0, 0)):
    print(f"   Res_({r},{s}) =", sp.factor(resultant_mathlib(x**r - a, x**s - b, r, s)))
# sympy's own resultant, for the record (wrong sign when deg f < deg g are both odd)
print("   sympy.resultant(x-2, x^3-5) =", sp.resultant(x - 2, x**3 - 5, x), "; Sylvester:", resultant_mathlib(x - 2, x**3 - 5))
# (5) Swan, all 0 < k < n <= 9, and the a = 0 reduction, the pinned quintic and quartic
def swan(n, k):
    d = sp.gcd(n, k); n1, k1 = n // d, k // d
    S = n**n1 * b**(n1 - k1) + (-1)**(n1 + 1) * (n - k)**(n1 - k1) * k**k1 * a**n1
    return (-1)**(n * (n - 1) // 2) * b**(k - 1) * S**d
bad = bad0 = 0
for n in range(2, 10):
    for k in range(1, n):
        bad += sp.expand(discr_mathlib(x**n + a * x**k + b) - swan(n, k)) != 0
        bad0 += sp.expand(swan(n, k).subs(a, 0) - (-1)**(n*(n-1)//2) * n**n * b**(n-1)) != 0
print("(5) Swan 0 < k < n <= 9: mismatches", bad, "; a = 0 reduction mismatches", bad0)
for n, k in ((2, 1), (3, 1), (4, 2), (5, 2), (6, 4), (5, 1), (4, 1)):
    print(f"   Swan({n},{k}) =", sp.factor(swan(n, k)))
p, q, r = 0, a, b
print("   depressed quartic at p = 0:", sp.expand(256*r**3 - 128*p**2*r**2 + 144*p*q**2*r - 27*q**4 + 16*p**4*r - 4*p**3*q**2))
print("   k = n = 3 control: formula at a=1:", sp.expand(swan(3, 3).subs(a, 1)), " Disc(2X^3+b) =", discr_mathlib(2*x**3 + b))
print("Res_{1,1}(X^2+X+1, X+1) =", resultant_mathlib(x**2 + x + 1, x + 1, 1, 1), "(negative control: deg f > m)")
