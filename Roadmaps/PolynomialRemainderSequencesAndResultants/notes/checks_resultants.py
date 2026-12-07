"""Checks for Layer 7: binomial resultants, Swan's trinomial discriminant, specialization."""
import sys
sys.path.insert(0, '.')
from common import *
from math import gcd
a, b = sp.symbols('a b')
out = []
# 7.2 binomial resultant at formal degrees r, s (r = 0 or s = 0 allowed)
bad = 0; badalt = 0
for r in range(0, 6):
    for s in range(0, 6):
        lhs = resultant_mathlib(x**r - a, x**s - b, r, s)
        d = gcd(r, s)
        rhs = sp.expand((-1)**((r + 1) * s) * (a**(s // d) - b**(r // d))**d) if d > 0 else 1
        alt = sp.expand((-1)**s * (a**(s // d) - b**(r // d))**d) if d > 0 else 1  # as printed
        if sp.expand(lhs - rhs) != 0: bad += 1
        if sp.expand(lhs - alt) != 0: badalt += 1
out.append(f"Res_(r,s)(X^r - a, X^s - b) = (-1)^((r+1)s) (a^(s/d) - b^(r/d))^d, 0 <= r,s <= 5: mismatches {bad}")
out.append(f"  negative control, the sign (-1)^s printed in Prasolov Example 1.3.10: mismatches {badalt} (exactly the cases r, s both odd)")
out.append(f"  r = s = 1: Res = {resultant_mathlib(x - a, x - b, 1, 1)} (Mathlib: Res(X - a, g) = g(a))")
out.append(f"  r = 2, s = 4: Res = {sp.factor(resultant_mathlib(x**2 - a, x**4 - b, 2, 4))}")
# 7.2 Swan
def swan(n, k):
    d = gcd(n, k); n1, k1 = n // d, k // d
    return sp.expand((-1)**(n*(n-1)//2) * b**(k-1) * (n**n1 * b**(n1-k1)
            + (-1)**(n1+1) * (n-k)**(n1-k1) * k**k1 * a**n1)**d)
bad = 0; cnt = 0
for n in range(2, 9):
    for k in range(1, n):
        f = x**n + a*x**k + b
        if sp.expand(discr_mathlib(f) - swan(n, k)) != 0:
            bad += 1; print("swan mismatch", n, k)
        cnt += 1
out.append(f"Swan's formula, 2 <= n <= 8, 0 < k < n ({cnt} cases): mismatches {bad}")
out.append(f"  n = 2, k = 1: disc(X^2 + aX + b) = {discr_mathlib(x**2+a*x+b)}, formula {swan(2,1)}")
out.append(f"  n = 3, k = 1: disc(X^3 + aX + b) = {discr_mathlib(x**3+a*x+b)}")
out.append(f"  n = 4, k = 2 (d = 2): {sp.factor(discr_mathlib(x**4+a*x**2+b))}")
out.append(f"  b = 0, k = 2, n = 4: disc(X^4 + aX^2) = {discr_mathlib(x**4+a*x**2)} (repeated root 0; b^(k-1) factor)")
out.append(f"  b = 0, k = 1, n = 3: disc(X^3 + aX) = {discr_mathlib(x**3+a*x)}, formula at b = 0: {swan(3,1).subs(b,0)}")
out.append(f"  negative control k = n = 3 (excluded): disc(X^3 + aX^3 + b) at a = 1 = {discr_mathlib(2*x**3 + b)}, formula = {swan(3,3).subs(a,1) if True else ''}")
bad = 0
for n in range(2, 9):
    for k in range(1, n):
        tc = sp.expand((-1)**(n*(n-1)//2) * n**n * (b)**(n-1))   # discr_X_pow_sub_C at -b
        if sp.expand(swan(n, k).subs(a, 0) - tc) != 0: bad += 1
out.append(f"a = 0: Swan = (-1)^(n(n-1)/2) n^n b^(n-1) = Tau Ceti discr_X_pow_sub_C at -b, 2 <= n <= 8, all k: mismatches {bad}")
# 7.1 specialization (phi: Z[a] -> C, a -> value)
def common_root(f, g):
    G = sp.gcd(Poly(f, x), Poly(g, x)) if not (sp.expand(f) == 0 and sp.expand(g) == 0) else None
    if sp.expand(f) == 0: return natdeg(g) > 0 or sp.expand(g) == 0
    if sp.expand(g) == 0: return natdeg(f) > 0
    return G.degree() > 0
tests = [(a*x + 1, x**2 - 1, 0), (a*x**2 + x, a*x + 2, 0), (a*x, x - 3, 0), (a*x**2 + 1, a*x + 1, 0),
         ((a-1)*x**2 + x - 1, x**2 - 1, 1), (x**2 + a, x - 2, -4), (x**2 + a, x - 2, 3),
         (a*x**2 + 3*x, (a)*x**3 + x - 1, 0)]
bad = 0
for f, g, v in tests:
    R = resultant_mathlib(f, g)
    lhs = sp.expand(R.subs(a, v)) == 0
    fv, gv = sp.expand(f.subs(a, v)), sp.expand(g.subs(a, v))
    lcf, lcg = coeff(f, natdeg(f)).subs(a, v), coeff(g, natdeg(g)).subs(a, v)
    rhs = (lcf == 0 and lcg == 0) or common_root(fv, gv)
    out.append(f"  f = {f}, g = {g}, a -> {v}: phi(Res) = {sp.expand(R.subs(a, v))}, both lc vanish = {lcf == 0 and lcg == 0}, common root = {common_root(fv, gv)}")
    bad += lhs != rhs
out.append(f"map_resultant_eq_zero_iff on {len(tests)} specializations: mismatches {bad}")
# negative control: degree-zero f is excluded
f, g = a + 0*x, x - 1
out.append(f"negative control, degree hypothesis: f = a, g = b of degree 0, a, b -> 0: Res_(0,0) = {resultant_mathlib(a + 0*x, b + 0*x)} -> 1, not 0, while both leading coefficients vanish")
print("\n".join(out))
