"""Further concrete instances: the Horner matrix (negative control), Vincent's negative control."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import importlib.util
def say(*a): print(' '.join(str(t) for t in a), flush=True)
def mult_matrix(f, h):
    F = sp.Poly(f, x); n = F.degree(); M = sp.zeros(n, n)
    for k in range(n):
        r = sp.Poly(sp.expand(h * x**k), x, domain=F.domain).rem(F)
        cs = list(reversed(r.all_coeffs())) + [0] * n
        for i in range(n): M[i, k] = cs[i]
    return M
def hermite(f, g):
    n = sp.Poly(f, x).degree()
    return sp.Matrix(n, n, lambda j, k: mult_matrix(f, sp.expand(g * x**(j + k))).trace())
def horner(f, shift=1):
    n = nat_degree(f); cs = coeffs_low_to_high(f) + [0] * (2 * n + 2)
    return sp.Matrix(n, n, lambda i, a: cs[i + a + shift])
def bezout(f, g, d):
    fc = coeffs_low_to_high(f) + [0] * (2 * d + 2); gc = coeffs_low_to_high(g) + [0] * (2 * d + 2)
    return sp.Matrix(d, d, lambda i, j: sum(fc[i + j + 1 - k] * gc[k] - fc[k] * gc[i + j + 1 - k]
                                            for k in range(min(i, j) + 1)))
for f in [2 * x**2 - 3 * x + 1, x**2 - x, x**2 - 2]:
    n = nat_degree(f); g = sp.Integer(1)
    r = sp.rem(sp.diff(f, x), f, x)
    He = hermite(f, g); H1 = horner(f); H0 = horner(f, 0)
    say('f =', f, 'Her(f,1) =', He.tolist(), 'f\' % f =', r, 'Bez =', bezout(f, r, n).tolist(), 'H =', H1.tolist(),
        'H Her H =', (H1 * He * H1).tolist(), '; unshifted (f_{i+a}) =', H0.tolist(), 'gives', (H0 * He * H0).tolist())
say('Her(x^2-2, x^2) =', hermite(x**2 - 2, x**2).tolist(), '; Her(x^2-2, 2) =', hermite(x**2 - 2, sp.Integer(2)).tolist())
def conts(h, bs, m):
    pp, p = (1, 0), (h, 1)
    for k in range(m):
        if k < len(bs):
            pp, p = p, (bs[k] * p[0] + pp[0], bs[k] * p[1] + pp[1])
    return p
bs = [Q(1, 2**(k + 1)) for k in range(40)]
cv = [Q(conts(0, bs, m)[0]) / conts(0, bs, m)[1] for m in range(32)]
say('convs (b_k = 2^-(k+1), head 0):', [str(c) for c in cv[:5]], '...; even-indexed max', sp.N(max(cv[0::2]), 8),
    'odd-indexed min', sp.N(min(cv[1::2]), 8), '; even increasing', all(u < v for u, v in zip(cv[0::2], cv[2::2])),
    'odd decreasing', all(u > v for u, v in zip(cv[1::2], cv[3::2])))
f = sp.expand((x - 1) * (4 * x - 5))
res = []
for m in range(30):
    (pn, qn), (pn1, qn1) = conts(0, bs, m), conts(0, bs, m + 1)
    res.append(var_y(mobius(f, pn1, pn, qn1, qn)))
say('f = (x-1)(4x-5) =', f, ': Var for m = 0..29:', res)
say('dens', [str(conts(0, bs, m)[1]) for m in range(5)])
