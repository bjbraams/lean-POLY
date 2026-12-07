"""Shared helpers: exact polynomial arithmetic with sympy, Mathlib conventions."""
import sympy as sp
from sympy import Matrix, Poly, QQ, ZZ, Rational, symbols

x, y = symbols('x y')

def coeffs_low(p, n=None):
    """coefficients c_0..c_deg of a sympy Poly / expr in x (low to high)."""
    P = Poly(p, x)
    c = list(reversed(P.all_coeffs())) if not P.is_zero else [0]
    if n is not None:
        c = c + [0] * (n + 1 - len(c))
    return c

def coeff(p, i):
    c = coeffs_low(p)
    return c[i] if 0 <= i < len(c) else 0

def natdeg(p):
    P = Poly(p, x)
    return 0 if P.is_zero else P.degree()

def sylvester_mathlib(f, g, m, n):
    """Mathlib's `Polynomial.sylvester f g m n` (rows i, columns: first n columns from g? see def)."""
    N = m + n
    M = sp.zeros(N, N)
    for i in range(N):
        for j in range(N):
            if j < n:  # addCases left: j1 = j, uses g? No: left block has size m
                pass
    # Mathlib: Matrix (Fin (m+n)) ; j.addCases (left: Fin m) (right: Fin n)
    for i in range(N):
        for j in range(N):
            if j < m:
                j1 = j
                M[i, j] = coeff(g, i - j1) if j1 <= i <= j1 + n else 0
            else:
                j1 = j - m
                M[i, j] = coeff(f, i - j1) if j1 <= i <= j1 + m else 0
    return M

def resultant_mathlib(f, g, m=None, n=None):
    if m is None: m = natdeg(f)
    if n is None: n = natdeg(g)
    return sp.expand(sylvester_mathlib(f, g, m, n).det())

def discr_mathlib(f):
    """Res(f,f') = (-1)^{n(n-1)/2} lc(f) disc(f), for deg f >= 1."""
    n = natdeg(f)
    lc = coeff(f, n)
    r = resultant_mathlib(f, sp.diff(f, x), n, n - 1)
    return sp.simplify(r * (-1) ** (n * (n - 1) // 2) / lc)
