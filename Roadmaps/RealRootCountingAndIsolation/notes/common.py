"""Shared helpers for the numerical checks (exact arithmetic with sympy)."""
import sympy as sp
from sympy import Rational as Q

x, y = sp.symbols('x y')


def sign(v):
    v = sp.sympify(v)
    if v == 0:
        return 0
    return 1 if bool(v > 0) else -1


def var(seq):
    """Number of sign variations after deleting zeros (Mathlib's List.signVariations)."""
    s = [sign(c) for c in seq if c != 0]
    return sum(1 for a, b in zip(s, s[1:]) if a * b < 0)


def first_sign(seq):
    for c in seq:
        if c != 0:
            return sign(c)
    return 0


def last_sign(seq):
    return first_sign(list(reversed(seq)))


def coeffs_low_to_high(p):
    P = sp.Poly(p, x)
    return list(reversed(P.all_coeffs())) if not P.is_zero else [0]


def var_poly(p):
    return var(coeffs_low_to_high(p))


def nat_degree(p):
    P = sp.Poly(p, x)
    return 0 if P.is_zero else P.degree()


def real_roots_mult(p):
    """Real roots with multiplicity, as exact sympy numbers (CRootOf)."""
    P = sp.Poly(p, x)
    if P.is_zero or P.degree() <= 0:
        return []
    return sp.real_roots(P)


def count_roots(p, pred):
    return sum(1 for r in real_roots_mult(p) if pred(r))


def fourier_sequence(p):
    n = nat_degree(p)
    return [sp.diff(p, x, i) for i in range(n + 1)]


def var_at(polys, a):
    return var([sp.expand(q).subs(x, a) for q in polys])


def lc(p):
    P = sp.Poly(p, x)
    return 0 if P.is_zero else P.LC()


def var_at_top(polys):
    return var([lc(q) for q in polys])


def var_at_bot(polys):
    return var([lc(q) * (-1) ** nat_degree(q) for q in polys])


def deriv_sign_right(p, c):
    """Sign of p immediately to the right of c: sign of the first nonzero derivative at c."""
    q = sp.expand(p)
    if q == 0:
        return 0
    k = 0
    while True:
        v = sp.diff(q, x, k).subs(x, c)
        if v != 0:
            return sign(v)
        k += 1


def deriv_sign_left(p, c):
    q = sp.expand(p)
    if q == 0:
        return 0
    k = 0
    while True:
        v = sp.diff(q, x, k).subs(x, c)
        if v != 0:
            return sign(v) * (-1) ** k
        k += 1


def var_right(polys, c):
    return var([deriv_sign_right(q, c) for q in polys])


def var_left(polys, c):
    return var([deriv_sign_left(q, c) for q in polys])


def mobius(p, al, be, ga, de):
    """Sum_i f_i (al y + be)^i (ga y + de)^(n - i), n = natDegree f."""
    n = nat_degree(p)
    cs = coeffs_low_to_high(p)
    return sp.expand(sum(cs[i] * (al * y + be) ** i * (ga * y + de) ** (n - i)
                         for i in range(len(cs))))


def var_y(q):
    Pq = sp.Poly(q, y)
    cs = list(reversed(Pq.all_coeffs())) if not Pq.is_zero else [0]
    return var(cs)


def interval_var(p, a, b):
    return var_y(mobius(p, b, a, 1, 1))
