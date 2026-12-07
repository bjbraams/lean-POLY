"""Checks for Layer 7 (norm method): K = Q, P monic irreducible, L = Q[y]/(P) = Q(alpha).
A polynomial f over L is represented by F(x, y) with deg_y F < deg P; N(f) = Res_y(P(y), F)."""
import itertools, random
import sympy
from sympy import symbols, Poly, QQ, resultant, expand, factor_list, gcd, rem, sqf_list, degree

random.seed(7)
x, y = symbols('x y')

def red(F, P):
    """reduce the coefficients (polynomials in y) modulo P"""
    F = expand(F)
    if F == 0: return sympy.Integer(0)
    return expand(sum(rem(c, P, y) * x ** k for (k,), c in Poly(F, x).terms()))
def N(F, P): return expand(resultant(P, F, y))
def squarefree(G): return all(e == 1 for _, e in sqf_list(Poly(G, x))[1]) and G != 0
def rand_f(P, dx, B=2):
    dy = degree(P, y)
    F = sum(random.randint(-B, B) * x ** i * y ** j for i in range(dx) for j in range(dy)) + x ** dx
    return expand(F)

for P in (y ** 2 - 2, y ** 2 + y + 1, y ** 3 - 2, y ** 3 - y - 1):
    n = degree(P, y); alpha = sympy.CRootOf(P, 0) if n == 3 else sympy.roots(P, y).popitem()[0]
    roots = [sympy.CRootOf(P, i) for i in range(n)]
    nmul = ndvd = nconj = npow = nfac = 0
    for trial in range(6):
        F = rand_f(P, random.randint(1, 2)); G = rand_f(P, 1)
        NF, NG = N(F, P), N(G, P)
        assert expand(Poly(F.subs(y, alpha), x, extension=alpha).norm().as_expr() - NF) == 0
        # multiplicativity (the product is reduced modulo P in y)
        assert expand(N(red(F * G, P), P) - NF * NG) == 0; nmul += 1
        # product over the conjugates (numerically at a few points)
        for x0 in (0, 1, sympy.Rational(-3, 2)):
            val = sympy.prod([F.subs({x: x0, y: r}) for r in roots])
            assert abs(sympy.N(val - NF.subs(x, x0), 30)) < 1e-15; nconj += 1
        # f | N(f) over L: N(f)(x) reduced modulo F with coefficients in Q(alpha)
        r = sympy.rem(Poly(NF, x, extension=alpha), Poly(F.subs(y, alpha), x, extension=alpha))
        assert r.is_zero; ndvd += 1
        # irreducible factors of f over L have norms that are powers of one irreducible over Q
        c, facs = factor_list(Poly(F.subs(y, alpha), x, extension=alpha))
        for u, e in facs:
            NU = u.norm().as_expr()        # sympy's norm over the number field
            ff = factor_list(Poly(NU, x))[1]
            assert len(ff) == 1; npow += 1
        # squarefree norm => factorization by gcds
        if squarefree(NF):
            pieces = []
            for Gi, e in factor_list(Poly(NF, x))[1]:
                gi = gcd(Poly(F.subs(y, alpha), x, extension=alpha), Poly(Gi.as_expr(), x, extension=alpha))
                assert len(factor_list(gi)[1]) == 1 and factor_list(gi)[1][0][1] == 1   # irreducible
                pieces.append(gi)
            pr = pieces[0]
            for g_ in pieces[1:]: pr = pr * g_
            assert (pr.monic() - Poly(F.subs(y, alpha), x, extension=alpha).monic()).is_zero; nfac += 1
    # N(g) = g^n for g over Q
    for g in (x, x + 3, x ** 2 + 1, sympy.Integer(2), sympy.Integer(1)):
        assert expand(N(g + 0 * y, P) - g ** n) == 0
    print(f"P = {P}: multiplicativity {nmul}, conjugate product {nconj}, f | N(f) {ndvd}, norms of irreducibles are prime powers {npow}, gcd factorization {nfac}")

# shifts: f = x^2 - 2 over Q(sqrt 2) = (x - a)(x + a); N(f(x - s a)) squarefree except for finitely many s
P = y ** 2 - 2; F = x ** 2 - 2
bad = [s for s in range(-6, 7) if not squarefree(N(red(F.subs(x, x - s * y), P), P))]
print("f = x^2 - 2 over Q(sqrt 2): N(f) =", sympy.factor(N(F, P)), "; shifts s in [-6, 6] with N(f(x - s alpha)) not squarefree:", bad)
print("   s = 2: N =", sympy.factor(N(red(F.subs(x, x - 2 * y), P), P)))
# controls
print("control f = x^2 (not squarefree): N(f(x - s alpha)) =", [sympy.factor(N(red(((x - s * y) ** 2), P), P)) for s in (0, 1)], "never squarefree")
print("control N(0) =", N(sympy.Integer(0) + 0 * y, P), "; N(1) =", N(sympy.Integer(1) + 0 * y, P), "; N(alpha) =", N(y, P), "(the field norm, as a constant)")
print("control P = y^2 - 1 reducible: f = x - y, N(f) =", sympy.factor(N(x - y, y ** 2 - 1)), "is not a power of an irreducible")
