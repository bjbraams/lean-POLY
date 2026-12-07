"""Layer 8 checks (python3 -I): the norm as a product over the roots of P, with repeated roots and
with an inseparable P; f | N(f) for reducible P; the shift theorem in characteristic p.

All polynomial arithmetic is done with integer coefficients and reduced modulo p; determinants
are polynomial in the entries, so reducing afterwards is exact.  Formal degrees are read off the
reduced polynomials.
"""
import itertools
import sympy as sp

y, x, s, T = sp.symbols('y x s T')   # T: a generator of the big ring Omega (tau or a root w)


def red(e, p, gens):
    e = sp.expand(e)
    if e == 0:
        return sp.Integer(0)
    return sp.Poly(e, *gens, modulus=p).as_expr()


def coeffs(e, v):
    """coefficients of e in the variable v, low to high (e already reduced)"""
    e = sp.expand(e)
    if e == 0:
        return []
    P = sp.Poly(e, v)
    return list(reversed(P.all_coeffs()))


def sylvester(f, g, v):
    """Mathlib's Polynomial.sylvester f g m n with m = natDegree f, n = natDegree g (in v)."""
    cf, cg = coeffs(f, v), coeffs(g, v)
    m, n = max(len(cf) - 1, 0), max(len(cg) - 1, 0)
    def co(c, i):
        return c[i] if 0 <= i < len(c) else 0
    M = sp.zeros(m + n, m + n)
    for i in range(m + n):
        for j in range(m + n):
            if j < m:
                M[i, j] = co(cg, i - j) if j <= i <= j + n else 0
            else:
                j1 = j - m
                M[i, j] = co(cf, i - j1) if j1 <= i <= j1 + m else 0
    return M


def resultant(f, g, v):
    M = sylvester(f, g, v)
    if M.shape[0] == 0:
        return sp.Integer(1)
    return M.det(method='berkowitz')


def rem_y(F, P):
    """remainder of F by the monic P as polynomials in y (integer arithmetic, exact)"""
    return sp.rem(sp.expand(F), P, y)


# ---------------------------------------------------------------- T1: product over the roots
def t1():
    total = 0
    # (p, P(y) over K, roots in Omega with multiplicity, relation of Omega (or None),
    #  coefficient set of K, name)
    w = T
    cases = [
        (2, sp.Integer(1), [], None, [0, 1], 'P = 1'),
        (2, y, [0], None, [0, 1], 'P = y'),
        (2, y**2, [0, 0], None, [0, 1], 'P = y^2'),
        (2, y**2 + 1, [1, 1], None, [0, 1], 'P = (y+1)^2'),
        (2, y**2 + y, [0, 1], None, [0, 1], 'P = y(y+1)'),
        (2, y**3, [0, 0, 0], None, [0, 1], 'P = y^3'),
        (2, y**3 + y**2, [0, 0, 1], None, [0, 1], 'P = y^2(y+1)'),
        (3, y**2, [0, 0], None, [0, 1, 2], 'P = y^2'),
        (3, y**2 + y + 1, [1, 1], None, [0, 1, 2], 'P = (y-1)^2'),
        (3, y**2 - 1, [1, 2], None, [0, 1, 2], 'P = y^2-1'),
        (2, y**2 + y + 1, [w, w + 1], w**2 + w + 1, [0, 1], 'P = y^2+y+1, Omega = F_4'),
        (2, y**4 + y**2 + 1, [w, w, w + 1, w + 1], w**2 + w + 1, [0, 1],
         'P = (y^2+y+1)^2, Omega = F_4'),
        # K = F_2(t), t = T^2: P = y^2 - t is irreducible and inseparable, root T twice
        (2, y**2 + T**2, [T, T], None, [0, 1, T**2, T**2 + 1], 'P = y^2 - t over F_2(t)'),
        # K = F_3(t), t = T^3: P = y^3 - t, root T three times
        (3, y**3 - T**3, [T, T, T], None, [0, 1, T**3], 'P = y^3 - t over F_3(t)'),
    ]
    for p, P, roots, rel, cset, name in cases:
        dP = sp.degree(P, y) if P != 1 else 0
        gens = (y, x, T)
        acoefs = [sum(c * y**i for i, c in enumerate(cs))
                  for cs in itertools.product(cset, repeat=dP)] if dP else [sp.Integer(0)]
        # A = K[y]/(P) elements as reduced polynomials in y; if dP = 0, A is the zero ring
        maxdeg = 2 if len(acoefs) <= 9 else 1
        fs = [sum(c * x**j for j, c in enumerate(cs))
              for d in range(0, maxdeg + 1) for cs in itertools.product(acoefs, repeat=d + 1)]
        if len(fs) > 400:
            import random
            random.seed(7)
            fs = random.sample(fs, 400)
        n = 0
        for F in fs:
            F = red(F, p, gens)
            N = red(resultant(P, F, y), p, gens)
            prod = sp.Integer(1)
            for b in roots:
                prod = sp.expand(prod * F.subs(y, b)) if F != 0 else sp.Integer(0)
            if rel is not None:
                N = sp.rem(N, rel, T)
                prod = sp.rem(sp.expand(prod), rel, T)
            assert red(N - prod, p, gens) == 0, (name, F, N, prod)
            n += 1
        total += n
        print(f'  T1 {name}: {n} polynomials f, norm = product over the roots: OK')
    print('T1 total', total)


# ---------------------------------------------------------------- T2: f | N(f), P reducible
def t2():
    for p, P, name, fdeg in [(2, y**2, 'F_2[y]/(y^2)', 2), (2, y**2 + y, 'F_2[y]/(y^2+y)', 2),
                             (3, y**2, 'F_3[y]/(y^2)', 1), (2, y**3, 'F_2[y]/(y^3)', 1),
                             (3, y**2 - 1, 'F_3[y]/(y^2-1)', 1)]:
        dP = sp.degree(P, y)
        gens = (y, x)
        A = [sum(c * y**i for i, c in enumerate(cs)) for cs in itertools.product(range(p), repeat=dP)]
        fs = [sum(c * x**j for j, c in enumerate(cs))
              for d in range(0, fdeg + 1) for cs in itertools.product(A, repeat=d + 1)]
        cdeg = fdeg * (dP - 1)
        gs = [sum(c * x**j for j, c in enumerate(cs)) for cs in itertools.product(A, repeat=cdeg + 1)]
        gpolys = [sp.Poly(g, y, x, modulus=p) for g in gs]
        Pp = sp.Poly(P, y, x, modulus=p)
        n = 0
        for F in fs:
            F = red(F, p, gens)
            N = red(resultant(P, F, y), p, gens)
            Fp = sp.Poly(F, y, x, modulus=p)
            Np = sp.Poly(N, y, x, modulus=p)
            ok = False
            for g in gpolys:
                prod = (Fp * g).as_expr()
                r = red(rem_y(prod, P), p, gens)
                if sp.Poly(r, y, x, modulus=p) == Np:
                    ok = True
                    break
            assert ok, (name, F, N)
            n += 1
        print(f'  T2 {name}: f | N(f) in A[x] for all {n} polynomials f of degree <= {fdeg}')


# ---------------------------------------------------------------- T3: the shift theorem, char p
def norm_shift(p, P, F):
    """N(f(x - s*alpha)) as a polynomial in x over F_p[T][s]"""
    gens = (y, x, s, T)
    G = red(rem_y(sp.expand(F.subs(x, x - s * y)), P), p, gens)
    return red(resultant(P, G, y), p, (x, s, T))


def disc_s(p, N):
    """the discriminant in x of the monic N, a polynomial in s and T, modulo p"""
    D = sp.resultant(N, sp.diff(N, x), x)
    return red(D, p, (s, T))


def t3():
    t = T
    cases = [
        (3, y**2 - t, x - y, 'p=3, P=y^2-t, f=x-alpha'),
        (3, y**2 - t, x**2 - y, 'p=3, P=y^2-t, f=x^2-alpha'),
        (3, y**2 - t, x**2 - t, 'p=3, P=y^2-t, f=x^2-t'),
        (3, y**2 - t, x**3 - x - y, 'p=3, P=y^2-t, f=x^3-x-alpha (Artin-Schreier)'),
        (2, y**2 + y + t, x - y, 'p=2, P=y^2+y+t, f=x-alpha'),
        (2, y**2 + y + t, x**2 + x + y, 'p=2, P=y^2+y+t, f=x^2+x+alpha'),
        (2, y**2 + y + t, x**3 + y, 'p=2, P=y^2+y+t, f=x^3+alpha'),
        (2, y**3 - t, x**2 + x + y, 'p=2, P=y^3-t, f=x^2+x+alpha'),
        (5, y**2 - t, x**2 - y * x + 1, 'p=5, P=y^2-t, f=x^2-alpha x+1'),
    ]
    print('  separable P and f: the discriminant D(s) of N(f(x - s alpha)) is a nonzero polynomial')
    for p, P, F, name in cases:
        # hypotheses: P and f separable (discriminants nonzero in characteristic p)
        dP = red(sp.resultant(P, sp.diff(P, y), y), p, (T,))
        assert dP != 0, name
        N0 = red(resultant(P, red(F, p, (y, x, T)), y), p, (x, T))   # N(f): separable f => ...
        N = norm_shift(p, P, F)
        D = disc_s(p, N)
        assert D != 0, name
        print(f'  T3 {name}: deg_x N = {sp.degree(N, x)}, deg_s D = {sp.degree(D, s)}, D != 0')
    print('  controls (inseparable):')
    ctrl = [
        (3, y**2 - t, x**2, 'f = x^2 (not separable)'),
        (3, y**2 - t, x**3 - y, 'p=3, f = x^3 - alpha (irreducible, inseparable)'),
        (2, y**2 + t, x + y, 'p=2, P = y^2 - t (inseparable), f = x - alpha'),
        (2, y**2 + t, x**2 + x + y, 'p=2, P = y^2 - t (inseparable), f = x^2+x+alpha'),
    ]
    for p, P, F, name in ctrl:
        N = norm_shift(p, P, F)
        D = disc_s(p, N)
        print(f'  T3 control {name}: D == 0: {D == 0}; N = {N}')
    # finite K: the bad s are exactly the roots of D in K (K perfect)
    print('  finite K = F_p, P = y^2 - c irreducible: bad s by a direct squarefree test')
    for p, c, F, name in [(3, 2, x**2 - y, 'F_3, P=y^2-2, f=x^2-alpha'),
                          (5, 2, x**2 - y, 'F_5, P=y^2-2, f=x^2-alpha'),
                          (5, 2, x**2 - 2, 'F_5, P=y^2-2, f=x^2-2'),
                          (7, 3, x**2 - x - y, 'F_7, P=y^2-3, f=x^2-x-alpha'),
                          (5, 2, x**2, 'F_5, P=y^2-2, f=x^2 (control)')]:
        P = y**2 - c
        N = norm_shift(p, P, F)
        D = disc_s(p, N)
        bad_direct, bad_disc = [], []
        for s0 in range(p):
            Ns = sp.Poly(N.subs(s, s0), x, modulus=p)
            g = sp.gcd(Ns, Ns.diff(x))
            if g.degree() > 0:
                bad_direct.append(s0)
            if sp.Poly(D, s, modulus=p).eval(s0) % p == 0 if D != 0 else True:
                bad_disc.append(s0)
        assert bad_direct == bad_disc, (name, bad_direct, bad_disc)
        print(f'  T3 {name}: non-squarefree for s in {bad_direct} (= roots of D)')


if __name__ == '__main__':
    import sys
    which = sys.argv[1:] or ['1', '2', '3']
    if '1' in which:
        t1()
    if '2' in which:
        t2()
    if '3' in which:
        t3()
