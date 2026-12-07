"""Checks for the revision after the pre-review: concrete instances for the README Checks,
the rank formula in characteristic p, continued fractions in Mathlib's indexing."""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

def say(*a):
    print(' '.join(str(t) for t in a))

# ---------------------------------------------------------------- Layer 2
say('== Layer 2')
for l in [[-2, 0, 3, -1], [1, 0, -2], [0, 0], [0, 5, 0]]:
    say('list', l, 'Var', var(l), 'first', first_sign(l), 'last', last_sign(l))
for f in [x**3 - x, x**2 + 1, x**4 - 3 * x**2 + x, sp.Integer(0), sp.Integer(5)]:
    cs = coeffs_low_to_high(f)
    ntd = 0 if f == 0 else next(i for i, c in enumerate(cs) if c != 0)
    say('reflection f =', f, ': Var f', var_poly(f), 'Var f(-x)', var_poly(sp.expand(f.subs(x, -x))),
        'ord0', ntd, 'deg', nat_degree(f))
for f in [sp.expand(x * (x - 1)**2 * (x + 2)), sp.expand((x - 1) * (x - 2) * (x - 3)),
          sp.expand((x - 1) * (x**2 + 1))]:
    say('split? f =', f, 'coeffs', coeffs_low_to_high(f), 'Var', var_poly(f), 'positive roots',
        count_roots(f, lambda r: r > 0), 'real roots', len(real_roots_mult(f)))
for f in [x**3 - 3 * x + 1, x**3 - x - 1, x**2 - x + 1, x**4 - x**3 - x + 1, -x**3 + 2 * x**2]:
    cs = coeffs_low_to_high(f)
    low = next(c for c in cs if c != 0)
    say('descartes f =', f, 'Var', var_poly(f), 'pos roots (mult)', count_roots(f, lambda r: r > 0),
        'sign lowest', sign(low), 'sign leading', sign(cs[-1]))

# ---------------------------------------------------------------- Layer 3
say('== Layer 3')
for f in [x**3 - 2 * x + 1, x**2 - x + 1, sp.Integer(7), sp.Integer(0)]:
    D = fourier_sequence(f)
    say('Der f for f =', f, ':', D, 'Var at 0', var_at(D, 0), 'Var f', var_poly(f), 'at +oo', var_at_top(D),
        'at -oo', var_at_bot(D), 'deg', nat_degree(f))
for f, c in [(sp.expand((x - 1)**2 * (x + 1)), 1), (x**2 + 1, 0), (sp.expand((x - 1)**3), 1),
             (x**3 - 3 * x, 1), (sp.Integer(0), 0)]:
    D = fourier_sequence(f)
    say('one-sided f =', f, 'c =', c, ': values', [q.subs(x, c) for q in D], 'left', var_left(D, c), 'at',
        var_at(D, c), 'right', var_right(D, c))
for f, a, b in [(sp.expand((x - 1)**2 * (x + 2)), 0, 1), (sp.expand((x - 1)**2 * (x + 2)), -3, 1),
                (x**2 - x + 1, 0, 1), (x**3 - 3 * x + 1, 0, 2), (x**3 - 3 * x + 1, 1, 1),
                (x**2 - 2, 0, 2), (sp.expand((x - 1) * (x - 2) * (x + 3)), 0, 2), (x**2 + 1, -1, 1)]:
    D = fourier_sequence(f)
    say('BF f =', f, '(a,b] =', (a, b), ': Var a', var_at(D, a), 'Var b', var_at(D, b), 'roots in (a,b]',
        count_roots(f, lambda r: a < r and r <= b))
for f, a in [(x**3 - 3 * x + 1, 1), (x**3 - 3 * x + 1, -2), (sp.expand((x - 1) * (x**2 + 1)), 0),
             (sp.expand((x - 1) * (x - 2) * (x + 3)), 0)]:
    D = fourier_sequence(f)
    say('BF half-lines f =', f, 'a =', a, ': Var a', var_at(D, a), 'roots > a',
        count_roots(f, lambda r: r > a), '; Var -oo', var_at_bot(D), 'roots <= a',
        count_roots(f, lambda r: r <= a))

# ---------------------------------------------------------------- Layer 4
say('== Layer 4')
def mult_matrix(f, h):
    F = sp.Poly(f, x); n = F.degree(); M = sp.zeros(n, n)
    for k in range(n):
        r = sp.Poly(sp.expand(h * x**k), x, domain=F.domain).rem(F)
        cs = list(reversed(r.all_coeffs())) + [0] * n
        for i in range(n):
            M[i, k] = cs[i]
    return M
def hermite(f, g):
    n = sp.Poly(f, x).degree()
    return sp.Matrix(n, n, lambda j, k: mult_matrix(f, sp.expand(g * x**(j + k))).trace())
def inertia(M):
    n = M.shape[0]
    if n == 0:
        return 0, 0
    t = sp.symbols('t')
    cs = list(reversed(sp.Poly(M.charpoly(t).as_expr(), t).all_coeffs()))
    return var(cs), var([c * (-1)**i for i, c in enumerate(cs)])
def horner(f):
    n = nat_degree(f); cs = coeffs_low_to_high(f) + [0] * (2 * n + 2)
    return sp.Matrix(n, n, lambda i, a: cs[i + a + 1])
def bezout(f, g, d):
    fc = coeffs_low_to_high(f) + [0] * (2 * d + 2); gc = coeffs_low_to_high(g) + [0] * (2 * d + 2)
    return sp.Matrix(d, d, lambda i, j: sum(fc[i + j + 1 - k] * gc[k] - fc[k] * gc[i + j + 1 - k]
                                            for k in range(min(i, j) + 1)))
for f, g in [(x**2 - 2, x), (x**2 + 1, sp.Integer(1)), (sp.expand((x - 1)**2), sp.Integer(1)),
             (x**3 - x, sp.Integer(1)), (x**3 - x, x), (2 * x**2 - 3 * x + 1, x**2 + 1)]:
    H = hermite(f, g)
    R = sp.roots(sp.Poly(f, x))
    ps = [sp.simplify(sum(m * g.subs(x, a) * a**k for a, m in R.items())) for k in range(2 * H.shape[0] - 1)]
    say('Her f =', f, 'g =', g, ':', H.tolist(), 'power sums', ps, 'rank', H.rank(), 'inertia', inertia(H))
for f in [2 * x**3 - x + 5, x**2 - 1, 3 * x + 4, sp.expand((x - 1)**2 * (x + 3)), x**3,
          sp.Integer(5), 2 * x**2 - 3 * x + 1]:
    Hm = horner(f)
    say('horner f =', f, ':', Hm.tolist(), 'det', Hm.det() if Hm.shape[0] else 1, 'lc^n', lc(f)**nat_degree(f))
for f, g in [(sp.expand((x - 1)**2 * (x + 3)), sp.Integer(1)), (2 * x**2 - 3 * x + 1, x**2 + 1),
             (x**2 - 1, x**2), (3 * x + 4, x), (x**2 - 2, x)]:
    n = nat_degree(f)
    r = sp.rem(sp.expand(sp.diff(f, x) * g), f, x)
    B = bezout(f, r, n); Hm = horner(f); He = hermite(f, g)
    say('congruence f =', f, 'g =', g, ': f\'g % f =', r, 'Bez', B.tolist(), 'H Her H', (Hm * He * Hm).tolist(),
        'equal', B == Hm * He * Hm, '; Bez(f, f\'g) without reduction',
        bezout(f, sp.expand(sp.diff(f, x) * g), n).tolist())
f = 2 * x**3 - x + 5; g = 3 * x**2 + x - 7
X, Y = sp.symbols('X Y')
quo = sp.cancel((f.subs(x, X) * g.subs(x, Y) - f.subs(x, Y) * g.subs(x, X)) / (X - Y))
P = sp.Poly(quo, X, Y)
say('bezout copy: coefficient matrix of (f(X)g(Y)-f(Y)g(X))/(X-Y):',
    [[P.coeff_monomial(X**i * Y**j) for j in range(3)] for i in range(3)], 'bezout:', bezout(f, g, 3).tolist())

# rank formula in characteristic p, exhaustive in small degree
say('== rank in characteristic p')
def padd(a, b, p):
    n = max(len(a), len(b)); a = a + [0] * (n - len(a)); b = b + [0] * (n - len(b))
    return [(u + v) % p for u, v in zip(a, b)]
def pmul(a, b, p):
    r = [0] * (len(a) + len(b) - 1) if a and b else []
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            r[i + j] = (r[i + j] + u * v) % p
    return r
def prem(a, f, p):
    """Remainder modulo the monic f (low to high)."""
    a = a[:]; n = len(f) - 1
    for i in range(len(a) - 1, n - 1, -1):
        c = a[i] % p
        if c:
            for j in range(n + 1):
                a[i - n + j] = (a[i - n + j] - c * f[j]) % p
    return [(c % p) for c in a[:n]] + [0] * max(0, n - len(a))
def hermite_p(f, g, p):
    n = len(f) - 1
    def tr(h):
        t = 0
        for i in range(n):
            r = prem(pmul(h, [0] * i + [1], p), f, p)
            t += r[i]
        return t % p
    return [[tr(pmul(g, [0] * (j + k) + [1], p)) for k in range(n)] for j in range(n)]
def rank_p(M, p):
    M = [r[:] for r in M]; rk = 0; n = len(M)
    for c in range(n):
        piv = next((i for i in range(rk, n) if M[i][c] % p), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], -1, p)
        M[rk] = [(v * inv) % p for v in M[rk]]
        for i in range(n):
            if i != rk and M[i][c] % p:
                c0 = M[i][c]
                M[i] = [(v - c0 * w) % p for v, w in zip(M[i], M[rk])]
        rk += 1
    return rk
def root_counts(f, g, p):
    """(# distinct roots a of f in the closure with g(a) != 0,
        the same restricted to multiplicities not divisible by p)."""
    F = sp.Poly(list(reversed(f)), x, modulus=p)
    G = sp.Poly(list(reversed(g)), x, modulus=p) if any(g) else None
    allc = goodc = 0
    for q, m in F.factor_list()[1]:
        nz = G is not None and not G.rem(q).is_zero
        if nz:
            allc += q.degree()
            if m % p:
                goodc += q.degree()
    return allc, goodc
for p in [2, 3, 5, 7]:
    for n in range(1, 6 if p <= 3 else 5 if p == 5 else 4):
        tot = bad = badsharp = 0; firstbad = None
        gs = list(itertools.product(range(p), repeat=min(n + 1, 3))) if p <= 5 else \
            [(1,), (0, 1), (1, 1), (2, 0, 1), (3, 1, 1), (0, 0, 1)]
        fl = list(itertools.product(range(p), repeat=n))
        if len(fl) > 700:
            fl = fl[::max(1, len(fl) // 700)]
        for low in fl:
            f = list(low) + [1]
            for g in gs:
                g = list(g)
                H = hermite_p(f, g, p); rk = rank_p(H, p)
                allc, goodc = root_counts(f, g, p)
                tot += 1
                if rk != goodc:
                    badsharp += 1
                if rk != allc:
                    bad += 1
                    if firstbad is None:
                        firstbad = (f, g, rk, allc)
        say('p =', p, 'deg f =', n, ('(deg < p)' if n < p else '(deg >= p)'), ': cases', tot,
            'rank != #roots with g != 0:', bad, '; rank != #roots with p not dividing mult:', badsharp,
            '; first failure (f low->high, g, rank, count):', firstbad)
for p, f, g in [(3, [0, 1, 1], [1]), (3, [0, 2, 0, 1], [1]), (2, [0, 0, 1], [1]), (3, [0, 0, 0, 1], [1]),
                (5, [0, 0, 1, 1], [1]), (5, [0, 0, 1, 1], [0, 1]), (5, [4, 2, 1, 1], [1, 1]),
                (3, [1, 1, 0, 1, 1], [1]), (3, [0, 0, 0, 1, 1], [1]), (7, [0, 0, 0, 1, 6], [1])]:
    H = hermite_p(f, g, p)
    say('char', p, 'f', f, 'g', g, 'Her', H, 'rank', rank_p(H, p), 'roots (g != 0, sharp)', root_counts(f, g, p),
        'factors', sp.Poly(list(reversed(f)), x, modulus=p).factor_list()[1])

# ---------------------------------------------------------------- Layer 5
say('== Layer 5')
def bern(n, a, b, i):
    return sp.binomial(n, i) * (x - a)**i * (b - x)**(n - i) / (b - a)**n
def coeffs_y(q):
    Pq = sp.Poly(q, y)
    return list(reversed(Pq.all_coeffs())) if not Pq.is_zero else [0]
for a, b, c in [(1, 3, [2, -1, -3, 4]), (3, 1, [2, -1, -3, 4]), (Q(-1, 2), 2, [1, 0, -2, 0, 5]),
                (0, 1, [4, -6, 7, 10]), (2, 5, [0, 0, 3])]:
    n = len(c) - 1
    f = sp.expand(sum(ci * bern(n, a, b, i) for i, ci in enumerate(c)))
    say('Bernstein [a,b] =', (a, b), 'coefficients', c, ': f =', f, 'natDegree', nat_degree(f), '(n =', n, ')',
        'transform', coeffs_y(mobius(f, b, a, 1, 1)), 'V', interval_var(f, a, b), 'Var c', var(c))
for f, a, b in [(sp.expand((x - 1) * (x - 2)**2 * (x - 5)), 0, 3), (sp.expand((x - 1) * (x - 2)**2 * (x - 5)), 1, 2),
                (x**2 - 2, 0, 2), (x**2 + 1, -2, 2), (sp.expand(x * (x - 1)), 0, 1), (x**2 - 2, 1, 1),
                (x - 1, 1, 1), (sp.Integer(0), 0, 1), (x**3 - 3 * x + 1, 0, 2), (x**3 - 3 * x + 1, 2, 0)]:
    T = mobius(f, b, a, 1, 1)
    pos = sum(m for r, m in sp.roots(sp.Poly(T, y)).items() if r.is_real and r > 0) if T != 0 else 0
    posreal = len([r for r in sp.real_roots(sp.Poly(T, y)) if r > 0]) if T != 0 and sp.Poly(T, y).degree() > 0 else 0
    say('interval f =', f, '[a,b] =', (a, b), ': transform', coeffs_y(T), 'V', interval_var(f, a, b),
        'positive roots of transform', posreal, 'roots in (a,b)', count_roots(f, lambda r: a < r and r < b))
say('x^2-2 with (2,0,1,1):', mobius(x**2 - 2, 2, 0, 1, 1), 'value at 3:', mobius(x**2 - 2, 2, 0, 1, 1).subs(y, 3))

# ---------------------------------------------------------------- Layer 6
say('== Layer 6')
def is_normal(p):
    cs = coeffs_low_to_high(p)
    if p == 0 or cs[-1] <= 0 or any(c < 0 for c in cs): return False
    if any(cs[k] * cs[k + 2] > cs[k + 1]**2 for k in range(len(cs) - 2)): return False
    nz = [i for i, c in enumerate(cs) if c != 0]
    return all(cs[j] != 0 for j in range(nz[0], nz[-1] + 1))
A = sp.expand((x + 2) * (x**2 + x + 1))
say('A = (X+2)(X^2+X+1) =', A, 'normal', is_normal(A), '; (X-1)A =', sp.expand((x - 1) * A), 'Var',
    var_poly(sp.expand((x - 1) * A)))
A2 = sp.expand(x * (x + 1)**2)
say('A = X(X+1)^2 =', A2, 'normal', is_normal(A2), '; (X-3)A coefficients', coeffs_low_to_high(sp.expand((x - 3) * A2)),
    'Var', var_poly(sp.expand((x - 3) * A2)))
say('(X-1/2)(X^2-X+1) =', sp.expand((x - Q(1, 2)) * (x**2 - x + 1)), 'Var', var_poly(sp.expand((x - Q(1, 2)) * (x**2 - x + 1))))
say('X^2-X+1 normal', is_normal(x**2 - x + 1), '; X^2+X+2 normal', is_normal(x**2 + x + 2),
    '; X^2+1', is_normal(x**2 + 1), '; X-1', is_normal(x - 1), '; X', is_normal(x), '; X+2', is_normal(x + 2),
    '; X^2+X+1', is_normal(x**2 + x + 1), '; 0', is_normal(sp.Integer(0)), '; 3', is_normal(sp.Integer(3)))
T = sp.expand((x + 1) * (x**2 + 2 * x + 2))
say('all roots re <= 0: (X+1)(X^2+2X+2) =', T, 'Var', var_poly(T), '; -(X^2+1) Var', var_poly(-(x**2) - 1))
T = sp.expand((x - 2) * (x + 1) * (x**2 + x + 1))
say('one root outside B: (X-2)(X+1)(X^2+X+1) =', T, 'Var', var_poly(T))
T = sp.expand(-3 * (x - 2) * (x + 1))
say('  non-monic: -3(X-2)(X+1) =', T, 'Var', var_poly(T))
def in_diam(z, a, b):
    return bool((sp.re(z) - Q(a + b) / 2)**2 + sp.im(z)**2 <= (Q(b - a) / 2)**2)
def in_circ(z, a, b):
    s3 = sp.sqrt(3)
    c1 = (sp.re(z) - Q(a + b) / 2)**2 + (sp.im(z) - (b - a) / (2 * s3))**2 <= Q(b - a)**2 / 3
    c2 = (sp.re(z) - Q(a + b) / 2)**2 + (sp.im(z) + (b - a) / (2 * s3))**2 <= Q(b - a)**2 / 3
    return bool(c1) or bool(c2)
for z in [Q(1, 2) + Q(4, 5) * sp.I, Q(1, 2) + Q(1, 2) * sp.I, sp.Integer(0), sp.Integer(1), Q(1, 2) + sp.sqrt(3) / 2 * sp.I,
          Q(1, 2) - sp.sqrt(3) / 2 * sp.I, Q(1, 2) + sp.I, sp.Integer(2), Q(-1, 10)]:
    say('z =', z, ': in diameterDisc 0 1', in_diam(z, 0, 1), '; in circumscribedDiscs 0 1', in_circ(z, 0, 1),
        '; in circumscribedDiscs 1 0', in_circ(z, 1, 0))
say('(4/5 - 1/(2 sqrt 3))^2 =', sp.N((Q(4, 5) - 1 / (2 * sp.sqrt(3)))**2, 6), ' (3/2... apex) (sqrt3/2 - 1/(2 sqrt 3))^2 =',
    sp.simplify((sp.sqrt(3) / 2 - 1 / (2 * sp.sqrt(3)))**2))
for f, a, b in [(x**2 - 4, -1, 1), (x**2 - 4, 1, -1), (sp.expand((x - Q(1, 2)) * (x**2 + 100)), 0, 1),
                (sp.expand((x - Q(1, 2)) * (x**2 + 100)), 1, 0), (x**2 + 1, -2, 2), (x - 1, 0, 1),
                (sp.expand((x - Q(1, 2))**2), 0, 1), (x**2 + 1, -1, 1), (sp.expand((x - Q(1, 2)) * (x**2 - x + 1)), 0, 1),
                (x**2 - 4, 3, 3), (x**2 - 4, 2, 2)]:
    rts = sp.Poly(f, x).all_roots()
    say('three circles f =', f, '[a,b] =', (a, b), ': roots in diameter disc', sum(in_diam(r, a, b) for r in set(rts)),
        ', in circumscribed discs', sum(in_circ(r, a, b) for r in set(rts)), ', V =', interval_var(f, a, b))
def minsep2(f):
    rts = list(set(sp.Poly(f, x).all_roots()))
    return min(sp.N(abs(u - v)**2, 30) for u in rts for v in rts if u != v) if len(rts) > 1 else sp.oo
for f, a, b in [(x**2 - 2, 1, 2), (x**2 - 2, 0, 1), (sp.expand(x * (x - 3)), 0, 1), (sp.expand(x * (x - 3)), -1, 0),
                (sp.expand(x * (x - 3)), 2, 3), (sp.expand(x * (x - 1)), Q(-1, 2), Q(3, 2)), (x**2 + 9, -1, 1),
                (sp.expand(x * (x - 3)), 0, 0), (sp.expand(x * (x - 3)), 0, Q(3, 2)), (sp.expand(x * (x - 3)), 1, 0)]:
    say('separated f =', f, '[a,b] =', (a, b), ': 4(b-a)^2 =', 4 * Q(b - a)**2, 'min dist^2', minsep2(f),
        'V', interval_var(f, a, b), 'roots in (a,b)', count_roots(f, lambda r: a < r and r < b))
def bisect_N(f, a, b, maxN=12):
    for N in range(maxN + 1):
        h = Q(b - a) / 2**N
        if all(interval_var(f, a + k * h, a + (k + 1) * h) <= 1 for k in range(2**N)):
            return N
    return None
say('bisection (x-1/3)(x-2/5)(x^2+1) on [0,1]:', bisect_N(sp.expand((x - Q(1, 3)) * (x - Q(2, 5)) * (x**2 + 1)), 0, 1),
    '; on [1,0]:', bisect_N(sp.expand((x - Q(1, 3)) * (x - Q(2, 5)) * (x**2 + 1)), 1, 0),
    '; x^3-2x-5 on [-4,4]:', bisect_N(x**3 - 2 * x - 5, -4, 4))

# ---------------------------------------------------------------- Layer 7
say('== Layer 7 (Mathlib indexing: nums 0 = h, dens 0 = 1, nums 1 = b0 h + 1, dens 1 = b0)')
def conts(h, bs, m):
    """Mathlib GenContFract.conts for the simple continued fraction with head h and partial
    denominators bs (a finite list: terminated after len(bs)); returns (nums m, dens m)."""
    pp, p = (1, 0), (h, 1)
    for k in range(m):
        if k < len(bs):
            pp, p = p, (bs[k] * p[0] + pp[0], bs[k] * p[1] + pp[1])
    return p
def vincent_vars(f, h, bs, M):
    res = []
    for m in range(M):
        (pn, qn), (pn1, qn1) = conts(h, bs, m), conts(h, bs, m + 1)
        res.append(var_y(mobius(f, pn1, pn, qn1, qn)))
    return res
def between(f, h, bs, M):
    res = []
    for m in range(M):
        (pn, qn), (pn1, qn1) = conts(h, bs, m), conts(h, bs, m + 1)
        u, v = Q(pn) / qn, Q(pn1) / qn1
        res.append(count_roots(f, lambda r: min(u, v) < r and r < max(u, v)))
    return res
say('[1;1,1,...] nums', [conts(1, [1] * 10, m)[0] for m in range(6)], 'dens', [conts(1, [1] * 10, m)[1] for m in range(6)])
say('[1;2,2,...] nums', [conts(1, [2] * 10, m)[0] for m in range(5)], 'dens', [conts(1, [2] * 10, m)[1] for m in range(5)])
say('determinant nums n dens (n+1) - dens n nums (n+1), [1;2,2,..], n=0..5:',
    [conts(1, [2] * 10, n)[0] * conts(1, [2] * 10, n + 1)[1] - conts(1, [2] * 10, n)[1] * conts(1, [2] * 10, n + 1)[0]
     for n in range(6)])
say('x^2-x-1, [1;1,...]:', vincent_vars(x**2 - x - 1, 1, [1] * 14, 10))
say('x^2-2x-1, [2;2,...]:', vincent_vars(x**2 - 2 * x - 1, 2, [2] * 14, 10))
say('x^3-2, [1;3,1,5,1,1,4,1,1,8,1,14]:', vincent_vars(x**3 - 2, 1, [3, 1, 5, 1, 1, 4, 1, 1, 8, 1, 14], 10))
say('(x^2-x-1)^2, [1;1,...]:', vincent_vars(sp.expand((x**2 - x - 1)**2), 1, [1] * 16, 12))
f4 = sp.expand((x - Q(3, 2)) * (x - Q(8, 5)) * (x**2 - x - 1))
say('(x-3/2)(x-8/5)(x^2-x-1), [1;1,...]: Var', vincent_vars(f4, 1, [1] * 16, 10), 'roots between convs m, m+1:',
    between(f4, 1, [1] * 16, 10))
say('non-integer partial denominators 3/2: x^2-2, head 1, b = 3/2:', vincent_vars(x**2 - 2, 1, [Q(3, 2)] * 14, 10),
    'convs', [Q(conts(1, [Q(3, 2)] * 14, m)[0]) / conts(1, [Q(3, 2)] * 14, m)[1] for m in range(6)])
say('  (x-1)(x-2)(x-3), head -1/2, b = 5/4:', vincent_vars(sp.expand((x - 1) * (x - 2) * (x - 3)), Q(-1, 2), [Q(5, 4)] * 14, 10),
    between(sp.expand((x - 1) * (x - 2) * (x - 3)), Q(-1, 2), [Q(5, 4)] * 14, 10))
say('terminated [1;2] (= 3/2): x^2-2:', vincent_vars(x**2 - 2, 1, [2], 6), '; x - 3/2 (root at the value):',
    vincent_vars(2 * x - 3, 1, [2], 6), '; (x-1)(x-3/2)(x-2):', vincent_vars(sp.expand((x - 1) * (2 * x - 3) * (x - 2)), 1, [2], 6))
say('head only (no partial denominators), head 0: x^2-2:', vincent_vars(x**2 - 2, 0, [], 4))
bs = [Q(1, 2**(k + 1)) for k in range(16)]
cv = [Q(conts(0, bs, m)[0]) / conts(0, bs, m)[1] if conts(0, bs, m)[1] != 0 else None for m in range(12)]
say('negative control: partial denominators 2^-(k+1), head 0: convs', [sp.N(c, 6) if c is not None else None for c in cv])
fneg = sp.expand((x - 1) * (x - Q(3, 2)))
say('  f = (x-1)(x-3/2): Var', vincent_vars(fneg, 0, bs, 12), 'roots between', between(fneg, 0, bs, 12))
bs0 = [1, 0, 1, 1, 1, 1]
say('partial denominator 0: [1;1,0,1,1,..] dens', [conts(1, bs0, m)[1] for m in range(6)])
