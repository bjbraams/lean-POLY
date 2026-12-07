"""Layer 4: Hermite's matrix, rank, inertia, signature, PSD/PD criteria, the Bezout congruence."""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

random.seed(11)
out = []
def say(*a):
    out.append(' '.join(str(t) for t in a))

def mult_matrix(f, h, field=None):
    """Matrix of multiplication by h on K[x]/(f) in the basis 1, x, ..., x^(n-1)."""
    F = sp.Poly(f, x, domain=field) if field else sp.Poly(f, x)
    n = F.degree()
    M = sp.zeros(n, n)
    for k in range(n):
        r = sp.Poly(sp.expand(h * x**k), x, domain=F.domain).rem(F)
        cs = list(reversed(r.all_coeffs())) + [0] * n
        for i in range(n):
            M[i, k] = cs[i]
    return M

def hermite(f, g, field=None):
    n = sp.Poly(f, x).degree()
    return sp.Matrix(n, n, lambda j, k: mult_matrix(f, sp.expand(g * x**(j + k)), field).trace())

def inertia(M):
    """(sigPos, sigNeg) of a real symmetric matrix: Descartes is exact for the real-rooted charpoly."""
    n = M.shape[0]
    if n == 0:
        return 0, 0
    t = sp.symbols('t')
    cp = sp.Poly(M.charpoly(t).as_expr(), t)
    cs = list(reversed(cp.all_coeffs()))
    pos = var(cs)
    neg = var([c * (-1)**i for i, c in enumerate(cs)])
    return pos, neg

def taq(f, g):
    rts = set(real_roots_mult(f))
    return sum(sign(sp.nsimplify(g.subs(x, r)) if False else sp.sign(sp.N(g.subs(x, r), 50))) for r in rts)

def distinct_complex_roots(f):
    return sp.roots(sp.Poly(f, x), multiple=False)

bad_entry = bad_rank = bad_sig = bad_inertia = 0
for trial in range(120):
    rts_r = [random.choice([-2, -1, 0, Q(1, 2), 1, 3]) for _ in range(random.randint(0, 3))]
    pairs = [(random.choice([-1, 0, 1]), random.choice([1, 2])) for _ in range(random.randint(0, 2))]
    f = sp.prod([x - r for r in rts_r]) * sp.prod([(x - a)**2 + b**2 for a, b in pairs])
    f = sp.expand(random.choice([1, -2, 3]) * f)
    if nat_degree(f) == 0:
        continue
    g = sp.expand(sum(random.randint(-2, 2) * x**i for i in range(random.randint(0, 3))))
    H = hermite(f, g)
    # entries as root sums
    R = sp.roots(sp.Poly(f, x))
    for j in range(H.shape[0]):
        for k in range(H.shape[0]):
            s = sum(m * g.subs(x, a) * a**(j + k) for a, m in R.items())
            if sp.simplify(sp.expand(s) - H[j, k]) != 0:
                bad_entry += 1
    rank = H.rank()
    nz = sum(1 for a in R if sp.simplify(g.subs(x, a)) != 0)
    if rank != nz: bad_rank += 1
    p, q = inertia(H)
    real_distinct = set(r for r in rts_r)
    cpos = sum(1 for r in real_distinct if g.subs(x, r) > 0)
    cneg = sum(1 for r in real_distinct if g.subs(x, r) < 0)
    cim = sum(1 for (a, b) in set(pairs) if sp.simplify(g.subs(x, a + sp.I * b)) != 0)
    if (p, q) != (cpos + cim, cneg + cim): bad_inertia += 1
    if p - q != cpos - cneg: bad_sig += 1
say('Hermite over Q (120 random f with known roots, random g): entry failures', bad_entry,
    '; rank failures', bad_rank, '; inertia failures', bad_inertia, '; signature = TaQ failures', bad_sig)

f = (x - 1) * (x + 2) * (x**2 + 1)
for g in [sp.Integer(1), x, x - 1]:
    H = hermite(f, g); p, q = inertia(H)
    say('  f=(x-1)(x+2)(x^2+1), g =', g, ': rank', H.rank(), 'sigPos', p, 'sigNeg', q)
f = x**2 + 1
say('  Her(x^2+1, 1) =', hermite(f, 1).tolist(), 'inertia', inertia(hermite(f, 1)))
f = (x - 1)**2
say('  Her((x-1)^2, 1) =', hermite(f, 1).tolist(), 'inertia', inertia(hermite(f, 1)), 'rank', hermite(f, 1).rank())
f = x**3 - x
say('  Her(x^3-x, 1) =', hermite(f, 1).tolist(), 'inertia', inertia(hermite(f, 1)))
f = x**2 * (x - 1)
say('  Her(x^2(x-1), 1) =', hermite(f, 1).tolist(), 'inertia', inertia(hermite(f, 1)), 'rank', hermite(f, 1).rank())
f = x**4 + 1
H = hermite(f, 1)
say('  BCR Rem 6.2.9: x^4+1, leading principal minors', [H[:k, :k].det() for k in range(1, 5)], 'inertia', inertia(H))
# PSD iff real-rooted, PD iff n distinct real roots
bad_psd = bad_pd = 0
for _ in range(80):
    rts_r = [random.choice([-2, -1, 0, 1, 3]) for _ in range(random.randint(0, 3))]
    pairs = [(random.choice([-1, 0, 1]), random.choice([1, 2])) for _ in range(random.randint(0, 1))]
    f = sp.expand(sp.prod([x - r for r in rts_r]) * sp.prod([(x - a)**2 + b**2 for a, b in pairs]))
    n = nat_degree(f)
    if n == 0: continue
    H = hermite(f, 1); p, q = inertia(H)
    psd = (q == 0)
    pd = (p == n)
    realrooted = (len(pairs) == 0)
    if psd != realrooted: bad_psd += 1
    if pd != (realrooted and len(set(rts_r)) == n): bad_pd += 1
say('PSD <-> all roots real failures', bad_psd, '; PD <-> n distinct real roots failures', bad_pd)

# Characteristic p: the rank formula needs ringChar = 0 or n < ringChar
GF2 = sp.GF(2); GF3 = sp.GF(3)
H2 = hermite(x**2, 1, GF2)
say('Char 2, f = x^2, g = 1: Her =', H2.applyfunc(lambda e: e % 2).tolist(), '(rank 0, one distinct root) -> negative control')
H3 = hermite(x**2 + x, 1, GF3)
say('Char 3, f = x^2+x (n=2<3): Her mod 3 =', H3.applyfunc(lambda e: e % 3).tolist(), 'det mod 3 =', H3.det() % 3,
    '(rank 2 = two distinct roots 0, -1)')
from sympy.polys.matrices import DomainMatrix
def rank_mod(H, p):
    F = sp.GF(p)
    return DomainMatrix([[F(int(e)) for e in row] for row in H.tolist()], H.shape, F).rank()
H3b = hermite(x**3 - x, 1, GF3)
say('Char 3, f = x^3-x (n = 3 = p, simple roots 0, 1, 2): rank over GF(3)', rank_mod(H3b, 3), '= 3 distinct roots')
H3c = hermite(x**3, 1, GF3)
say('Char 3, f = x^3 (multiplicity 3 = p): Her mod 3 =', H3c.applyfunc(lambda e: e % 3).tolist(),
    'rank', rank_mod(H3c, 3), 'vs 1 distinct root -> negative control')
# Bezout congruence: bezout f (f' g % f) n = H * Her(f, g) * H with H[i][a] = f.coeff(i + a + 1)
def bezout(f, g, d):
    F = coeffs_low_to_high(f) + [0] * (2 * d + 2); G = coeffs_low_to_high(g) + [0] * (2 * d + 2)
    return sp.Matrix(d, d, lambda i, j: sum(F[i + j + 1 - k] * G[k] - F[k] * G[i + j + 1 - k]
                                             for k in range(min(i, j) + 1)))
def horner(f):
    n = nat_degree(f); F = coeffs_low_to_high(f) + [0] * (2 * n + 2)
    return sp.Matrix(n, n, lambda i, a: F[i + a + 1])
# HGM convention check: coefficient matrix of (f(X)g(Y)-f(Y)g(X))/(X-Y)
X_, Y_ = sp.symbols('X Y')
f = 2 * x**3 - x + 5; g = 3 * x**2 + x - 7
B = sp.cancel((f.subs(x, X_) * g.subs(x, Y_) - f.subs(x, Y_) * g.subs(x, X_)) / (X_ - Y_))
PB = sp.Poly(B, X_, Y_)
ok = all(PB.coeff_monomial(X_**i * Y_**j) == bezout(f, g, 3)[i, j] for i in range(3) for j in range(3))
say('HGM bezout formula = coefficients of (f(X)g(Y)-f(Y)g(X))/(X-Y):', ok)
bad = 0; tested = 0
for _ in range(60):
    n = random.randint(1, 5)
    f = sp.expand(sum(random.randint(-3, 3) * x**i for i in range(n)) + random.choice([-2, 1, 3]) * x**n)
    g = sp.expand(sum(random.randint(-3, 3) * x**i for i in range(random.randint(0, 6))))
    r = sp.Poly(sp.expand(sp.diff(f, x) * g), x).rem(sp.Poly(f, x)).as_expr()
    lhs = bezout(f, r, n); Hm = horner(f)
    rhs = Hm * hermite(f, g) * Hm
    tested += 1
    if sp.simplify(lhs - rhs) != sp.zeros(n, n): bad += 1
say('bezout f (f\'g % f) n = H * Her(f,g) * H (H Hankel, H[i,a] = coeff_{i+a+1} f): failures', bad, 'of', tested)
f = 2 * x**3 - x + 5
say('  H for f = 2x^3 - x + 5:', horner(f).tolist(), 'det', horner(f).det(), '= (-1)^(n(n-1)/2) lc^n =', (-1)**3 * 2**3)
f = (x - 1)**2 * (x + 3); g = sp.Integer(1)
say('  f=(x-1)^2(x+3), g=1: Her =', hermite(f, g).tolist(), 'Bez(f, f\' % f) =',
    bezout(f, sp.Poly(sp.diff(f, x), x).rem(sp.Poly(f, x)).as_expr(), 3).tolist())
say('  negative control: bezout f (f\'g) n without reduction mod f for f = x^2-1, g = x^2:',
    bezout(x**2 - 1, sp.expand(2 * x * x**2), 2).tolist(), 'vs H Her H =',
    (horner(x**2 - 1) * hermite(x**2 - 1, x**2) * horner(x**2 - 1)).tolist())
print('\n'.join(out))
