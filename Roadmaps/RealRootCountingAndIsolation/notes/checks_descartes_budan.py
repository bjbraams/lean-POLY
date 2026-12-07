"""Layers 1-3: intermediate values, Descartes' rule, Budan-Fourier (exact arithmetic)."""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

random.seed(7)
out = []
def say(*a):
    out.append(' '.join(str(t) for t in a))

# Layer 1: intermediate value property
f = x**2 - 2
say('IVT over Q fails: f=x^2-2, f(0)f(2) =', f.subs(x, 0) * f.subs(x, 2),
    'rational roots:', [r for r in sp.roots(sp.Poly(f, x), filter='Q')])
say('IVT over R: root of x^2-2 in (0,2):', [r for r in real_roots_mult(f) if 0 < r < 2])
g = x**3 - 2
say('odd degree x^3-2: rational roots', sp.roots(sp.Poly(g, x), filter='Q'),
    'real roots', real_roots_mult(g))

# List parity lemma
bad = 0
for _ in range(3000):
    L = [random.choice([-2, -1, 0, 0, 1, 3]) for _ in range(random.randint(0, 7))]
    if (var(L) % 2 == 0) != (first_sign(L) == last_sign(L)):
        bad += 1
say('List parity: Even Var <-> firstSign = lastSign, failures in 3000 lists:', bad)
say('  all-zero list [0,0]: Var', var([0, 0]), 'first', first_sign([0, 0]), 'last', last_sign([0, 0]))

def randpoly(deg, lo=-3, hi=3, zero_ok=True):
    cs = [random.randint(lo, hi) for _ in range(deg + 1)]
    if not zero_ok:
        cs[-1] = cs[-1] or 1
    return sp.expand(sum(c * x**i for i, c in enumerate(cs)))

def trailing(p):
    cs = coeffs_low_to_high(p)
    for i, c in enumerate(cs):
        if c != 0:
            return i, c
    return 0, 0

# Var(f) + Var(f(-x)) + natTrailingDegree f <= natDegree f
bad = 0; tight = 0
for _ in range(800):
    p = randpoly(random.randint(0, 6))
    lhs = var_poly(p) + var_poly(p.subs(x, -x)) + trailing(p)[0]
    if lhs > nat_degree(p): bad += 1
    if lhs == nat_degree(p): tight += 1
say('Var f + Var f(-x) + ord_0 f <= deg f: failures', bad, 'of 800; equality in', tight)
say('  f = 0: lhs', var_poly(sp.Integer(0)) * 2, 'deg 0')

# Descartes parity over R, pos parity criterion, Var=1 case
bad1 = bad2 = bad3 = 0
for _ in range(500):
    p = randpoly(random.randint(1, 6), zero_ok=False)
    if p == 0: continue
    pos = count_roots(p, lambda r: r > 0)
    v = var_poly(p)
    if not (v >= pos and (v - pos) % 2 == 0): bad1 += 1
    i, c = trailing(p)
    if (pos % 2 == 0) != (sign(c) == sign(lc(p))): bad2 += 1
    if v == 1 and pos != 1: bad3 += 1
say('Descartes Var = pos + 2k over R: failures', bad1, '; pos parity <-> sign(trailing)=sign(lc): failures', bad2,
    '; Var=1 => pos=1 failures', bad3)
say('  x^2-x+1: Var', var_poly(x**2 - x + 1), 'pos', count_roots(x**2 - x + 1, lambda r: r > 0))
say('  f=0: Var', var_poly(sp.Integer(0)), 'pos', 0)
say('  negative control over Q: x^2-2 has Var', var_poly(x**2 - 2), 'and no rational root')

# Equality for real-rooted f (all roots real); also with root 0
bad = 0
for _ in range(300):
    rts = [random.choice([-3, -2, -1, 0, Q(1, 2), 1, 2, 5]) for _ in range(random.randint(0, 6))]
    c = random.choice([-2, 1, 3])
    p = sp.expand(c * sp.prod([x - r for r in rts]))
    if var_poly(p) != sum(1 for r in rts if r > 0): bad += 1
say('Var = pos for real-rooted f (roots in Q incl. 0, multiple): failures', bad, 'of 300')
say('  negative control: x^2+1 (not real-rooted) Var', var_poly(x**2 + 1), 'pos 0; x^3 - x^2 + x - 1 = (x-1)(x^2+1): Var',
    var_poly(x**3 - x**2 + x - 1), 'pos', count_roots(x**3 - x**2 + x - 1, lambda r: r > 0))

# Budan-Fourier
def checks_bf(p, a, b):
    F = fourier_sequence(p)
    d = var_at(F, a) - var_at(F, b)
    num = count_roots(p, lambda r: a < r <= b)
    return d, num

bad = 0; badpar = 0; n_eq = 0
for _ in range(400):
    p = randpoly(random.randint(0, 5))
    a = Q(random.randint(-8, 8), random.randint(1, 3)); b = a + Q(random.randint(1, 8), random.randint(1, 3))
    d, num = checks_bf(p, a, b)
    if d < num: bad += 1
    if (d - num) % 2: badpar += 1
say('Budan-Fourier finite: d >= num failures', bad, '; parity failures', badpar, '(400 random, endpoints may be roots)')
p = x**2 - x + 1
say('  BPR Ex 2.37 x^2-x+1 on (0,1]: Var(Der;0,1) =', checks_bf(p, 0, 1)[0], 'num 0')
p = (x - 1)**2 * (x + 2)
say('  (x-1)^2(x+2) on (0,1]: (d, num) =', checks_bf(p, 0, 1), '; on (-3,1]:', checks_bf(p, -3, 1))
say('  f=0 on (0,1]: Fourier seq [0], d =', var_at([sp.Integer(0)], 0) - var_at([sp.Integer(0)], 1))
# infinite endpoints
bad = 0; badbot = 0; badtop = 0; badzero = 0
for _ in range(300):
    p = randpoly(random.randint(0, 6))
    F = fourier_sequence(p)
    if var_at_bot(F) != nat_degree(p): badbot += 1
    if var_at_top(F) != 0: badtop += 1
    if var_at(F, 0) != var_poly(p): badzero += 1
    a = Q(random.randint(-6, 6), 2)
    d = var_at(F, a) - var_at_top(F); num = count_roots(p, lambda r: r > a)
    if d < num or (d - num) % 2: bad += 1
    d = var_at_bot(F) - var_at(F, a); num = count_roots(p, lambda r: r <= a)
    if d < num or (d - num) % 2: bad += 1
say('Fourier sequence: Var at -inf = natDegree failures', badbot, '; Var at +inf = 0 failures', badtop,
    '; Var at 0 = Var(f) failures', badzero)
say('Budan-Fourier on (a,+inf) and (-inf,a]: failures', bad, 'of 600')
say('  whole line: natDegree - #real roots even, e.g. x^4+1:', nat_degree(x**4 + 1) - len(real_roots_mult(x**4 + 1)))

# Lemma 2.36: one-sided variations
badR = badL = 0
for _ in range(300):
    p = randpoly(random.randint(0, 5))
    if random.random() < 0.5:
        c = random.choice([-1, 0, 1, Q(1, 2)])
        p = sp.expand(p * (x - c)**random.randint(1, 3))
    else:
        c = Q(random.randint(-4, 4), random.randint(1, 2))
    F = fourier_sequence(p)
    if var_right(F, c) != var_at(F, c): badR += 1
    mu = 0
    if p != 0:
        mu = sp.Poly(p, x).as_expr() and sp.roots(sp.Poly(p, x)).get(c, 0)
    dl = var_left(F, c) - var_at(F, c) - mu
    if dl < 0 or dl % 2: badL += 1
say('Lemma 2.36: Var_right = Var_at failures', badR, '; Var_left - Var_at - mult nonneg even failures', badL)
p = x**2 + 1
F = fourier_sequence(p)
say('  x^2+1 at 0: Var_left', var_left(F, 0), 'Var_at', var_at(F, 0), 'mult 0 (k = 1)')

# Ordered field Q: inequality with rational roots, parity fails
p = x**2 - 2; F = fourier_sequence(p)
say('Over Q: x^2-2 on (0,2]: d =', var_at(F, 0) - var_at(F, 2), ', rational roots in (0,2]: 0 -> parity fails over Q')
# Exact case over Q: all roots rational
bad = 0
for _ in range(200):
    rts = [Q(random.randint(-6, 6), random.randint(1, 2)) for _ in range(random.randint(0, 5))]
    p = sp.expand(random.choice([-1, 2]) * sp.prod([x - r for r in rts]))
    a = Q(random.randint(-6, 6), 2); b = a + Q(random.randint(1, 6), 2)
    d, num = checks_bf(p, a, b)
    if d != num: bad += 1
say('Exact Budan-Fourier when all roots in Q: failures', bad, 'of 200')
say('  negative control: x^2+1 on (-1,1]: d =', checks_bf(x**2 + 1, -1, 1)[0], 'num 0')

print('\n'.join(out))
