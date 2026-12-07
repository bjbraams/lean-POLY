"""Layers 5-7: Moebius transforms, Bernstein coefficients, normal polynomials, three circles,
separated intervals, termination of bisection, Vincent's theorem."""
import os, sys, random, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import mpmath as mp
mp.mp.dps = 60

random.seed(5)
out = []
def say(*a):
    out.append(' '.join(str(t) for t in a))

def coeffs_y(q):
    P = sp.Poly(q, y)
    return list(reversed(P.all_coeffs())) if not P.is_zero else [0]

# BPR Example 10.33: P = -33x^3 + 69x^2 - 30x + 4 has Bernstein coefficients (4, -6, 7, 10) on [0,1]
P = -33 * x**3 + 69 * x**2 - 30 * x + 4
T = mobius(P, 1, 0, 1, 1)
say('BPR Ex 10.33: (1+y)^3 P(y/(1+y)) coefficients', coeffs_y(T), '= C(3,i) * (4,-6,7,10) =',
    [sp.binomial(3, i) * c for i, c in enumerate([4, -6, 7, 10])], '; V_{0,1} =', interval_var(P, 0, 1))
def bern(n, a, b, i):
    return sp.binomial(n, i) * (x - a)**i * (b - x)**(n - i) / (b - a)**n
say('  P = sum b_i Bern_{3,i}(0,1):', sp.expand(sum(c * bern(3, 0, 1, i) for i, c in enumerate([4, -6, 7, 10])) - P) == 0)
say('  Bern_{n,i}(0,1) = Mathlib bernsteinPolynomial n i = C(n,i) x^i (1-x)^(n-i):',
    all(sp.expand(bern(4, 0, 1, i) - sp.binomial(4, i) * x**i * (1 - x)**(4 - i)) == 0 for i in range(5)))
# Bernstein equality on random intervals
bad = 0
for _ in range(200):
    n = random.randint(1, 5)
    a = Q(random.randint(-5, 5), random.randint(1, 3)); b = a + Q(random.randint(1, 5), random.randint(1, 3))
    c = [random.randint(-4, 4) for _ in range(n + 1)]
    if c[-1] == 0 and c[0] == 0: c[0] = 1
    f = sp.expand(sum(ci * bern(n, a, b, i) for i, ci in enumerate(c)))
    if nat_degree(f) != n: continue
    if interval_var(f, a, b) != var(c): bad += 1
say('V_{a,b}(f) = Var(Bernstein coefficients): failures', bad)
# Moebius: positive roots <-> roots in (a,b); interval Descartes bound with parity over R
bad1 = bad2 = 0
for _ in range(200):
    f = sp.expand(sum(random.randint(-3, 3) * x**i for i in range(random.randint(1, 6))))
    if f == 0: continue
    a = Q(random.randint(-4, 4), 2); b = a + Q(random.randint(1, 6), 2)
    Tm = mobius(f, b, a, 1, 1)
    pos = sum(1 for r in (sp.real_roots(sp.Poly(Tm, y)) if sp.Poly(Tm, y).degree() > 0 else []) if r > 0)
    num = count_roots(f, lambda r: a < r < b)
    if pos != num: bad1 += 1
    v = interval_var(f, a, b)
    if v < num or (v - num) % 2: bad2 += 1
say('pos roots of transform = roots in (a,b): failures', bad1, '; V_{a,b} = num + 2k failures', bad2)
say('  over Q: x^2-2 on (0,2): transform', sp.expand(mobius(x**2 - 2, 2, 0, 1, 1)), 'V =', interval_var(x**2 - 2, 0, 2),
    ', no rational root -> parity needs RCF')
say('  eval: (gamma x + delta)^n f((alpha x+beta)/(gamma x+delta)) at x=3, f=x^2-2, (2,0,1,1):',
    mobius(x**2 - 2, 2, 0, 1, 1).subs(y, 3), (3 + 1)**2 * ((Q(6, 4))**2 - 2))

# Normal polynomials (BPR def p. 47)
def is_normal(p):
    cs = coeffs_low_to_high(p)
    if p == 0 or cs[-1] <= 0 or any(c < 0 for c in cs): return False
    if any(cs[k] * cs[k + 2] > cs[k + 1]**2 for k in range(len(cs) - 2)): return False
    nz = [i for i, c in enumerate(cs) if c != 0]
    return all(cs[j] != 0 for j in range(nz[0], nz[-1] + 1))
say('normal: X+2', is_normal(x + 2), ', X', is_normal(x), ', X-1', is_normal(x - 1), ', X^2+1 (internal zero)', is_normal(x**2 + 1),
    ', X^2+X+1 (roots at angle 2pi/3, in B)', is_normal(x**2 + x + 1), ', X^2+X+2 (outside B)', is_normal(x**2 + x + 2))
say('  log-concave but internal zero is excluded: x^3 + 1 normal?', is_normal(x**3 + 1))
bad = 0
for _ in range(300):
    def rn():
        k = random.randint(0, 3)
        fac = sp.Integer(1)
        for _ in range(k):
            if random.random() < 0.5:
                fac *= (x + random.choice([0, 1, 2, Q(1, 2)]))
            else:
                s = -random.choice([1, 2, 3]); t2 = random.choice([0, 1, 3]) * s**2
                fac *= (x**2 - 2 * s * x + s**2 + t2)
        return sp.expand(fac)
    A, B = rn(), rn()
    if not (is_normal(A) and is_normal(B)): continue
    if not is_normal(sp.expand(A * B)): bad += 1
    xp = random.choice([Q(1, 3), 1, 2, 5])
    if var_poly(sp.expand((x - xp) * A)) != 1: bad += 1
say('Lemma 2.43 (product of normal is normal) and Prop 2.44 (Var((x - x0) A) = 1): failures', bad)
say('  Prop 2.44 control: A = x^2 - x + 1 (not normal), (x-1/2)A has Var', var_poly(sp.expand((x - Q(1, 2)) * (x**2 - x + 1))))

# Three circles
def in_diam(z, a, b):
    return (sp.re(z) - (a + b) / 2)**2 + sp.im(z)**2 <= ((b - a) / 2)**2
def in_circ(z, a, b):
    s3 = sp.sqrt(3)
    c1 = (sp.re(z) - (a + b) / 2)**2 + (sp.im(z) - (b - a) / (2 * s3))**2 <= (b - a)**2 / 3
    c2 = (sp.re(z) - (a + b) / 2)**2 + (sp.im(z) + (b - a) / (2 * s3))**2 <= (b - a)**2 / 3
    return bool(c1) or bool(c2)
def croots(f):
    return [sp.nsimplify(r) if False else r for r in sp.Poly(f, x).all_roots()]
f = x**2 - 4
say('three circles: x^2-4 on [-1,1] roots +-2 outside diameter disc: V =', interval_var(f, -1, 1))
f = sp.expand((x - Q(1, 2)) * (x**2 + 100))
say('  (x-1/2)(x^2+100) on [0,1]: roots in C1 u C2:', sum(in_circ(r, 0, 1) for r in sp.Poly(f, x).all_roots()), 'V =', interval_var(f, 0, 1))
say('  negative control (endpoint root, BPR states no endpoint condition): f = x-1 on [0,1], one root in C1 u C2, V =',
    interval_var(x - 1, 0, 1))
say('  negative control (endpoint root a): f = x on [0,1], V =', interval_var(x, 0, 1))
say('  negative control (squarefree): (x-1/2)^2 on [0,1], one root point, V =', interval_var((x - Q(1, 2))**2, 0, 1))
say('  diameter disc boundary: x^2+1 on [-1,1] (roots +-i on the circle), V =', interval_var(x**2 + 1, -1, 1),
    '; x^2 + 1 on [-2, 2] (roots inside), V =', interval_var(x**2 + 1, -2, 2))
# random checks of both parts
bad0 = bad1 = 0; n0 = n1 = 0
for _ in range(300):
    rr = [Q(random.randint(-20, 20), 4) for _ in range(random.randint(0, 3))]
    pr = [(Q(random.randint(-8, 8), 4), Q(random.randint(1, 8), 4)) for _ in range(random.randint(0, 2))]
    f = sp.expand(sp.prod([x - r for r in rr]) * sp.prod([(x - u)**2 + v**2 for u, v in pr]))
    if nat_degree(f) == 0 or sp.degree(sp.gcd(f, sp.diff(f, x)), x) > 0: continue
    a = Q(random.randint(-8, 8), 4); b = a + Q(random.randint(1, 8), 4)
    allr = [r for r in rr] + [u + sp.I * v for u, v in pr] + [u - sp.I * v for u, v in pr]
    V = interval_var(f, a, b)
    if all(not in_diam(z, a, b) for z in allr):
        n0 += 1
        if V != 0: bad0 += 1
    if f.subs(x, a) * f.subs(x, b) != 0 and sum(in_circ(z, a, b) for z in allr) == 1:
        n1 += 1
        if V != 1: bad1 += 1
say('three circles random (squarefree): part 1 failures', bad0, 'of', n0, '; part 2 failures', bad1, 'of', n1)
# separated intervals
bad = 0; nt = 0
for _ in range(300):
    rr = list(set(Q(random.randint(-20, 20), 2) for _ in range(random.randint(1, 3))))
    pr = list(set((Q(random.randint(-6, 6), 2), Q(random.randint(1, 4), 2)) for _ in range(random.randint(0, 1))))
    allr = rr + [u + sp.I * v for u, v in pr] + [u - sp.I * v for u, v in pr]
    f = sp.expand(sp.prod([x - r for r in rr]) * sp.prod([(x - u)**2 + v**2 for u, v in pr]))
    sep2 = min([sp.Abs(z - w)**2 for z in allr for w in allr if z != w] + [10**6])
    a = Q(random.randint(-24, 24), 4)
    h = Q(1, random.randint(1, 16))
    if not (4 * h**2 < sep2): continue
    b = a + h; nt += 1
    V = interval_var(f, a, b); num = count_roots(f, lambda r: a < r < b)
    if not (V <= 1 and V == num): bad += 1
say('separated: 2(b-a) < min distance => V <= 1 and V = #roots in (a,b): failures', bad, 'of', nt)
say('  control: f = x(x-1) on [-1/2, 3/2]: 2(b-a) = 4 > 1 = distance of the roots; V =', interval_var(x * (x - 1), -Q(1, 2), Q(3, 2)),
    'on [-1/2,3/2] with 2 roots inside')

# termination of bisection over Q
def bisect_N(f, a, b, maxN=12):
    for N in range(maxN + 1):
        h = (b - a) / 2**N
        if all(interval_var(f, a + k * h, a + (k + 1) * h) <= 1 for k in range(2**N)):
            return N
    return None
f = sp.expand((x - Q(1, 3)) * (x - Q(2, 5)) * (x**2 + 1))
say('bisection: (x-1/3)(x-2/5)(x^2+1) on [0,1]: first N with all V <= 1 is', bisect_N(f, 0, 1))
f = x**3 - 2 * x - 5
say('  Wallis x^3-2x-5 on [-4,4]: N =', bisect_N(f, -4, 4))

# Vincent
def conv(a, m):
    """(p_{m-1}, q_{m-1}, p_m, q_m) with p_{-1}=1, q_{-1}=0, p_0=a0, q_0=1."""
    pm1, qm1, p, q = 1, 0, a[0], 1
    for k in range(1, m + 1):
        pm1, qm1, p, q = p, q, a[k] * p + pm1, a[k] * q + qm1
    return pm1, qm1, p, q
bad = 0
a = [random.randint(1, 5) for _ in range(30)]
for m in range(0, 25):
    pm1, qm1, p, q = conv(a, m)
    if p * qm1 - pm1 * q != (-1)**(m + 1): bad += 1
say('convergents: p_m q_{m-1} - p_{m-1} q_m = (-1)^(m+1): failures', bad, 'of 25; first convergents of [1;1,1,...]:',
    [conv([1] * 10, m)[2:] for m in range(6)])
def vincent_vars(f, a, M):
    res = []
    for m in range(M):
        pm1, qm1, p, q = conv(a, m)
        res.append(var_y(mobius(f, p, pm1, q, qm1)))
    return res
say('Vincent: f = x^2-x-1, a = [1;1,1,...]: Var of transforms for m = 0..9:', vincent_vars(x**2 - x - 1, [1] * 12, 10))
say('  f = x^2-2x-1 (roots 1 +- sqrt 2), a = [2;2,2,...]:', vincent_vars(x**2 - 2 * x - 1, [2] * 12, 10))
say('  f = x^3-2, a = [1;3,1,5,1,1,4,1,1,8,...] (cube root of 2):', vincent_vars(x**3 - 2, [1, 3, 1, 5, 1, 1, 4, 1, 1, 8, 1, 14], 10))
say('  negative control (not squarefree): f = (x^2-x-1)^2, a = [1;1,1,...]:', vincent_vars(sp.expand((x**2 - x - 1)**2), [1] * 16, 14))
# interval between consecutive convergents contains <= 1 root for large m
f = sp.expand((x - Q(3, 2)) * (x - Q(8, 5)) * (x**2 - x - 1))
rts = real_roots_mult(f)
cnts = []
for m in range(1, 12):
    pm1, qm1, p, q = conv([1] * 14, m)
    lo, hi = sorted([Q(pm1, qm1), Q(p, q)])
    cnts.append(sum(1 for r in rts if lo < r < hi))
say('  f = (x-3/2)(x-8/5)(x^2-x-1), a = [1;1,...]: roots strictly between consecutive convergents, m = 1..11:', cnts)
print('\n'.join(out))

# separated intervals with a root at an endpoint (the statement has no endpoint hypothesis)
out2 = []
bad = 0; nt = 0
for _ in range(200):
    rr = list(set(Q(random.randint(-12, 12), 2) for _ in range(random.randint(1, 3))))
    pr = list(set((Q(random.randint(-6, 6), 2), Q(random.randint(1, 4), 2)) for _ in range(random.randint(0, 1))))
    allr = rr + [u + sp.I * v for u, v in pr] + [u - sp.I * v for u, v in pr]
    f = sp.expand(sp.prod([x - r for r in rr]) * sp.prod([(x - u)**2 + v**2 for u, v in pr]))
    sep2 = min([sp.Abs(z - w)**2 for z in allr for w in allr if z != w] + [10**6])
    h = Q(1, random.randint(1, 8))
    if not (4 * h**2 < sep2): continue
    r0 = random.choice(rr)
    a, b = (r0, r0 + h) if random.random() < 0.5 else (r0 - h, r0)
    nt += 1
    V = interval_var(f, a, b); num = count_roots(f, lambda r: a < r < b)
    if not (V <= 1 and V == num): bad += 1
out2.append('separated, with a root of f at a or b: failures %d of %d' % (bad, nt))
print('\n'.join(out2))

out3 = []
f = (x - Q(1, 2))**2
out3.append('termination control: (x-1/2)^2 on [1/2-h, 1/2+h], h = 1/2^k, k=1..6: V = %s'
            % [interval_var(f, Q(1, 2) - Q(1, 2**k), Q(1, 2) + Q(1, 2**k)) for k in range(1, 7)])
def in_sector(z):
    re, im = sp.re(z), sp.im(z)
    return bool(re <= 0) and bool(im**2 <= 3 * re**2)
out3.append('sector: -1 in B %s, 0 in B %s, i in B %s, -1/2 + (sqrt3/2) i in B %s'
            % (in_sector(-1), in_sector(0), in_sector(sp.I), in_sector(-Q(1, 2) + sp.sqrt(3) / 2 * sp.I)))
a0 = [1, 0, 1, 1, 1]
out3.append('convergents with a_1 = 0, a = [1;0,1,1,1]: (p_m, q_m) for m = -1..4: %s'
            % ([(1, 0)] + [conv(a0, m)[2:] for m in range(0, 5)]))
a2 = [1] + [2] * 6
out3.append('convergents of [1;2,2,...]: %s' % [conv(a2, m)[2:] for m in range(5)])
print('\n'.join(out3))
