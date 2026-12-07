"""Checks for Layer 6 (the Bezoutian): HypergeometricMotives 3.8 `bezout` formula, the
bivariate identity, the determinant at formal degrees, rank, signature = Cauchy index, the
Euclidean step, and the corollaries (Tarski query, number of real roots)."""
import sys, random
sys.path.insert(0, '.')
from common import *

def bezout_hgm(f, g, d):
    """Verbatim formula of HypergeometricMotives 3.8 (natural-number subtraction is safe:
    k <= min(i,j) <= i+j+1)."""
    return Matrix(d, d, lambda i, j: sum(coeff(f, i + j + 1 - k) * coeff(g, k)
                                         - coeff(f, k) * coeff(g, i + j + 1 - k)
                                         for k in range(min(i, j) + 1)))

def bezout_poly(f, g, d):
    """coefficients c_ij of x^i y^j in (f(x)g(y) - f(y)g(x))/(x - y)."""
    B = sp.cancel((f * g.subs(x, y) - f.subs(x, y) * g) / (x - y))
    P = Poly(sp.expand(B), x, y)
    return Matrix(d, d, lambda i, j: P.coeff_monomial(x**i * y**j))

def signature(M):
    ev = M.eigenvals() if M.shape[0] <= 4 else None
    # exact via LDL of symmetric matrix over QQ (Sylvester inertia): use charpoly sign changes
    n = M.shape[0]
    if n == 0:
        return 0
    cp = Poly((M - x * sp.eye(n)).det(), x)
    # number of positive roots / negative roots of a real-rooted charpoly
    rts = sp.real_roots(cp)
    pos = sum(1 for r in rts if r > 0)
    neg = sum(1 for r in rts if r < 0)
    return pos - neg

def _real_roots_by_factor(p):
    """[(h, a)] for irreducible factors h of p over Q and real roots a of h (numerical, 60 digits)."""
    res = []
    for h, _ in sp.factor_list(sp.expand(p), x)[1]:
        H = Poly(h, x)
        if H.degree() == 0:
            continue
        for a in Poly(h, x).nroots(n=60):
            if abs(sp.im(a)) < sp.Float('1e-40'):
                res.append((H, sp.re(a)))
    return res

def _mult(H, q):
    if sp.expand(q) == 0:
        return 10**6
    k, Q = 0, Poly(q, x)
    while True:
        qq, r = sp.div(Q, H)
        if not r.is_zero:
            return k
        k, Q = k + 1, qq

def cauchy_index(p, q):
    """Tau Ceti's whole-line cauchyIndex p q univ: sum of jumps of q/p at the real roots of p,
    computed exactly from factor multiplicities and numerically (60 digits) for signs."""
    tot = 0
    for H, a in _real_roots_by_factor(p):
        mp, mq = _mult(H, p), _mult(H, q)
        if mq < mp and (mp - mq) % 2 == 1:
            k = mp + mq
            u = sp.quo(Poly(sp.expand(p * q), x), H**k)
            s = sp.sign(H.diff(x).eval(a)) ** k * sp.sign(u.eval(a))
            tot += s
    return tot

def tarski(p, q):
    seen = 0
    for H, a in _real_roots_by_factor(p):
        seen += sp.sign(sp.N(Poly(q, x).eval(a), 50)) if _mult(H, q) == 0 else 0
    return seen
def randpoly(d, lo=-3, hi=3, exact=True):
    c = [random.randint(lo, hi) for _ in range(d + 1)]
    if exact and c[-1] == 0:
        c[-1] = random.choice([1, -1, 2])
    return sum(ci * x**i for i, ci in enumerate(c))

random.seed(1)
out = []
# 1. HGM formula agrees with the bivariate quotient, at every size d >= max degree
bad = 0
for _ in range(60):
    d = random.randint(0, 5)
    f, g = randpoly(random.randint(0, d), exact=False), randpoly(random.randint(0, d), exact=False)
    if bezout_hgm(f, g, d) != bezout_poly(f, g, d):
        bad += 1
out.append(f"HGM formula = bivariate coefficients (60 random pairs, deg <= d <= 5): mismatches {bad}")
# HGM check example
out.append(f"HGM check f=X+1, g=X-1, d=1: bezout = {bezout_hgm(x+1, x-1, 1)}, Res = {resultant_mathlib(x+1, x-1)}")
# 2. det at formal degrees (n, n): det = (-1)^{n(n-1)/2} Res_{n,n}
bad = 0
for _ in range(80):
    n = random.randint(0, 5)
    f = randpoly(random.randint(0, n), exact=False)
    g = randpoly(random.randint(0, n), exact=False)
    lhs = bezout_hgm(f, g, n).det()
    rhs = (-1) ** (n * (n - 1) // 2) * resultant_mathlib(f, g, n, n)
    if sp.expand(lhs - rhs) != 0:
        bad += 1; print("det mismatch", f, g, n, lhs, rhs)
out.append(f"det(bezout f g n) = (-1)^(n(n-1)/2) Res_(n,n)(f,g), deg f, deg g <= n <= 5 (80 pairs): mismatches {bad}")
# BPR Prop 9.10 form: deg g = q < p = deg f: det = eps_p lc(f)^(p-q) Res(f,g)
f = 2*x**3 - x + 1; g = x**2 + 3
out.append(f"BPR 9.10 f=2x^3-x+1, g=x^2+3: det = {bezout_hgm(f,g,3).det()}, eps*lc^(1)*Res = {(-1)**3 * 2 * resultant_mathlib(f,g)}")
# negative control: HGM's d=0 and the exact-degree hypothesis: f,g of degree < n both: det=0=Res_{n,n}
out.append(f"both degrees below n=2 (f=x+1, g=x-2): det = {bezout_hgm(x+1, x-2, 2).det()}, Res_(2,2) = {resultant_mathlib(x+1, x-2, 2, 2)}, Res(f,g) at actual degrees = {resultant_mathlib(x+1, x-2)}")
# 3. rank = n - deg gcd(f,g), deg f = n, deg g <= n
bad = 0
for _ in range(80):
    n = random.randint(1, 5)
    h = randpoly(random.randint(0, 2))
    f = sp.expand(h * randpoly(n - natdeg(h))) if natdeg(h) <= n else randpoly(n)
    if natdeg(f) != n:
        continue
    g = sp.expand(h * randpoly(random.randint(0, max(0, n - natdeg(h))), exact=False))
    if natdeg(g) > n:
        continue
    r = bezout_hgm(f, g, n).rank()
    gg = sp.gcd(f, g) if g != 0 else f
    if r != n - natdeg(gg):
        bad += 1; print("rank mismatch", f, g, n, r)
out.append(f"rank(bezout f g n) = n - deg gcd(f,g), deg f = n, deg g <= n (random, with common factors): mismatches {bad}")
out.append(f"g = 0: rank bezout (x^2-1) 0 2 = {bezout_hgm(x**2-1, sp.Integer(0), 2).rank()} = 2 - deg gcd = 0")
out.append(f"negative control, deg f < n: f = x+1, g = x-1, n = 2: rank = {bezout_hgm(x+1, x-1, 2).rank()}, n - deg gcd = 2")
# 4. signature = Cauchy index (over R, real closed), deg g <= deg f = n
bad = 0; cnt = 0
for _ in range(60):
    n = random.randint(1, 4)
    f = randpoly(n)
    g = randpoly(random.randint(0, n), exact=False)
    if natdeg(f) != n:
        continue
    cnt += 1
    s = signature(bezout_hgm(f, g, n))
    ci = cauchy_index(f, g)
    if s != ci:
        bad += 1; print("sig mismatch", f, g, s, ci)
out.append(f"signature(bezout f g n) = cauchyIndex f g univ ({cnt} random pairs, n <= 4): mismatches {bad}")
# corollaries
f = (x - 1) * (x + 2) * (x**2 + 1)
q = x
R = sp.rem(sp.expand(sp.diff(f, x) * q), f, x)
out.append(f"Cor 9.8 f=(x-1)(x+2)(x^2+1), q=x: sig bezout f (f'q mod f) = {signature(bezout_hgm(f, R, 4))}, TaQ(q,f) = {tarski(f, q)}")
out.append(f"Cor 9.9 same f: sig bezout f f' = {signature(bezout_hgm(f, sp.diff(f,x), 4))}, distinct real roots = 2")
f2 = (x - 1)**2 * (x + 3)
out.append(f"Cor 9.9 f=(x-1)^2(x+3): sig bezout f f' = {signature(bezout_hgm(sp.expand(f2), sp.diff(f2,x), 3))}, distinct real roots = 2; rank = {bezout_hgm(sp.expand(f2), sp.expand(sp.diff(f2,x)), 3).rank()} = 3 - deg gcd = 2")
out.append(f"negative control (orientation): sig bezout f' f for f=(x-1)(x+2)(x^2+1) at n=4 = {signature(bezout_hgm(sp.diff(f,x), f, 4))} (antisymmetry flips the sign)")
# 5. Euclidean step: rank and signature recurrences, deg g = m <= n = deg f, g != 0
bad = 0
for _ in range(60):
    n = random.randint(1, 5); m = random.randint(0, n)
    f = randpoly(n); g = randpoly(m)
    r = sp.rem(f, g, x)
    lhs_r = bezout_hgm(f, g, n).rank()
    rhs_r = (n - m) + bezout_hgm(g, sp.expand(-r), m).rank()
    lhs_s = signature(bezout_hgm(f, g, n))
    rhs_s = signature(bezout_hgm(g, sp.expand(-r), m)) + ((sp.sign(coeff(f, n) * coeff(g, m))) if (n - m) % 2 == 1 else 0)
    if lhs_r != rhs_r or lhs_s != rhs_s:
        bad += 1; print("euclid mismatch", f, g, lhs_r, rhs_r, lhs_s, rhs_s)
out.append(f"Euclidean step (BPR Lemma 9.7), 60 random pairs: mismatches {bad}")
# Euclid negative control: forgetting the n-m odd term
f = x**3; g = x**2 + 1   # n - m = 1 odd
out.append(f"Euclid step f=x^3, g=x^2+1: sig bezout f g 3 = {signature(bezout_hgm(f,g,3))}, sig bezout g (-(f mod g)) 2 = {signature(bezout_hgm(g, sp.expand(-sp.rem(f,g,x)), 2))}, correction sign(1*1) = 1")
print("\n".join(out))
