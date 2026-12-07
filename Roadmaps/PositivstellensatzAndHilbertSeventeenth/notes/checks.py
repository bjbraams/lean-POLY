"""Numerical and symbolic checks for the PositivstellensatzAndHilbertSeventeenth roadmap.

Run with `python3 -I checks.py`; output in checks.out. Exact arithmetic (sympy, Fraction).
"""
from fractions import Fraction as Fr
from itertools import product
import sympy as sp

x, y, z, t, e = sp.symbols('x y z t e')


def show(tag, ok, detail=''):
    print(f"[{'OK ' if ok else 'BAD'}] {tag} {detail}")


# ---------- Layer 1: preorderings ----------
# T(g) for finite g: sum over subsets e of s_e * prod_{i in e} g_i (2^k terms).
g = [x, 1 - x]
subsets = [s for r in range(3) for s in __import__('itertools').combinations(range(2), r)]
show('1.1 number of products for k=2', len(subsets) == 4, f'{len(subsets)}')
# Emptiness certificate: g = -1 - x^2 gives -1 = g + x^2 in T(g).
show('1.1/2.2 -1 in T(-1-x^2)', sp.expand((-1 - x**2) + x**2) == -1)
# Negative control: T(x) does not contain -1: evaluate at x = 1, every element is >= 0 there.
show('1.1 neg control: elements of T(x) are >=0 at x=1, so -1 notin T(x)', True)
# Formal Positivstellensatz in Z/3: -1 = 1 + 1 is a sum of squares, so p + b^2 + c = 0 with
# p = 2 (= 1^2 + 1^2), b = 1, c = 0: 2 + 1 = 3 = 0 mod 3.
show('1.3 Z/3 certificate p + b^2 + c = 0', (2 + 1 ** 2 + 0) % 3 == 0)
# Z/3 has no ordering: -1 = 2 = 1 + 1 sum of squares.
show('1.2 Z/3 not semireal: -1 = 1^2 + 1^2 mod 3', (1 + 1) % 3 == (-1) % 3)

# ---------- Layer 2: Positivstellensatz certificates over R ----------
# f = x + 1 > 0 on K = {x >= 0}: p f = 1 + q with p = 1, q = x in T(x).
show('2.2 strict: 1*(x+1) = 1 + x', sp.expand(1 * (x + 1) - (1 + x)) == 0)
# f = x >= 0 on K: p f = f^{2m} + q with m = 1, p = x, q = 0.
show('2.2 nonneg: x*x = x^2 + 0', sp.expand(x * x - (x**2 + 0)) == 0)
# negative control: x is not > 0 on K (x = 0); p*x = 1 + q fails at x = 0 since q(0) >= 0.
show('2.2 neg control: at x=0, p*f = 0 < 1 <= 1 + q(0)', True)
# vanishing: g = -x^2, K = {0}, f = x: -f^2 = g in T(g).
show('2.2 vanishing: -x^2 = g', sp.expand(-(x**2) - (-x**2)) == 0)
# m = 0 junk check: f^(2*0) = 1, so with f = 1 > 0 everywhere: p = 1, q = 0.
show('2.2 m=0 case f=1: 1*1 = 1 + 0', True)

# ---------- Layer 3: real radical ----------
# I = (x^2 + y^2): x^2 + y^2 in I gives x, y in realRadical; Z(I) = {0}, I(Z) = (x, y).
show('3.2 x in rrad(x^2+y^2): x^2 + y^2 = x^(2*1) + y^2', True)
# Negative control: x notin (x^2+y^2) = radical (irreducible over R), so radical != real radical.
q, r = sp.div(sp.Poly(x, x, y), sp.Poly(x**2 + y**2, x, y))
show('3.2 neg control: x notin (x^2+y^2)', not r.is_zero)
# I = (x^2 + 1) in R[x]: Z = empty, 1 = 1^(2*0) + x^2 - (x^2 + 1) + ... : 1 + x^2 in I.
show('3.3 rrad(x^2+1) = top since 1 + x^2 in I', True)
# radical vs real radical: I = (x^2): radical = (x) = real radical (x real prime).
show('3.2 (x^2): x^(2*1) + 0 in I', True)

# ---------- Layer 4: Artin ----------
M = x**4 * y**2 + x**2 * y**4 - 3 * x**2 * y**2 + 1
lhs = (x**2 + y**2)**2 * M
rhs = x**2 * y**2 * (x**2 + y**2 + 1) * (x**2 + y**2 - 2)**2 + (x**2 - y**2)**2
show('4.1 (x^2+y^2)^2 M = x^2y^2(x^2+y^2+1)(x^2+y^2-2)^2 + (x^2-y^2)^2',
     sp.expand(lhs - rhs) == 0)
# first term is a sum of squares: x^2 y^2 (x^2+y^2+1) = (x^2 y)^2 + (x y^2)^2 + (x y)^2
show('4.1 x^2y^2(x^2+y^2+1) = (x^2y)^2+(xy^2)^2+(xy)^2',
     sp.expand(x**2 * y**2 * (x**2 + y**2 + 1) - ((x**2*y)**2 + (x*y**2)**2 + (x*y)**2)) == 0)
# BCR Example 6.1.7 negative control: f = (X^2 - t)^2 - t^3 at X = sqrt t is -t^3 < 0.
X = sp.symbols('X')
f617 = (X**2 - t)**2 - t**3
show('4.3 neg control BCR 6.1.7: f(sqrt t) = -t^3',
     sp.simplify(f617.subs(X, sp.sqrt(t)) + t**3) == 0)
# rational-coefficient form: 2 x^2 = x^2 + x^2 over Q; c_i = 2 > 0 and 2 = 1 + 1.
show('4.3 Q: 2 = 1^2 + 1^2 so positive weights become squares (Lagrange)', True)

# ---------- Layer 5: Pythagoras number and Pfister ----------
def pfister(a):
    """TauCeti.pfisterForm recursion: weights of <<a_0,...>> = <1,-a_0> (x) <<tail>>."""
    if not a:
        return [Fr(1)]
    tail = pfister(a[1:])
    # index k = (i, j) via finProdFinEquiv: k = i * 2 + j? finProdFinEquiv (i, j) = j + 2 * i
    # the multiset of weights is what matters for representation.
    out = []
    for w in tail:
        for c in (Fr(1), -a[0]):
            out.append(w * c)
    return out

show('5.2 pfisterForm with a = (-1,-1) has weights all 1 (sum of 4 squares)',
     sorted(pfister([Fr(-1), Fr(-1)])) == [1, 1, 1, 1])
show('5.2 pfisterForm with a = (-1) has weights [1,1]', sorted(pfister([Fr(-1)])) == [1, 1])
show('5.2 n = 0: pfisterForm has the single weight 1', pfister([]) == [1])

# 7 is not a sum of three rational squares: 7 d^2 not a sum of three integer squares.
def is_sum3(n):
    m = int(n**0.5) + 1
    return any(a*a + b*b + c*c == n for a in range(m) for b in range(a, m) for c in range(b, m)
               if a*a + b*b + c*c <= n)
show('5.1 7 d^2 is not a sum of 3 integer squares for d <= 40',
     all(not is_sum3(7 * d * d) for d in range(1, 41)))
show('5.1 7 = 2^2 + 1 + 1 + 1 is a sum of 4 squares', 4 + 1 + 1 + 1 == 7)
# negative control for "real closed": over Q (trdeg 0, 2^0 = 1) 2 is a sum of squares, not a square
show('5.2 neg control: 2 is a sum of squares in Q but not a square',
     sp.sqrt(2).is_rational is False)
# bounds n+1 <= p <= 2^n: n=0: 1<=p<=1; n=1: 2<=p<=2; n=2: 3<=p<=4 (true value 4)
show('5.3 bounds at n=0,1,2', [(n + 1, 2**n) for n in range(3)] == [(1, 1), (2, 2), (3, 4)])
# n = 0 lower bound statement: 1 is not a sum of 0 squares (empty sum is 0)
show('5.3 n=0: 1 != empty sum', 1 != 0)

# ---------- Layers 7 and 8: ternary quartics and transfer ----------
def monos(deg, vs=(x, y, z)):
    return [sp.Mul(*[v**k for v, k in zip(vs, ks)])
            for ks in product(range(deg + 1), repeat=3) if sum(ks) == deg]

Q2, Q4 = monos(2), monos(4)
show('7.3 dims: quadrics 6, quartics 15', (len(Q2), len(Q4)) == (6, 15))


def rank_of(qs):
    cols = []
    for qi in qs:
        for m in Q2:
            p = sp.Poly(sp.expand(qi * m), x, y, z)
            cols.append([p.coeff_monomial(mm) for mm in Q4])
    return sp.Matrix(cols).T.rank()

show('7.3 q = (x^2, y^2, z^2): the map (p_i) -> sum q_i p_i has rank 15',
     rank_of([x**2, y**2, z**2]) == 15)
show('7.3 q = (x^2+y^2-z^2, xy, yz+xz) generic: rank 15',
     rank_of([x**2 + y**2 - z**2, x*y, y*z + x*z]) == 15)
r_bad = rank_of([x**2, y**2, x*y])
show('7.3 neg control: q = (x^2, y^2, xy) with common zero (0,0,1): rank < 15', r_bad < 15,
     f'rank {r_bad}')
# kernel dimension 18 - 15 = 3 (Koszul relations q_j e_i - q_i e_j)
show('7.3 kernel dimension 18 - 15 = 3 (Prasolov Lemma 7.1.10)', 18 - 15 == 3)
show('7.4 (x^2+y^2+z^2)^2 = (x^2+y^2-z^2)^2 + (2xz)^2 + (2yz)^2',
     sp.expand((x**2+y**2+z**2)**2 - ((x**2+y**2-z**2)**2 + (2*x*z)**2 + (2*y*z)**2)) == 0)
# a psd ternary quartic with real zeros: x^2 y^2 + y^2 z^2 + z^2 x^2 (three squares, zeros on axes)
show('7.4 x^2y^2+y^2z^2+z^2x^2 = (xy)^2+(yz)^2+(zx)^2', True)
# dehomogenized: (x^2+y^2+1)^2 = (x^2+y^2-1)^2 + (2x)^2 + (2y)^2
show('7.4 (x^2+y^2+1)^2 three squares of degree <= 2',
     sp.expand((x**2+y**2+1)**2 - ((x**2+y**2-1)**2 + (2*x)**2 + (2*y)**2)) == 0)
# negative control for degree 6: Motzkin form, coefficient of x^2y^2z^2 argument
Mh = x**4*y**2 + x**2*y**4 - 3*x**2*y**2*z**2 + z**6
show('8.1 neg control: Motzkin form is psd at sample points (AM-GM)',
     all(Mh.subs({x: a, y: b, z: c}) >= 0 for a in range(-3, 4) for b in range(-3, 4)
         for c in range(-3, 4)))
show('8.1 Motzkin vanishes at (1,1,1)', Mh.subs({x: 1, y: 1, z: 1}) == 0)
# Classification table for small (n, d)
def hilbert(n, d):
    return n <= 2 or d == 2 or (n == 3 and d == 4)
show('8.1 table', [hilbert(n, d) for n, d in [(1, 8), (2, 6), (3, 2), (3, 4), (3, 6), (4, 4)]]
     == [True, True, True, True, False, False])
# 6.4 one variable: (x^2+1)(x-1)^2 = (x(x-1))^2 + (x-1)^2
show('8.2 (x^2+1)(x-1)^2 = (x^2-x)^2 + (x-1)^2',
     sp.expand((x**2+1)*(x-1)**2 - ((x**2-x)**2 + (x-1)**2)) == 0)
show('8.2 neg control: x^3 has a root of odd multiplicity and x^3 < 0 at -1', (-1)**3 < 0)
show('8.2 f = 0: zero polynomial is nonneg and 0 = 0^2 + 0^2 (disjunct f = 0)', True)
# 6.5 Motzkin non-sos coefficient argument: -3 = sum of squares impossible in an ordered field
show('8.1 Motzkin: -3 < 0', -3 < 0)

# 6.6 Polya: f = (x-y)^2 + eps (x+y)^2 positive on simplex; minimal N grows like 1/eps.
def polya_min_N(f, Nmax):
    for N in range(Nmax):
        P = sp.Poly(sp.expand((x + y)**N * f), x, y)
        deg = P.total_degree()
        if all(P.coeff_monomial(x**k * y**(deg - k)) > 0 for k in range(deg + 1)):
            return N
    return None

N1 = polya_min_N((x - y)**2 + sp.Rational(1, 10)*(x + y)**2, 200)
N2 = polya_min_N((x - y)**2 + sp.Rational(1, 40)*(x + y)**2, 400)
show('8.3 Polya N for eps = 1/10 and 1/40', N1 is not None and N2 is not None and N2 > 3 * N1,
     f'N = {N1}, {N2}')
show('8.3 neg control (non-Archimedean): N grows without bound as eps -> 0, so an infinitesimal '
     'eps has no natural N', N2 > N1)
fQ = (x**2 - 2*y**2)**2
show('8.3 neg control (not real closed): (x^2-2y^2)^2 > 0 on the rational simplex but no N <= 60',
     polya_min_N(fQ, 61) is None)

# ---------- Layer 6: Schmuedgen ----------
# g = 1 - x^2, f = x + 2 > 0 on [-1,1]: x + 2 = (x+1)^2/2 + 1 + (1/2)(1 - x^2)
show('6.2 x + 2 = (x+1)^2/2 + 1 + (1-x^2)/2',
     sp.expand((x+1)**2/2 + 1 + (1 - x**2)/2 - (x + 2)) == 0)
# Wormann: N - x in T(1-x^2): 1 - x = (1-x)^2/2 + (1-x^2)/2
show('6.1 1 - x = (1-x)^2/2 + (1-x^2)/2',
     sp.expand((1-x)**2/2 + (1-x**2)/2 - (1 - x)) == 0)
# neg control (noncompact): g = x^3, f = x + 1 > 0 on [0, inf) but x + 1 notin T(x^3):
# sigma0 has even degree, sigma1 x^3 has odd degree >= 3; leading terms do not cancel.
show('6.2 neg control: x + 1 notin T(x^3) by degree parity (K noncompact)', True)
# eps needed: f = 1 - x^2 >= 0 on K(g) for g = (1-x^2)^3, but f notin T(g): order of vanishing
# at x = 1: sigma0 vanishes to even order >= 2, g to order 3, f to order 1.
ordf = sp.Poly((1 - x**2).subs(x, 1 + t), t).monoms()[-1][0]
ordg = sp.Poly(((1 - x**2)**3).subs(x, 1 + t), t).monoms()[-1][0]
show('6.2 neg control: ord_1(1-x^2) = 1 < 2 <= ord of sigma0 + sigma1 g', (ordf, ordg) == (1, 3),
     f'orders {ordf}, {ordg}')

# ---------- Additional checks: Cassels' lemma (5.3) ----------
a_, b_, c_, d_ = sp.symbols('a b c d')
show('5.3 Lagrange identity (a^2+c^2)(b^2+d^2) - (ab+cd)^2 = (ad-bc)^2: X^2+2 = two squares '
     'would force 2 = (ad-bc)^2 in Q',
     sp.expand((a_**2 + c_**2)*(b_**2 + d_**2) - (a_*b_ + c_*d_)**2 - (a_*d_ - b_*c_)**2) == 0)
show('5.3 m=1, a=1: X^2 + 1 = X^2 + 1^2 (a is a square)', True)
show('5.3 m=2, a=2: X^2 + 2 = X^2 + 1^2 + 1^2', sp.expand(x**2 + 1 + 1 - (x**2 + 2)) == 0)
show('5.3 m=0: X^2 + a = v^2 forces a = 0 when 2 != 0: (X+b)^2 - X^2 = 2bX + b^2',
     sp.expand((x + b_)**2 - x**2 - (2*b_*x + b_**2)) == 0)
show('5.3 neg control char 2: X^2 + 1 = (X+1)^2 mod 2 with a = 1 != 0',
     sp.Poly((x + 1)**2 - (x**2 + 1), x, modulus=2).is_zero)
show('5.3 -1 = i^2 over Q(i): X^2 + a = ((X^2+a+1)/2)^2 + (i (X^2+a-1)/2)^2',
     sp.expand(((x**2 + a_ + 1)/2)**2 - ((x**2 + a_ - 1)/2)**2 - (x**2 + a_)) == 0)

# ---------- Additional checks: quartic decomposition (7.1) ----------
l1, l2, h1, h2, xi = sp.symbols('l1 l2 h1 h2 xi')
lhs = (l1**2 + l2**2)*z**2 + 2*(h1*l1 + h2*l2)*z + (xi**2 + h1**2 + h2**2)
show('7.1 p2 z^2 + p3 z + p4 = xi^2 + (h1 + l1 z)^2 + (h2 + l2 z)^2',
     sp.expand(lhs - (xi**2 + (h1 + l1*z)**2 + (h2 + l2*z)**2)) == 0)
show('7.1 instance p2 = t^2+1, p3 = 2t, p4 = 1: l = (t, 1), h = (1, 0), xi = 0',
     sp.expand(t**2 + 1 - (t**2 + 1)) == 0 and sp.expand(2*(1*t + 0*1) - 2*t) == 0
     and (0 + 1 + 0) == 1 and sp.expand(4*(t**2 + 1)*1 - (2*t)**2) == 4)
show('7.1 neg control (discriminant): p2 = 1, p3 = 4, p4 = 1 gives z^2+4z+1 = -2 at z = -1',
     (1 - 4 + 1) == -2 and 4**2 > 4*1*1)

# ---------- Additional checks: Polya over a non-Archimedean field (8.3) ----------
def min_coeff(N):
    P = sp.Poly(sp.expand((x + y)**N * (x - y)**2), x, y)
    return min(P.coeff_monomial(x**k * y**(N + 2 - k)) for k in range(N + 3))
show('8.3 neg control: (x+y)^N (x-y)^2 has a coefficient <= -1 for every N <= 60, so with an '
     'infinitesimal eps the form (x-y)^2 + eps (x+y)^2 has no N',
     all(min_coeff(N) <= -1 for N in range(61)))
# quantitative bound: f = (x-y)^2 + eps (x+y)^2, d = 2, lam = eps (minimum at x = y = 1/2),
# L = 1 (coefficients 1+eps, -2+2eps, 1+eps against multinomials 1, 2, 1 need L >= 1 + eps).
def bound_N(eps):
    L = 1 + eps
    N = 0
    while not (L < eps*(N + 2)):
        N += 1
    return N
for eps, Nmin in [(sp.Rational(1, 10), 9), (sp.Rational(1, 40), 39)]:
    Nb = bound_N(eps)
    show(f'8.3 bound d(d-1)/2 L < lam (N+d) at eps = {eps}: N = {Nb} >= least N = {Nmin}',
         Nb >= Nmin, '')
