"""Named instances quoted in the README Checks (exact arithmetic, Mathlib conventions).
Run from this directory: python3 -I checks_named.py > checks_named.out"""
import sys
sys.path.insert(0, '.')
from common import *
from sympy import Poly, Rational as Q, GF

def PQ(e): return Poly(e, x, domain='QQ')
def nd(p): return 0 if p.is_zero else p.degree()
def mod(p, q): return p if q.is_zero else p.rem(q)      # p % 0 = p
def div(p, q): return p * 0 if q.is_zero else p.quo(q)  # p / 0 = 0
def monic_gcd(a, b):
    g = a.gcd(b)
    return g if g.is_zero else g.monic()
def show(p): return str(p.as_expr())

print('== Layer 1')
def dd(a, b, i, k):
    if k == 0: return Q(b[i])
    D = Q(a[i + k]) - Q(a[i])
    return 0 if D == 0 else (dd(a, b, i + 1, k - 1) - dd(a, b, i, k - 1)) / D
def interp(a, b, idx):
    return PQ(sp.interpolate([(a[j], b[j]) for j in idx], x))
a, b = [1, 3, 4], [2, 0, 5]
print('nodes', a, 'values', b, 'dd:', dd(a, b, 0, 1), dd(a, b, 1, 1), dd(a, b, 0, 2))
P = interp(a, b, [0, 1, 2]); print('interpolant', show(P))
newton = PQ(dd(a, b, 0, 0) + dd(a, b, 0, 1) * (x - 1) + dd(a, b, 0, 2) * (x - 1) * (x - 3))
print('Newton form equal:', newton == P)
print('adding a node:', show(P - PQ(dd(a, b, 0, 2) * (x - 1) * (x - 3))), '=',
      show(interp(a, b, [0, 1])))
print('explicit formula:', sum(Q(b[j]) / sp.prod([Q(a[j] - a[l]) for l in range(3) if l != j])
                               for j in range(3)))
p, q = interp(a, b, [0, 1]), interp(a, b, [1, 2])
nev = (PQ(x - a[0]) * q - PQ(x - a[2]) * p).quo(PQ(a[2] - a[0]))
print('Mathlib erase lemma (Neville-Aitken): p =', show(p), ' q =', show(q), ' equal:', nev == P)
a, b = [0, 1, 3], [0, 1, 27]
print('nodes 0,1,3, values of y^3:', dd(a, b, 0, 2))
a, b = [1, 1], [3, 5]; print('nodes 1,1 values 3,5:', dd(a, b, 0, 1))
a, b = [0, 1, 0], [1, 2, 5]; print('nodes 0,1,0 values 1,2,5:', dd(a, b, 0, 2))

print('== Layer 2')
def pseudo(f, g):
    """the loop of pseudoDivModAux, with natDegree conventions; returns (q, r, delta)."""
    dg = nd(g); lc = g.LC() if not g.is_zero else 0
    delta = max(nd(f) + 1 - dg, 0)
    qq, r = f * 0, f
    for k in range(1, delta + 1):
        j = delta - k
        c = r.coeff_monomial(x ** (dg + j))
        mono = Poly(c * x ** j, x, domain=f.domain)
        qq, r = qq * lc + mono, r * lc - mono * g
    return qq, r, delta
def PZ(e): return Poly(e, x, domain='ZZ')
qq, r, d = pseudo(PZ(x**3 + 1), PZ(2 * x**2 + 1)); print('X^3+1 by 2X^2+1:', d, show(qq), show(r))
qq, r, d = pseudo(PZ(x**3 + 1), PZ(2 * x + 1)); print('X^3+1 by 2X+1:', d, show(qq), show(r))
print('  identity 8(X^3+1) = q g + r:', PZ(8 * (x**3 + 1)) == qq * PZ(2 * x + 1) + r)
qq, r, d = pseudo(PZ(7), PZ(0)); print('C 7 by 0:', d, show(qq), show(r))
qq, r, d = pseudo(PZ(x**2 + 1), PZ(0)); print('X^2+1 by 0:', d, show(qq), show(r))
qq, r, d = pseudo(PZ(x + 1), PZ(x**3)); print('X+1 by X^3:', d, show(qq), show(r))
qq, r, d = pseudo(PZ(x**2), PZ(1)); print('X^2 by 1:', d, show(qq), show(r))

print('== Layer 3')
def xgcd(f, g, N):
    r, s, t = [f, g], [PQ(1), PQ(0)], [PQ(0), PQ(1)]
    for i in range(N):
        qi = div(r[i], r[i + 1])
        r.append(mod(r[i], r[i + 1])); s.append(s[i] - qi * s[i + 1]); t.append(t[i] - qi * t[i + 1])
    return r, s, t
def length(r):
    for l in range(len(r) - 1):
        if all(not r[i].is_zero for i in range(l + 1)) and r[l + 1].is_zero: return l
def xgcd_aux(r, s, t, r1, s1, t1):
    """Mathlib's EuclideanDomain.xgcdAux."""
    while not r.is_zero:
        qv = div(r1, r)
        r, s, t, r1, s1, t1 = mod(r1, r), s1 - qv * s, t1 - qv * t, r, s, t
    return r1, s1, t1
f, g = PQ(x**3 - 1), PQ(x**2 - 1)
r, s, t = xgcd(f, g, 6); l = length(r)
print('f=X^3-1, g=X^2-1: l =', l)
for i in range(6): print('  i=%d r=%s s=%s t=%s' % (i, show(r[i]), show(s[i]), show(t[i])))
print('  Bezout at 4:', s[4] * f + t[4] * g == r[4], ' det at 3:', show(s[3] * t[4] - t[3] * s[4]))
print('  gcd(r3,r4) =', show(monic_gcd(r[3], r[4])), ' gcd(f,g) =', show(monic_gcd(f, g)))
print('  gcd(r3,t3) =', show(monic_gcd(r[3], t[3])), ' gcd(f,t3) =', show(monic_gcd(f, t[3])))
print('  xgcdAux g 1 0 f 0 1 =', [show(u) for u in xgcd_aux(g, PQ(1), PQ(0), f, PQ(0), PQ(1))],
      ' (r_l, t_l, s_l) =', [show(u) for u in (r[l], t[l], s[l])])
f = g = PQ(x); r, s, t = xgcd(f, g, 4); l = length(r)
print('f=g=X: l =', l, ' (r_l, s_l, t_l) =', [show(u) for u in (r[l], s[l], t[l])],
      ' xgcdAux g 1 0 f 0 1 =', [show(u) for u in xgcd_aux(g, PQ(1), PQ(0), f, PQ(0), PQ(1))])
g = PQ(x**2 - 1); print('f=0: xgcdAux g 1 0 0 0 1 =',
                        [show(u) for u in xgcd_aux(g, PQ(1), PQ(0), PQ(0), PQ(0), PQ(1))])
def report32(f, g):
    r, s, t = xgcd(f, g, 8); l = length(r)
    qs = [nd(div(r[i - 1], r[i])) + 1 for i in range(1, l + 1)]
    print('f=%s g=%s: l=%d r=%s' % (show(f), show(g), l, [show(u) for u in r[:l + 2]]))
    print('  s =', [show(u) for u in s[:l + 2]], ' t =', [show(u) for u in t[:l + 2]])
    print('  quotient sum', qs, sum(qs), '=', nd(f) - nd(r[l]) + l, '<=', nd(f) + nd(g) + 1)
    return r, s, t, l
report32(PQ(x**4), PQ(x**2 + 1))
report32(PQ(x**2), PQ(x + 1))
report32(PQ(x), PQ(x**3))
r, s, t, l = report32(PQ(x**3), PQ(x**2 + 1))
def sturm(p, q):
    return [] if p.is_zero else [p] + sturm(q, -mod(p, q))
print('  sturmSeq X^3, X^2+1 =', [show(u) for u in sturm(PQ(x**3), PQ(x**2 + 1))],
      ' signed r =', [show(r[i] * (-1) ** (i // 2)) for i in range(l + 1)])
print('  sturmSeq X^3-1, X^2-1 =', [show(u) for u in sturm(PQ(x**3 - 1), PQ(x**2 - 1))])
def prs(f, g, N):
    p = [f, g]
    for i in range(N): p.append(pseudo(p[i], p[i + 1])[1])
    return p
print('pseudoRemSeq X^3-1, X^2-1:', [show(u) for u in prs(PQ(x**3 - 1), PQ(x**2 - 1), 3)])
print('pseudoRemSeq X^3+1, 2X^2+1 (ZZ):', [show(u) for u in prs(PZ(x**3 + 1), PZ(2 * x**2 + 1), 3)])
r, s, t = xgcd(PQ(x**3 + 1), PQ(2 * x**2 + 1), 4)
print('  Euclidean over QQ:', [show(u) for u in r[:5]])

print('== Layer 4')
def mk(e, p): return Poly(e, x, modulus=p) if p else PQ(e)
def gcdm(a, b):
    G = a.gcd(b)
    return G if G.is_zero else G.monic()
def yun(f, N):
    d = f.diff(x); G = gcdm(f, d)
    v, w = {1: div(f, G)}, {1: div(d, G)}
    for i in range(1, N):
        u = w[i] - v[i].diff(x); h = gcdm(v[i], u)
        v[i + 1], w[i + 1] = div(v[i], h), div(u, h)
    return v, w, {i: gcdm(v[i], w[i] - v[i].diff(x)) for i in range(1, N + 1)}
def rep4(e, p, N):
    f = mk(e, p); G = gcdm(f, f.diff(x)); v, w, hs = yun(f, N)
    print('f = %s over %s' % (e, 'GF(%d)' % p if p else 'QQ'))
    print('  factors', [(show(h.monic()), m) for h, m in f.factor_list()[1]], 'lc', f.LC())
    print('  gcd(f,f\') =', sp.factor(G.as_expr(), modulus=p) if p else sp.factor(G.as_expr()),
          ' f/gcd =', sp.factor(div(f, G).as_expr(), modulus=p) if p else
          sp.factor(div(f, G).as_expr()))
    print('  v1 =', show(v[1]), ' w1 =', show(w[1]), ' h =', [show(hs[i]) for i in range(1, N + 1)])
rep4(2 * x**3 * (x + 1)**2 * (x + 5), 11, 4)
rep4(3 * (x - 1)**3 * (x + 2)**2 * (x**2 + 1), 0, 4)
rep4(x**4, 0, 4)
rep4(x * (x + 1)**3, 3, 4)
rep4((x + 1)**3, 3, 3)

print('== Layer 5')
def n0(f): return sum(h.degree() for h, _ in f.factor_list()[1])
def ms(ea, eb, p):
    A, B = mk(ea, p), mk(eb, p); C = -(A + B)
    print('a=%s b=%s c=%s over %s: max deg + 1 = %d, n0(abc) = %d, gcd(a,b) = %s' % (
        show(A), show(B), show(C), p or 'QQ', max(nd(A), nd(B), nd(C)) + 1, n0(A * B * C),
        show(gcdm(A, B))))
ms(x**3, 1, 5); ms(x**4, x + 1, 0); ms(x**2, 2 * x + 1, 0); ms(x**5, 1, 5)
def dav(ef, eg, p):
    F, G = mk(ef, p), mk(eg, p); H = F**3 - G**2
    print('f=%s g=%s over %s: f^3-g^2 = %s, deg f + 2 = %d, 2 deg = %d, gcd = %s' % (
        show(F), show(G), p or 'QQ', sp.factor(H.as_expr(), modulus=p) if p else show(H),
        nd(F) + 2, 2 * nd(H), show(gcdm(F, G))))
dav(x**2 + 2, x**3 + 3 * x, 0); dav(x**2, x**3 + 1, 0); dav(1, x, 0); dav(x, 1, 0); dav(1, 1, 0)
dav(x**2 + 2, x**3, 3); dav(x**2, x**3 + 1, 2)
dav(x * (x + 1)**11, x**17 * (x + 1), 31)
dav(x**5, x**5 + 1, 5)

print('== Layer 6')
def bez(f, g, d):
    f, g = f.as_expr(), g.as_expr()
    return Matrix(d, d, lambda i, j: sum(coeff(f, i + j + 1 - k) * coeff(g, k)
                                         - coeff(f, k) * coeff(g, i + j + 1 - k)
                                         for k in range(min(i, j) + 1)))
def sig(M):
    n = M.shape[0]
    if n == 0: return 0
    rts = sp.real_roots(Poly((M - x * sp.eye(n)).det(), x))
    return sum(1 for u in rts if u > 0) - sum(1 for u in rts if u < 0)
def rep6(ef, eg, d=None):
    f, g = PQ(ef), PQ(eg); d = nd(f) if d is None else d
    M = bez(f, g, d)
    print('bezout(%s, %s, %d) = %s rank %d sig %d; deg f - deg gcd = %d' % (
        show(f), show(g), d, M.tolist(), M.rank(), sig(M), nd(f) - nd(monic_gcd(f, g))))
    return M
rep6(x + 1, x - 1); rep6(x + 1, x - 1, 2); rep6(x + 1, x**2, 1); rep6(x**2 - 1, 0)
F = sp.expand((x - 1)**2 * (x + 3)); rep6(F, sp.diff(F, x))
rep6(x**3, x**2 + 1); rep6(x**2 + 1, x)          # Euclidean step: -(X^3 % (X^2+1)) = X
print('  -(X^3 % (X^2+1)) =', show(-mod(PQ(x**3), PQ(x**2 + 1))))
rep6(x**3 - x, x**2); rep6(x**2 - 1, x**2)
F = sp.expand((x - 1) * (x + 2) * (x**2 + 1)); dF = sp.diff(F, x)
rep6(F, dF); rep6(dF, F, 4); rep6(F, mod(PQ(dF * x), PQ(F)).as_expr())
for n in (1, 2):
    for (ef, eg) in ((x**2 - 1, x - 1), (x + 1, x - 1), (0, 0), (x**2 + 1, x + 3)):
        if nd(PQ(ef)) <= n and nd(PQ(eg)) <= n:
            print('  size %d f=%s g=%s det=%s (-1)^(n(n-1)/2) Res_nn=%s' % (
                n, ef, eg, bez(PQ(ef), PQ(eg), n).det(),
                (-1) ** (n * (n - 1) // 2) * resultant_mathlib(sp.sympify(ef), sp.sympify(eg), n, n)))
print('  size 0, f=g=0: det of empty matrix =', bez(PQ(0), PQ(0), 0).det())

print('== Layer 7')
a_, b_ = sp.symbols('a b')
print('Res_{2,0}(X^2+1, b) =', resultant_mathlib(x**2 + 1, b_ + 0 * x, 2, 0))
print('Res_{0,2}(a, X^2+1) =', resultant_mathlib(a_ + 0 * x, x**2 + 1, 0, 2))
print('Res_{1,2}(aX+1, X^2-1) =', resultant_mathlib(a_ * x + 1, x**2 - 1, 1, 2))
print('Res_{1,1}(aX, X-3) =', resultant_mathlib(a_ * x, x - 3, 1, 1))
print('Res_{2,1}(aX^2+1, aX+1) =', sp.factor(resultant_mathlib(a_ * x**2 + 1, a_ * x + 1, 2, 1)))
from math import gcd
def binom(r, s):
    d = gcd(r, s)
    lhs = resultant_mathlib(x**r - a_, x**s - b_, r, s)
    rhs = (-1) ** ((r + 1) * s) * (a_ ** (s // d if d else 0) - b_ ** (r // d if d else 0)) ** d
    return sp.factor(lhs), sp.expand(lhs - rhs) == 0
for (r, s) in ((1, 1), (2, 4), (2, 3), (3, 3), (0, 3), (3, 0), (0, 0)): print('binomial', r, s, binom(r, s))
def swan(n, k):
    d = gcd(n, k); n1, k1 = n // d, k // d
    return (-1) ** (n * (n - 1) // 2) * b_ ** (k - 1) * (
        n ** n1 * b_ ** (n1 - k1) + (-1) ** (n1 + 1) * (n - k) ** (n1 - k1) * k ** k1 * a_ ** n1) ** d
for (n, k) in ((2, 1), (3, 1), (4, 2), (5, 2), (6, 4)):
    D = discr_mathlib(x**n + a_ * x**k + b_)
    print('Swan', n, k, sp.factor(swan(n, k)), sp.expand(D - swan(n, k)) == 0)
print('k = n = 3 at a = 1: formula', sp.factor(swan(3, 3).subs(a_, 1)), ' Disc(2X^3+b) =',
      sp.factor(discr_mathlib(2 * x**3 + b_)))
