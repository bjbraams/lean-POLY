"""Checks for Layers 2-3: pseudo-division (the loop of Suggested.lean), the extended Euclidean
algorithm with Mathlib's junk conventions, the Sturm sign pattern, pseudo-remainder sequences."""
import sys, random
sys.path.insert(0, '.')
from common import *
random.seed(3)
Z = sp.Integer

def P(e): return Poly(e, x, domain='QQ')
def lc(p): return Z(0) if p.is_zero else p.LC()
def nd(p): return 0 if p.is_zero else p.degree()

def pseudo(f, g):
    """the loop pseudoDivModAux of Suggested.lean, over Z[t] or Q (Poly arithmetic)."""
    delta = max(nd(f) + 1 - nd(g), 0)
    q, r = f * 0, f
    for k in range(delta):
        j = nd(f) + 1 - nd(g) - (k + 1)
        j = max(j, 0)
        c = r.coeff_monomial(x**(nd(g) + j))
        q, r = q * lc(g) + Poly(c * x**j, x, domain=f.domain), r * lc(g) - Poly(c * x**j, x, domain=f.domain) * g
    return q, r

def mod(p, q):   # Mathlib: p % 0 = p
    return p if q.is_zero else p.rem(q)
def div(p, q):   # Mathlib: p / 0 = 0
    return p * 0 if q.is_zero else p.quo(q)

out = []
# --- pseudo-division over Z[t] (a ring with zero divisors not needed; t makes lc non-unit)
t = sp.symbols('t')
def rpoly(d, var=False):
    e = sum(random.randint(-3, 3) * x**i for i in range(d + 1))
    if var: e += t * x**d
    return Poly(e, x, domain='ZZ[t]')
bad = {'id': 0, 'deg': 0, 'uniq': 0, 'dvd': 0, 'map': 0}
for _ in range(60):
    f = rpoly(random.randint(0, 5), True); g = rpoly(random.randint(0, 4), random.random() < .5)
    q, r = pseudo(f, g)
    dl = max(nd(f) + 1 - nd(g), 0)
    if (f * lc(g)**dl) != q * g + r: bad['id'] += 1
    if not g.is_zero and not (r.is_zero or nd(r) < nd(g)): bad['deg'] += 1
    # uniqueness over the domain Z[t]: compare with division in Q(t)
    if not g.is_zero:
        Ff = Poly(f.as_expr() * lc(g).as_expr()**dl, x, domain='QQ(t)'); Gg = Poly(g.as_expr(), x, domain='QQ(t)')
        qq, rr = Ff.div(Gg)
        if Poly(q.as_expr(), x, domain='QQ(t)') != qq or Poly(r.as_expr(), x, domain='QQ(t)') != rr: bad['uniq'] += 1
    # common divisor
    h = rpoly(random.randint(0, 2), True)
    q2, r2 = pseudo(f * h, g * h)
    if not r2.is_zero and not r2.rem(h).is_zero if h.LC().is_number and abs(h.LC()) == 1 else False: bad['dvd'] += 1
    rq = Poly(r2.as_expr(), x, domain='QQ(t)').rem(Poly(h.as_expr(), x, domain='QQ(t)'))
    if not rq.is_zero: bad['dvd'] += 1
    # base change t -> 2 when degrees are preserved
    fv, gv = Poly(f.as_expr().subs(t, 2), x, domain='QQ'), Poly(g.as_expr().subs(t, 2), x, domain='QQ')
    if nd(fv) == nd(f) and nd(gv) == nd(g) and not g.is_zero:
        qv, rv = pseudo(fv, gv)
        if Poly(q.as_expr().subs(t, 2), x, domain='QQ') != qv or Poly(r.as_expr().subs(t, 2), x, domain='QQ') != rv: bad['map'] += 1
out.append(f"pseudo-division over Z[t], 60 random pairs, mismatches: {bad}")
f = Poly(x**3 + 1, x, domain='ZZ[t]'); g = Poly(t * x + 1, x, domain='ZZ[t]')
out.append(f"example f = X^3 + 1, g = tX + 1: delta = 3, (q, r) = {tuple(p.as_expr() for p in pseudo(f, g))}")
f = Poly(x**2 + 1, x, domain='QQ'); g0 = Poly(0, x, domain='QQ')
out.append(f"g = 0: pseudoRem (X^2 + 1) 0 = {pseudo(f, g0)[1].as_expr()} (identity: 0^3 (X^2+1) = 0), while (X^2+1) % 0 = X^2+1")
f = Poly(x + 1, x, domain='QQ'); g = Poly(x**3, x, domain='QQ')
out.append(f"deg f < deg g: delta = 0, pseudo(X + 1, X^3) = {tuple(p.as_expr() for p in pseudo(f, g))}")
# negative control for the base-change hypothesis: t -> 0 drops the degree of g
f = Poly(x**2, x, domain='ZZ[t]'); g = Poly(t * x + 1, x, domain='ZZ[t]')
q, r = pseudo(f, g)
fv, gv = Poly(x**2, x, domain='QQ'), Poly(1, x, domain='QQ')
out.append(f"negative control, map t -> 0 with deg g dropping: prem then specialize = {r.as_expr().subs(t, 0)}, specialize then prem = {pseudo(fv, gv)[1].as_expr()}; pquo: {q.as_expr().subs(t, 0)} vs {pseudo(fv, gv)[0].as_expr()}")
# negative control for uniqueness: lc(g) a zero divisor in Z/4
out.append("negative control, uniqueness needs lc(g) regular: over Z/4 with g = 2X, f = X: 2X = 1*(2X) + 0 = 3*(2X) + 0, two quotients")

# --- extended Euclid with Mathlib's conventions
def xgcd(f, g, N):
    r = [f, g]; s = [P(1), P(0)]; tt = [P(0), P(1)]
    for i in range(N):
        q = div(r[i], r[i + 1])
        r.append(mod(r[i], r[i + 1])); s.append(s[i] - q * s[i + 1]); tt.append(tt[i] - q * tt[i + 1])
    return r, s, tt
def length(r):
    for l in range(len(r) - 1):
        if all(not r[i].is_zero for i in range(l + 1)) and r[l + 1].is_zero: return l
    return None
def monic_gcd(a, b):
    G = a.gcd(b)
    return G if G.is_zero else G.monic()
def rq(d):
    return P(sum(random.randint(-3, 3) * x**i for i in range(d + 1)))
bad = {k: 0 for k in ['bezout', 'det', 'gcd', 'gcd_t', 'deglt', 'le', 'last', 'degs', 'degt', 'sum', 'sturm', 'prs', 'vii']}
cnt = 0
for _ in range(120):
    h = rq(random.randint(0, 2))
    f = rq(random.randint(0, 6)) * (h if random.random() < .5 else 1)
    g = rq(random.randint(0, 6)) * (h if random.random() < .5 else 1)
    N = 12
    r, s, tt = xgcd(f, g, N)
    for i in range(N):
        if s[i] * f + tt[i] * g != r[i]: bad['bezout'] += 1
        if s[i] * tt[i + 1] - tt[i] * s[i + 1] != P((-1)**i): bad['det'] += 1
        if monic_gcd(r[i], r[i + 1]) != monic_gcd(f, g): bad['gcd'] += 1
        if monic_gcd(r[i], tt[i]) != monic_gcd(f, tt[i]): bad['gcd_t'] += 1
        if i >= 1 and not r[i].is_zero and not r[i + 1].is_zero and not nd(r[i + 1]) < nd(r[i]): bad['deglt'] += 1
        if f != P((-1)**i) * (tt[i + 1] * r[i] - tt[i] * r[i + 1]): bad['vii'] += 1
    if f.is_zero: continue
    l = length(r); cnt += 1
    if l is None or l > nd(g) + 1: bad['le'] += 1; continue
    if r[l] != r[l] .LC() * monic_gcd(f, g) if not monic_gcd(f, g).is_zero else False: bad['last'] += 1
    for i in range(2, l + 2):
        if nd(s[i]) != nd(g) - nd(r[i - 1]) or s[i].is_zero: bad['degs'] += 1
    if nd(g) <= nd(f):
        for i in range(1, l + 2):
            if nd(tt[i]) != nd(f) - nd(r[i - 1]) or tt[i].is_zero: bad['degt'] += 1
        S = sum(nd(div(r[i - 1], r[i])) + 1 for i in range(1, l + 1))
        if S != nd(f) - nd(r[l]) + l or S > nd(f) + nd(g) + 1: bad['sum'] += 1
    # Mathlib sturmSeq: p = 0 -> [], else p :: sturmSeq q (-p % q)
    def sturm(p, q, fuel=40):
        res = []
        while not p.is_zero and fuel:
            res.append(p); p, q = q, mod(-p, q); fuel -= 1
        return res
    if sturm(f, g) != [P((-1)**(i // 2)) * r[i] for i in range(l + 1)]: bad['sturm'] += 1
    # pseudo-remainder sequence over Q
    pr = [f, g]
    for i in range(l):
        pr.append(pseudo(pr[i], pr[i + 1])[1])
    for i in range(l + 2):
        if r[i].is_zero:
            if not pr[i].is_zero: bad['prs'] += 1
        else:
            c = pr[i].LC() / r[i].LC() if not pr[i].is_zero else 0
            if c == 0 or pr[i] != r[i] * c: bad['prs'] += 1
out.append(f"extended Euclid, 120 random pairs ({cnt} with f != 0), all i < 12 incl. junk indices, mismatches: {bad}")
f = P(x**3 - 1); g = P(x**2 - 1)
r, s, tt = xgcd(f, g, 4)
out.append(f"example f = X^3 - 1, g = X^2 - 1: r = {[p.as_expr() for p in r]}, length {length(r)}, s = {[p.as_expr() for p in s]}, t = {[p.as_expr() for p in tt]}")
f = P(x**2); g = P(x**5 + 1)
r, s, tt = xgcd(f, g, 4)
out.append(f"deg f < deg g, f = X^2, g = X^5 + 1: r = {[p.as_expr() for p in r]}, s = {[p.as_expr() for p in s]} (deg s_2 = {nd(s[2])} = deg g - deg r_1 = {nd(g) - nd(r[1])}; deg s_3 = {nd(s[3])} = deg g - deg r_2 = {nd(g) - nd(r[2])}; no hypothesis deg g <= deg f)")
f = P(x**2 + 1); g = P(0)
r, s, tt = xgcd(f, g, 3)
out.append(f"g = 0: r = {[p.as_expr() for p in r]}, length {length(r)}, last remainder X^2 + 1 = lc * gcd(f, 0)")
out.append(f"negative control, sturm signs: the naive pattern (-1)^i would give {[((-1)**i) for i in range(4)]}; Mathlib's is {[(-1)**(i//2) for i in range(6)]}")
out.append(f"negative control, deg t_i needs deg g <= deg f: f = X, g = X^3: t = {[p.as_expr() for p in xgcd(P(x), P(x**3), 3)[2]]}, t_2 = 0 has degree bottom, while the formula gives (1 - 3 : N) = 0")
print("\n".join(out))
