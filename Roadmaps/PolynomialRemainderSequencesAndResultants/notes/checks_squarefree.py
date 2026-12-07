"""Checks for Layer 4: squarefree factors (non-monic f), gcd(f, f'), Yun's algorithm, over Q and
over GF(p) under the hypothesis deg f < p, with negative controls when deg f >= p."""
import sys, random
sys.path.insert(0, '.')
from common import *
random.seed(4)

def mk(e, p):
    return Poly(e, x, modulus=p) if p else Poly(e, x, domain='QQ')

def sqf_factor(f, i, p):
    """product of the monic irreducible factors of multiplicity exactly i."""
    one = mk(1, p)
    if f.is_zero or i == 0: return one
    res = one
    for h, m in f.factor_list()[1]:
        if m == i: res = res * h.monic()
    return res

def gcdm(a, b):
    G = a.gcd(b)
    return G if G.is_zero else G.monic()
def div(a, b): return a * 0 if b.is_zero else a.quo(b)
def nd(a): return 0 if a.is_zero else a.degree()

def yun(f, N):
    d = f.diff(x); G = gcdm(f, d)
    v, w = {1: div(f, G)}, {1: div(d, G)}
    for i in range(1, N):
        u = w[i] - v[i].diff(x); h = gcdm(v[i], u)
        v[i + 1], w[i + 1] = div(v[i], h), div(u, h)
    hs = {i: gcdm(v[i], w[i] - v[i].diff(x)) for i in range(1, N + 1)}
    return v, w, hs

def rand_f(p):
    """lc * prod of random factors with multiplicities, degree <= 7."""
    e = random.choice([1, 2, 3, -5]) if p in (0, None) else random.randint(1, p - 1)
    deg = 0
    for _ in range(random.randint(0, 3)):
        h = sum(random.randint(-2, 2) * x**k for k in range(random.randint(1, 2) + 1))
        if sp.Poly(h, x).degree() <= 0: continue
        m = random.randint(1, 3)
        if deg + m * sp.Poly(h, x).degree() > 7: continue
        e = e * h**m; deg += m * sp.Poly(h, x).degree()
    return mk(sp.expand(e), p)

out = []
for p in [0, 11, 13]:
    bad = {k: 0 for k in ['monic', 'sqfree', 'coprime', 'one', 'radical', 'exist', 'uniq', 'sep', 'gcd', 'div', 'inv_v', 'inv_w', 'yun']}
    cnt = 0
    for _ in range(50):
        f = rand_f(p)
        if f.is_zero: continue
        n = nd(f)
        if p and not n < p: continue
        cnt += 1
        g = {i: sqf_factor(f, i, p) for i in range(0, n + 3)}
        lc = f.LC()
        for i in g:
            if g[i].LC() != 1: bad['monic'] += 1
            if nd(g[i]) > 0 and nd(gcdm(g[i], g[i].diff(x))) > 0: bad['sqfree'] += 1; bad['sep'] += 1
            for j in g:
                if i != j and nd(gcdm(g[i], g[j])) > 0: bad['coprime'] += 1
        for i in [0, n + 1, n + 2]:
            if g[i] != mk(1, p): bad['one'] += 1
        prod = mk(1, p); prodp = mk(1, p); prodm = mk(1, p)
        for i in range(1, n + 1):
            prod = prod * g[i]; prodp = prodp * g[i]**i; prodm = prodm * g[i]**(i - 1)
        rad = mk(1, p)
        for h, m in f.factor_list()[1]: rad = rad * h.monic()
        if prod != rad: bad['radical'] += 1
        if prodp * lc != f: bad['exist'] += 1
        if gcdm(f, f.diff(x)) != prodm: bad['gcd'] += 1
        if div(f, gcdm(f, f.diff(x))) != prod * lc: bad['div'] += 1
        # uniqueness: rebuild from the g_i with a different m (padding with 1)
        m = n + 2
        gg = {i: (g[i] if i <= n else mk(1, p)) for i in range(1, m + 1)}
        for i in range(1, m + 3):
            if sqf_factor(f, i, p) != (gg[i] if i <= m else mk(1, p)): bad['uniq'] += 1
        v, w, hs = yun(f, n + 2)
        for i in range(1, n + 3):
            pv = mk(1, p); sw = mk(0, p)
            J = list(range(i, n + 1))
            for j in J: pv = pv * g[j]
            for j in J:
                term = mk((j - i), p) * g[j].diff(x)
                for k in J:
                    if k != j: term = term * g[k]
                sw = sw + term
            if v[i] != pv * lc: bad['inv_v'] += 1
            if w[i] - v[i].diff(x) != sw * lc: bad['inv_w'] += 1
            if hs[i] != g[i]: bad['yun'] += 1
    out.append(f"{'Q' if p == 0 else 'GF(' + str(p) + ')'}: {cnt} random nonzero f (not monic), deg f <= 7 < p, mismatches {bad}")
# examples
f = mk(3 * (x - 1)**3 * (x + 2)**2 * (x**2 + 1), 0)
out.append(f"example f = 3(X-1)^3(X+2)^2(X^2+1): g_1..g_3 = {[sqf_factor(f, i, 0).as_expr() for i in range(1, 4)]}, Yun h_1..h_4 = {[h.as_expr() for i, h in sorted(yun(f, 4)[2].items())]}")
f4 = mk(x**4, 0)
v4, w4, h4 = yun(f4, 5)
out.append(f"f = X^4: v_1 = {v4[1].as_expr()}, w_1 = {w4[1].as_expr()}, h_1..h_5 = {[h4[i].as_expr() for i in range(1, 6)]}")
f0 = mk(0, 0)
out.append(f"f = 0: squarefreeFactor 0 i = 1, gcd(0, 0) = {gcdm(f0, f0).as_expr()}, so gcd(f, f') = prod g_i^(i-1) needs f != 0 (product = 1)")
out.append(f"f = 5 (constant): g_i = 1, gcd(5, 0) = {gcdm(mk(5,0), mk(0,0)).as_expr()}, 5 / 1 = 5 = lc * 1")
# negative controls in characteristic p with deg f >= p
p = 3
f = mk(x**3 - x, p)  # separable but x^3 - x ... derivative = 3x^2 - 1 = -1
out.append(f"GF(3), f = X^3 - X (deg f = p, still fine): gcd(f, f') = {gcdm(f, f.diff(x)).as_expr()}")
f = mk((x + 1)**3 * x, p)
v, w, hs = yun(f, 5)
out.append(f"negative control GF(3), f = X(X+1)^3 (deg 4 >= 3): g_1, g_3 = {sqf_factor(f,1,p).as_expr()}, {sqf_factor(f,3,p).as_expr()}; gcd(f, f') = {gcdm(f, f.diff(x)).as_expr()} vs prod g_i^(i-1) = {(sqf_factor(f,3,p)**2).as_expr()}; Yun h_1..h_4 = {[hs[i].as_expr() for i in range(1,5)]}")
f = mk(x**3 + 1, 3)
out.append(f"negative control GF(3), f = X^3 + 1 = (X+1)^3: f' = {f.diff(x).as_expr()}, f / gcd(f, f') = {div(f, gcdm(f, f.diff(x))).as_expr()} (not the radical X + 1)")
print("\n".join(out))
