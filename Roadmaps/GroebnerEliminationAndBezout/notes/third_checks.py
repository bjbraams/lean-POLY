"""Third revision: the comparison of 6.4 (multiplicity = length). No SymPy; run with python3 -I.

For forms f, g in x0, x1, x2 over Q, a point p = [v] and a chart index i with v_i != 0:
dehomogenize at i (x_i = 1, the other two variables in increasing order), translate the chart
point (v_j / v_i) to the origin, and compute d_N = dim_Q Q[x, y]/((f_i, g_i) + m^N) for
N = 1, 2, ...  If d_N = d_(N+1) then m^N kills the local quotient O/(f_i, g_i) (Nakayama), which
then has dimension d_N; the differences e_j = d_(j+1) - d_j are the dimensions of the factors
m^j M / m^(j+1) M of the m-adic chain of M = O/(f_i, g_i), each a vector space over the residue
field O/m = Q, so the chain refines to a composition series with sum(e_j) simple factors: the
length over O.  If d_N grows without bound the local quotient is infinite-dimensional
(Module.finrank = 0) and of infinite length (Module.length = top).
"""
from fractions import Fraction as Fr
from itertools import product

def padd(p, q):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, 0) + c
        if r[m] == 0:
            del r[m]
    return r

def pmul(p, q):
    r = {}
    for (m1, c1), (m2, c2) in product(p.items(), q.items()):
        m = tuple(a + b for a, b in zip(m1, m2))
        r[m] = r.get(m, 0) + c1 * c2
    return {m: c for m, c in r.items() if c != 0}

def ppow(p, e, nv):
    r = {(0,) * nv: Fr(1)}
    for _ in range(e):
        r = pmul(r, p)
    return r

def dehomogenize(f, i):
    """x_i = 1; the remaining variables keep their order."""
    r = {}
    for m, c in f.items():
        mm = tuple(e for j, e in enumerate(m) if j != i)
        r[mm] = r.get(mm, 0) + c
    return {m: c for m, c in r.items() if c != 0}

def translate(f, a):
    """f(x + a)."""
    r = {}
    lin = [{(1, 0): Fr(1), (0, 0): Fr(a[0])}, {(0, 1): Fr(1), (0, 0): Fr(a[1])}]
    lin = [{m: c for m, c in l.items() if c != 0} for l in lin]
    for m, c in f.items():
        t = {(0, 0): Fr(c)}
        for j in range(2):
            t = pmul(t, ppow(lin[j], m[j], 2))
        r = padd(r, t)
    return r

def rank(rows):
    rows = [r[:] for r in rows]
    rk = 0
    ncol = len(rows[0]) if rows else 0
    for col in range(ncol):
        piv = next((r for r in range(rk, len(rows)) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pr = rows[rk]
        for r in range(rk + 1, len(rows)):
            if rows[r][col] != 0:
                q = rows[r][col] / pr[col]
                rows[r] = [x - q * y for x, y in zip(rows[r], pr)]
        rk += 1
    return rk

def dims(F, G, nmax):
    out = []
    for N in range(1, nmax + 1):
        mons = [(a, b) for a in range(N) for b in range(N - a)]
        idx = {m: j for j, m in enumerate(mons)}
        rows = []
        for P in (F, G):
            for (a, b) in mons:
                row = [Fr(0)] * len(mons)
                for (m, c) in P.items():
                    mm = (m[0] + a, m[1] + b)
                    if mm in idx:
                        row[idx[mm]] += c
                if any(row):
                    rows.append(row)
        out.append(len(mons) - (rank(rows) if rows else 0))
    return out

def P(*terms):
    """terms: (coeff, (e0, e1, e2))"""
    r = {}
    for c, m in terms:
        r[m] = r.get(m, 0) + Fr(c)
    return r

def case(name, f, g, v, i, nmax=9):
    a = [Fr(v[j]) / Fr(v[i]) for j in range(3) if j != i]
    F = translate(dehomogenize(f, i), a)
    G = translate(dehomogenize(g, i), a)
    d = dims(F, G, nmax)
    e = [d[0]] + [d[j + 1] - d[j] for j in range(len(d) - 1)]
    stable = d[-1] == d[-2] == d[-3]
    print(name)
    print('  chart', i, 'point', tuple(str(x) for x in a), ' d_N =', d)
    print('  factors e_j =', e)
    if stable:
        print('  finite: dimension', d[-1], '= length', sum(e))
    else:
        print('  d_N grows: Module.finrank = 0, Module.length = top')

X, Y, Z = (1, 0, 0), (0, 1, 0), (0, 0, 1)
conic = P((1, (0, 1, 1)), (-1, (2, 0, 0)))          # y z - x^2
liney = P((1, Y))
linex = P((1, X))
case('tangent line y and conic y z - x^2 at [0:0:1]', conic, liney, (0, 0, 1), 2)
case('the same pair in the chart x0 = 1 at [1:0:0] (not a common zero)', conic, liney,
     (1, 0, 0), 0)
case('two lines x, y at [0:0:1]', linex, liney, (0, 0, 1), 2)
case('lines x, y - z at [0:0:1] (off the second line)', linex, P((1, Y), (-1, Z)), (0, 0, 1), 2)
cusp = P((1, (0, 2, 1)), (-1, (3, 0, 0)))            # y^2 z - x^3
case('cusp y^2 z - x^3 and y at [0:0:1]', cusp, liney, (0, 0, 1), 2)
case('cusp y^2 z - x^3 and x at [0:0:1]', cusp, linex, (0, 0, 1), 2)
case('conic y z - x^2 and line y - z at [1:1:1], chart 2', conic, P((1, Y), (-1, Z)),
     (1, 1, 1), 2)
case('conic y z - x^2 and line y - z at [1:1:1], chart 0', conic, P((1, Y), (-1, Z)),
     (1, 1, 1), 0)
# the cubics of the first Check of 6.5
f = P((1, (3, 0, 0)), (1, (0, 3, 0)), (-2, (1, 1, 1)))
g = P((2, (3, 0, 0)), (-4, (2, 1, 0)), (3, (1, 2, 0)), (1, (0, 3, 0)), (-2, (0, 2, 1)))
case('cubics of 6.5 at [0:0:1]', f, g, (0, 0, 1), 2)
case('cubics of 6.5 at [1:1:1], chart 2', f, g, (1, 1, 1), 2)
case('cubics of 6.5 at [1:1:1], chart 0', f, g, (1, 1, 1), 0)
case('cubics of 6.5 at [4:-8:7], chart 2', f, g, (4, -8, 7), 2, nmax=6)
# negative controls
case('NEGATIVE common component: x z, x y at [0:0:1]', P((1, (1, 0, 1))), P((1, (1, 1, 0))),
     (0, 0, 1), 2)
case('NEGATIVE not homogeneous: x2 - 1, x0 at [0:0:1] (relatively prime)',
     P((1, Z), (-1, (0, 0, 0))), linex, (0, 0, 1), 2)
