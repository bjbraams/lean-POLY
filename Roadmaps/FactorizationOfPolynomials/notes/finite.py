"""Checks for Layers 1-3: gcds with a squarefree polynomial, distinct-degree factorization,
Berlekamp's subalgebra, equal-degree splitting (odd q and characteristic 2)."""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from functools import reduce
from ff import GF

random.seed(1)

def all_polys(F, maxdeg):
    for d in range(0, maxdeg + 1):
        for cs in itertools.product(range(F.q), repeat=d + 1):
            if cs[-1]:
                yield tuple(cs)

def prod(F, fs):
    return reduce(F.pmul, fs, (1,))

def normalize(F, f):
    if not f: return ()
    lc = F.inv[f[-1]]
    return tuple(F.mul[lc][c] for c in f)

def squarefree(F, f):
    return bool(f) and all(e == 1 for e in F.factor(f).values())

def sub(F, f, g): return F.psub(f, g)

def rank(F, rows):
    rows = [list(r) for r in rows]; rk = 0
    ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = F.inv[rows[rk][c]]
        rows[rk] = [F.mul[inv][x] for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                m = rows[i][c]
                rows[i] = [F.add[x][F.neg[F.mul[m][y]]] for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def berlekamp_rank(F, f):
    """rank of Q - I, Q the matrix of h -> h^q on F[x]/(f) in the basis 1, x, ..., x^(n-1)"""
    n = F.deg(f)
    rows = []
    for i in range(n):
        v = F.ppow(F.X_pow(i), F.q, f) if n > 0 else ()
        v = F.pmod(v, f)
        row = [v[j] if j < len(v) else 0 for j in range(n)]
        row[i] = F.add[row[i]][F.neg[1]]
        rows.append(row)
    return rank(F, rows) if n else 0

def berlekamp_dim_direct(F, f):
    """log_q of the number of residues h (deg h < deg f) with f | h^q - h"""
    n = F.deg(f); cnt = 0
    for cs in itertools.product(range(F.q), repeat=n):
        h = F.trim(cs)
        if F.pmod(F.psub(F.ppow(h, F.q, f), h), f) == ():
            cnt += 1
    d = 0
    while F.q ** d < cnt: d += 1
    assert F.q ** d == cnt
    return d

X = (0, 1)
for (p, r, md) in [(2, 1, 6), (3, 1, 4), (2, 2, 3), (5, 1, 3)]:
    F = GF(p, r); q = F.q
    print(f"== F_{q}, polynomials of degree <= {md}")
    # ---- Layer 1 ----
    n_gcd = n_ddf = n_root = 0
    polys = list(all_polys(F, md))
    for f in polys:
        fac = F.factor(f)
        # root count for every nonzero f
        roots = sum(1 for a in range(q) if F.peval(f, a) == 0)
        assert roots == F.deg(F.pgcd(F.psub(F.X_pow(q), X), f)); n_root += 1
        if all(e == 1 for e in fac.values()):
            # gcd(P, f) = product of the factors of f dividing P, for squarefree f (monic or not)
            for _ in range(6):
                P = random.choice(polys + [()])
                g = F.pgcd(P, f)
                assert g == prod(F, [u for u in fac if F.pdvd(u, P)]); n_gcd += 1
            # gcd(X^(q^i) - X, f) = product of the factors of degree dividing i, i = 0 included
            for i in range(0, md + 2):
                P = F.psub(F.ppow(X, q ** i, f) if F.deg(f) > 0 else (), F.pmod(X, f)) if i else ()
                g = F.pgcd(P, f)
                assert g == prod(F, [u for u in fac if (i % F.deg(u) == 0)])
            # distinct-degree factorization for monic squarefree f
            if f[-1] == 1:
                rem = f
                for i in range(1, md + 2):
                    P = F.psub(F.ppow(X, q ** i, rem) if F.deg(rem) > 0 else F.pmod(X, rem), F.pmod(X, rem))
                    gi = F.pgcd(P, rem)
                    assert gi == prod(F, [u for u in fac if F.deg(u) == i])
                    rem = F.pdivmod(rem, gi)[0]
                    assert rem == prod(F, [u for u in fac if F.deg(u) > i])
                    if all(F.deg(u) <= i for u in fac): assert rem == (1,)
                n_ddf += 1
    print("  root count (all nonzero f):", n_root, " gcd formula:", n_gcd, " DDF (monic squarefree):", n_ddf)
    # negative control: DDF on a non-squarefree polynomial
    f = F.pmul(X, X)
    rem = f; out = []
    for i in (1, 2):
        P = F.psub(F.ppow(X, q ** i, rem) if F.deg(rem) > 0 else F.pmod(X, rem), F.pmod(X, rem))
        gi = F.pgcd(P, rem); rem = F.pdivmod(rem, gi)[0]; out.append(gi)
    print("  control f = X^2: g_1, g_2 =", out, "(g_2 = X is not the product of the factors of degree 2)")
    # ---- Layer 2 ----
    n_b = n_prod = n_mem = 0
    bmd = min(md, 4 if q <= 3 else 3)
    for f in all_polys(F, bmd):
        n = F.deg(f); fac = F.factor(f)
        r_distinct = len(fac)
        rk = berlekamp_rank(F, normalize(F, f))
        assert rk + r_distinct == n, (f, rk, r_distinct); n_b += 1
        if q ** n <= 700:
            assert berlekamp_dim_direct(F, f) == r_distinct
            for cs in itertools.product(range(q), repeat=n):
                h = F.trim(cs)
                inB = F.pmod(F.psub(F.ppow(h, q, f), h), f) == ()
                crit = all(any(F.pdvd(F.ppow(g, e), F.psub(h, (c,) if c else ())) for c in range(q))
                           for g, e in fac.items())
                assert inB == crit; n_mem += 1
                if inB:
                    pr = prod(F, [F.pgcd(f, F.psub(h, (c,) if c else ())) for c in range(q)])
                    assert pr == normalize(F, f); n_prod += 1
                    if 1 <= F.deg(h) < n:
                        assert any(F.pgcd(f, F.psub(h, (c,) if c else ())) not in ((1,), normalize(F, f))
                                   for c in range(q))
    print("  rank(Q - I) + #distinct factors = deg f (all f, squarefree or not):", n_b,
          " membership criterion:", n_mem, " product of gcds:", n_prod)
print("control: f = 0 over F_2: B = {h : h^2 = h} = F_2, dimension 1, but 0 has no normalized factors")
