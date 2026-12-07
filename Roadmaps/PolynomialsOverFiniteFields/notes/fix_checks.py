"""Recomputation of the Checks touched in the fix round (run with python3 -I).

A. 2.2: the maxima of |n N_q(n)/q^n - 1| over all prime powers q <= 128, 1 <= n <= 40, q^n >= M.
B. Layer 5, exhaustively: every q-polynomial a X^(q^2) + b X^q + c X over F for
   (q, F) = (2, F_4), (2, F_8), (2, F_16), (4, F_16), (3, F_9): additivity, F_q-linearity, the
   roots in F form an F_q-subspace, multiplicity = natTrailingDegree, permutation criterion;
   composition; every F_q-subspace U of F: prod (X - beta) and its q-th power are q-polynomials;
   the step prod_{c in F_q} (P - c delta) = P^q - delta^(q-1) P of the route.
C. 6.1, exhaustively: Warning's second theorem and Lemma 6.10 for every polynomial with
   exponents <= 1 and total degree <= 2 in 3 variables over F_2 (128), every polynomial of total
   degree <= 2 in 2 variables over F_3 (729), and every pair of polynomials of degree <= 1 in 3
   variables over F_2 (256).
D. 6.2: norm forms as determinants of the multiplication matrix.
E. 4.1: the number of permutation polynomials of degree < q.
"""
import sys, os, itertools
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ff import GF, mobius, divisors

# ---------------------------------------------------------------- A
def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))

def prime_powers(bound):
    res = []
    for p in range(2, bound + 1):
        if is_prime(p):
            x = p
            while x <= bound:
                res.append(x)
                x *= p
    return sorted(res)

def nN(q, n):
    return sum(mobius(d) * q ** (n // d) for d in divisors(n))

qs = prime_powers(128)
print("A. prime powers q <= 128:", len(qs))
for M in (10, 10 ** 2, 10 ** 4, 10 ** 8):
    best = max((abs(Fraction(nN(q, n), q ** n) - 1), q, n)
               for q in qs for n in range(1, 41) if q ** n >= M)
    print("   M = %d: max = %s = %.6g at (q, n) = (%d, %d); bound 2/sqrt(M) = %.6g"
          % (M, best[0], float(best[0]), best[1], best[2], 2 / M ** 0.5))
# the strict integer bound and the density bound on the same range
assert all(q ** n < nN(q, n) + 2 * q ** (n // 2) for q in qs for n in range(1, 41))
assert all(nN(q, n) <= q ** n <= 2 * nN(q, n) for q in qs for n in range(1, 41))
print("   q^n < nN + 2 q^(n div 2) and nN <= q^n <= 2 nN on the whole range: ok")
print("   equality q^n = 2 n N:", [(q, n) for q in qs for n in range(1, 41)
                                     if q ** n == 2 * nN(q, n)])

# ---------------------------------------------------------------- B
def subfield(F, q):
    return [x for x in F.elems if F.pw(x, q) == x]

def is_lin(q, f):
    return all(c == 0 or any(i == q ** j for j in range(12)) for i, c in enumerate(f))

def qpoly(F, q, a, b, c):
    f = [0] * (q * q + 1)
    f[1], f[q], f[q * q] = c, b, a
    return F.trim(f)

def trailing(f):
    return next(i for i, c in enumerate(f) if c)

def mult(F, f, beta):
    k, lin = 0, (F.neg[beta], 1)
    while f and F.peval(f, beta) == 0:
        f = F.pdivmod(f, lin)[0]
        k += 1
    return k

def pcomp(F, f, g):
    res = ()
    for c in reversed(f):
        res = F.padd(F.pmul(res, g), (c,) if c else ())
    return res

def subspaces(F, K):
    """all K-subspaces of F as frozensets"""
    found = {frozenset([0])}
    frontier = [frozenset([0])]
    while frontier:
        new = []
        for U in frontier:
            for g in F.elems:
                if g not in U:
                    V = frozenset(F.add[u][F.mul[c][g]] for u in U for c in K)
                    if V not in found:
                        found.add(V)
                        new.append(V)
        frontier = new
    return found

print("B.")
for (p, r, q) in [(2, 2, 2), (2, 3, 2), (2, 4, 2), (2, 4, 4), (3, 2, 3)]:
    F = GF(p, r)
    K = subfield(F, q)
    assert len(K) == q
    npoly = nperm = 0
    for a, b, c in itertools.product(F.elems, repeat=3):
        L = qpoly(F, q, a, b, c)
        assert is_lin(q, L)
        val = [F.peval(L, x) for x in F.elems]
        assert all(val[F.add[x][y]] == F.add[val[x]][val[y]] for x in F.elems for y in F.elems)
        assert all(val[F.mul[k][x]] == F.mul[k][val[x]] for k in K for x in F.elems)
        if not L:
            continue
        npoly += 1
        roots = [x for x in F.elems if val[x] == 0]
        assert 0 in roots
        assert all(F.add[x][y] in roots for x in roots for y in roots)
        assert all(F.mul[k][x] in roots for k in K for x in roots)
        assert all(mult(F, L, x) == trailing(L) for x in roots)
        perm = len(set(val)) == F.q
        assert perm == (roots == [0])
        nperm += perm
    # composition, on the q-polynomials a X^q + b X
    for a, b, c, d in itertools.product(F.elems, repeat=4):
        L = F.trim([0, b] + [0] * (q - 2) + [a])
        M = F.trim([0, d] + [0] * (q - 2) + [c])
        assert is_lin(q, pcomp(F, L, M))
    subs = subspaces(F, K)
    for U in subs:
        P = (1,)
        for beta in U:
            P = F.pmul(P, (F.neg[beta], 1))
        assert is_lin(q, P) and is_lin(q, F.ppow(P, q))
        # the step of the route: adjoin gamma
        for g in F.elems:
            if g not in U:
                delta = F.peval(P, g)
                lhs = (1,)
                for k in K:
                    lhs = F.pmul(lhs, F.psub(P, (F.mul[k][delta],)))
                rhs = F.psub(F.ppow(P, q), F.pmul((F.pw(delta, q - 1),), P))
                assert lhs == rhs
    print("   q = %d, F = F_%d: %d nonzero q-polynomials a X^(q^2) + b X^q + c X (%d permute F);"
          " %d F_q-subspaces: ok" % (q, F.q, npoly, nperm, len(subs)))

F4 = GF(2, 2)
P = F4.pmul((0, 1), (1, 1))                        # U = {0, 1}: X^2 + X
print("   F_4, U = {0, 1}: P =", P, "; delta = P(t) =", F4.peval(P, 2),
      "; P^2 - delta P =", F4.psub(F4.ppow(P, 2), F4.pmul((F4.peval(P, 2),), P)))
print("   F_4: (X^2 + X) o (X^2 + X) =", pcomp(F4, (0, 1, 1), (0, 1, 1)))
print("   F_4: roots of X^4 + X^2 with multiplicities:",
      [(x, mult(F4, (0, 0, 1, 0, 1), x)) for x in F4.elems if F4.peval((0, 0, 1, 0, 1), x) == 0])
F16 = GF(2, 4)
K4 = subfield(F16, 4)
w = next(x for x in K4 if x > 1)
sq = [F16.mul[x][x] for x in F16.elems]
print("   F_16: X^2 additive:", all(sq[F16.add[x][y]] == F16.add[sq[x]][sq[y]]
                                    for x in F16.elems for y in F16.elems),
      "; (w * 1)^2 == w * 1^2 for w in F_4 \\ F_2:", sq[w] == w)

# ---------------------------------------------------------------- C
def mv_eval(F, f, x):
    acc = 0
    for e, c in f.items():
        t = c
        for xi, ei in zip(x, e):
            t = F.mul[t][F.pw(xi, ei)]
        acc = F.add[acc][t]
    return acc

def tdeg(f):
    return max((sum(e) for e in f), default=0)

def all_polys(F, mons):
    for cs in itertools.product(F.elems, repeat=len(mons)):
        yield {m: c for m, c in zip(mons, cs) if c}

def affine_subspaces(F, n, d):
    """all affine subspaces of F^n of dimension d, as (frozenset of points, frozenset direction)"""
    pts = list(itertools.product(F.elems, repeat=n))
    def span(vs):
        S = {tuple([0] * n)}
        for v in vs:
            S = {tuple(F.add[s[i]][F.mul[c][v[i]]] for i in range(n)) for s in S for c in F.elems}
        return frozenset(S)
    dirs = {span(vs) for vs in itertools.combinations(pts, d)}
    dirs = {D for D in dirs if len(D) == F.q ** d}
    res = set()
    for D in dirs:
        for a in pts:
            res.add((frozenset(tuple(F.add[a[i]][v[i]] for i in range(n)) for v in D), D))
    return res

def warning(F, n, systems, label):
    pts = list(itertools.product(F.elems, repeat=n))
    cache = {}
    total = withzero = equal = lemma_pairs = 0
    for fs in systems:
        total += 1
        d = sum(tdeg(f) for f in fs)
        S = frozenset(x for x in pts if all(mv_eval(F, f, x) == 0 for f in fs))
        if S:
            withzero += 1
            assert len(S) >= F.q ** max(n - d, 0)
            equal += (d < n and len(S) == F.q ** (n - d))
        if d < n:
            assert len(S) % F.p == 0                       # Warning's first theorem
        if d <= n:
            if d not in cache:
                cache[d] = affine_subspaces(F, n, d)
            bydir = {}
            for W, D in cache[d]:
                bydir.setdefault(D, []).append(len(W & S) % F.p)
            for D, counts in bydir.items():
                assert len(set(counts)) == 1
                lemma_pairs += len(counts) * (len(counts) - 1) // 2
    print("   %s: %d systems, %d with a common zero, all with N >= q^(n-d); %d attain"
          " q^(n-d) with d < n; Lemma 6.10 on %d parallel pairs: ok"
          % (label, total, withzero, equal, lemma_pairs))

print("C.")
F2, F3 = GF(2), GF(3)
mons = [e for e in itertools.product(range(2), repeat=3) if sum(e) <= 2]
warning(F2, 3, ([f] for f in all_polys(F2, mons)),
        "F_2, n = 3, one polynomial with exponents <= 1 and degree <= 2")
mons = [e for e in itertools.product(range(3), repeat=2) if sum(e) <= 2]
warning(F3, 2, ([f] for f in all_polys(F3, mons)), "F_3, n = 2, one polynomial of degree <= 2")
mons = [e for e in itertools.product(range(2), repeat=3) if sum(e) <= 1]
lin = list(all_polys(F2, mons))
warning(F2, 3, ([f, g] for f in lin for g in lin), "F_2, n = 3, two polynomials of degree <= 1")
f = {(1, 1, 0): 1}
pts = list(itertools.product(range(2), repeat=3))
S = [x for x in pts if mv_eval(F2, f, x) == 0]
print("   x1 x2 over F_2, n = 3: N =", len(S), "; lines {(t,0,0)}, {(t,1,1)} meet S in",
      len([x for x in S if x[1:] == (0, 0)]), "and", len([x for x in S if x[1:] == (1, 1)]))
g = {(1, 1, 1): 1, (0, 0, 0): 1}
print("   x1 x2 x3 - 1 over F_2: zeros", [x for x in pts if mv_eval(F2, g, x) == 0])

# ---------------------------------------------------------------- D
def det(F, M):
    n = len(M)
    if n == 1:
        return M[0][0]
    acc = 0
    for j in range(n):
        minor = [row[:j] + row[j + 1:] for row in M[1:]]
        t = F.mul[M[0][j]][det(F, minor)]
        acc = F.add[acc][t] if j % 2 == 0 else F.add[acc][F.neg[t]]
    return acc

def norm_form_values(p, r, q, n):
    """E = F_(p^r) = F_(q^n), K = F_q inside E, basis 1, g, ..., g^(n-1) with g of degree n.
    Returns dict x in K^n -> det of the matrix of multiplication by sum x_i b_i, and checks
    that it is the norm, the (q^n - 1)/(q - 1)-th power."""
    E = GF(p, r)
    K = subfield(E, q)
    def comb(x, basis):
        acc = 0
        for xi, bi in zip(x, basis):
            acc = E.add[acc][E.mul[xi][bi]]
        return acc
    for g in E.elems:
        basis = [E.pw(g, i) for i in range(n)]
        coords = {comb(x, basis): x for x in itertools.product(K, repeat=n)}
        if len(coords) == E.q:
            break
    vals = {}
    for x in itertools.product(K, repeat=n):
        y = comb(x, basis)
        M = [[coords[E.mul[y][basis[k]]][j] for k in range(n)] for j in range(n)]
        vals[x] = det(E, M)
        assert vals[x] == E.pw(y, (E.q - 1) // (q - 1))
    return vals

print("D.")
for (p, r, q, n) in [(2, 1, 2, 1), (2, 2, 2, 2), (2, 3, 2, 3), (3, 2, 3, 2), (3, 3, 3, 3),
                     (2, 4, 4, 2), (5, 2, 5, 2)]:
    vals = norm_form_values(p, r, q, n)
    zeros = [x for x, v in vals.items() if v == 0]
    print("   (q, n) = (%d, %d): determinant = norm at all %d points; zeros: %s"
          % (q, n, len(vals), zeros))
E = GF(2, 2)
print("   F_4/F_2, basis 1, t: norm(x + y t) == x^2 + x y + y^2:",
      all(E.pw(E.add[x][E.mul[y][2]], 3) == (x * x + x * y + y * y) % 2
          for x in range(2) for y in range(2)))
E = GF(3, 2)
i = next(z for z in E.elems if E.mul[z][z] == 2)
print("   F_9/F_3, basis 1, i: norm(x + y i) == x^2 + y^2:",
      all(E.pw(E.add[x][E.mul[y][i]], 4) == (x * x + y * y) % 3
          for x in range(3) for y in range(3)))
print("   x^2 + y^2 over F_5: zeros", [(x, y) for x in range(5) for y in range(5)
                                       if (x * x + y * y) % 5 == 0])

# ---------------------------------------------------------------- E
print("E.")
for (p, r) in [(2, 1), (3, 1), (2, 2), (5, 1)]:
    F = GF(p, r)
    cnt = sum(1 for f in itertools.product(F.elems, repeat=F.q)
              if len({F.peval(F.trim(f), x) for x in F.elems}) == F.q)
    print("   q = %d: %d of the %d polynomials of degree < q permute F_q" % (F.q, cnt, F.q ** F.q))
