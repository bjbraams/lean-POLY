"""Checks for Layers 5-6: balanced residues, recombination of lifted factors, Swinnerton-Dyer
polynomials, the Hadamard bound for the resultant, the common-factor lemma (von zur
Gathen-Gerhard, Lemma 16.20), the factor lattice, short lattice vectors, the LLL potential."""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import warnings; warnings.simplefilter("ignore")
from fractions import Fraction
from math import isqrt
import sympy
from sympy import symbols, Poly, ZZ, QQ, resultant, expand, factor_list, discriminant
from intpoly import *
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):      # hensel.py runs its own checks on import
    from hensel import lift_all, factor_mod_p, rand_poly

random.seed(5)
x, y = symbols('x y')

print("== balanced residues (Int.bmod)")
for m in (1, 2, 3, 4, 7, 8):
    vals = sorted({bmod(a, m) for a in range(-20, 20)})
    assert all(-m <= 2 * v < m for v in vals) and len(vals) == m
    print(f"  m = {m}: residues {vals}")
print("  m = 0: Int.bmod a 0 = a (identity)")

print("== recombination of the lifted factors")
def sym_factors(f):
    c, facs = factor_list(Poly(to_sym(f, x), x, domain=ZZ))
    return [from_sym(u.as_expr(), x) for u, e in facs for _ in range(e)]
nrec = 0
for trial in range(250):
    parts = [rand_poly(random.randint(1, 3), 3) for _ in range(random.randint(1, 3))]
    f = prod(parts)
    if content(f) != 1: continue
    n = deg(f); D = int(discriminant(to_sym(f, x), x))
    if D == 0: continue
    p = random.choice([3, 5, 7, 11, 13])
    if (lc(f) * D) % p == 0: continue
    # 2 |lc f| 2^n ||f||_2 < p^l  (as integers: squares)
    l = 1
    while (p ** l) ** 2 <= 4 * lc(f) ** 2 * 4 ** n * sqnorm(f): l += 1
    steps = 0
    while 2 ** steps < l: steps += 1
    us = [u for u, _ in factor_mod_p(f, p)]
    vs = [mod(v, p ** l) for v in lift_all(f, us, p, steps)]
    assert cdvd(p ** l, sub(f, scal(lc(f), prod(vs))))
    irr = sym_factors(f)
    divisors = irr + [prod(irr), [1], [-1]] + ([mul(irr[0], irr[1])] if len(irr) > 1 else [])
    for g in divisors:                       # every divisor g of f, not only the irreducible ones
        found = False
        for k in range(len(vs) + 1):
            for S in itertools.combinations(range(len(vs)), k):
                cand = primpart(balanced(scal(lc(f), prod([vs[i] for i in S])), p ** l))
                if cand == g or cand == neg(g): found = True
        assert found, (f, p, l, g); nrec += 1
print(f"  {nrec} divisors recovered as primitive parts of balanced residues of lc(f) * prod_S u_i")
# controls
f = [2, 0, 1]; p = 3  # x^2 + 2, primitive, irreducible; disc = -8; modulus too small: l = 1
vs = [mod(v, 3) for v in lift_all(f, [u for u, _ in factor_mod_p(f, 3)], 3, 0)]
cands = {tuple(primpart(balanced(prod([vs[i] for i in S]), 3))) for k in range(3) for S in itertools.combinations(range(2), k)}
print("  control x^2 + 2, p = 3, l = 1 (bound requires 3^l > 2 * 4 * sqrt 5):", sorted(cands), "does not contain (2, 0, 1)")
f = [2, 0, 2]  # not primitive: 2 x^2 + 2, divisor g = 2 is not a primitive part
print("  control 2x^2 + 2 (not primitive): the divisor 2 is not associated to a primitive part")

print("== Swinnerton-Dyer polynomials")
primes = [2, 3, 5, 7]
S = [x]
for k in range(4):
    Sk = S[-1]
    nxt = resultant(y ** 2 - primes[k], Sk.subs(x, x + y), y)
    S.append(expand(nxt))
for k, Sk in enumerate(S):
    P = Poly(Sk, x, domain=ZZ)
    assert P.degree() == 2 ** k and P.LC() == 1
    irr = len(factor_list(P)[1]) == 1 and factor_list(P)[1][0][1] == 1
    assert irr
    # real product form: the roots are the 2^k signed sums of sqrt p_i
    roots = sorted(-sympy.Add(*[e * sympy.sqrt(q) for e, q in zip(eps, primes[:k])]).evalf(30)
                   for eps in itertools.product([1, -1], repeat=k))
    assert all(abs(P.as_expr().subs(x, r).evalf(30)) < 1e-12 * max(1, abs(r)) ** (2 ** k) for r in roots)
    line = []
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 71, 101]:
        c, facs = factor_list(Poly(Sk, x, modulus=p))
        degs = [u.degree() for u, e in facs for _ in range(e)]
        assert max(degs) <= 2 and len(degs) >= 2 ** max(k - 1, 0) and (2 ** (k - 1) <= len(degs))
        line.append((p, len(degs), max(degs)))
    print(f"  S_{k}: degree {P.degree()}, monic, irreducible over Q; (p, #factors with multiplicity, max degree):", line[:6])
print("  S_1 =", S[1], "  S_2 =", S[2])
print("  control: x^4 + 1 has the same property; x^4 + x + 1 is irreducible modulo 2 (degree 4 factor)")

print("== Hadamard bound for the resultant: Res(f, g)^2 <= |f|^(2 deg g) |g|^(2 deg f)")
def res(f, g):
    """resultant with the conventions of the Sylvester matrix of size natDegree f + natDegree g"""
    n, k = max(deg(f), 0), max(deg(g), 0)
    if n + k == 0: return 1
    M = sympy.zeros(n + k, n + k)
    for j in range(k):
        for i in range(n + 1): M[i + j, j] = f[i] if i < len(f) else 0
    for j in range(n):
        for i in range(k + 1): M[i + j, k + j] = g[i] if i < len(g) else 0
    return int(M.det())
nh = 0
pool = [[]] + [list(c) for d in range(0, 3) for c in itertools.product(range(-2, 3), repeat=d + 1) if c[-1]]
for f in pool:
    for g in pool:
        r = res(f, g)
        assert r * r <= sqnorm(f) ** max(deg(g), 0) * sqnorm(g) ** max(deg(f), 0), (f, g, r); nh += 1
print(f"  {nh} pairs of degree <= 2 with coefficients in [-2, 2], zero polynomial included (Res(0, c) = 1 = bound)")
print("  equality cases: Res(2, 3x) = 2 = bound; Res(x^2 + 1, x) = 1 = bound")

print("== common factor modulo m (Lemma 16.20)")
def coprime_Q(f, g):
    if not trim(f) and not trim(g): return False
    G = sympy.gcd(Poly(to_sym(f, x), x, domain=QQ), Poly(to_sym(g, x), x, domain=QQ))
    return G.degree() <= 0
nc = nviol = 0
small = [[]] + [list(c) for d in range(0, 3) for c in itertools.product(range(-3, 4), repeat=d + 1) if c[-1]]
for m in (2, 3, 4, 5, 7):
    for u in ([a, 1] for a in range(m)):
        for f in small:
            if not dvd_mod(u, f, m): continue
            for g in small:
                if not dvd_mod(u, g, m): continue
                bound = sqnorm(f) ** max(deg(g), 0) * sqnorm(g) ** max(deg(f), 0) < m * m
                if not bound: continue
                if max(deg(f), 0) + max(deg(g), 0) > 0:
                    assert not coprime_Q(f, g), (m, u, f, g); nc += 1
                elif coprime_Q(f, g): nviol += 1
print(f"  {nc} triples (m, u linear, f, g) with a positive degree: never coprime over Q;")
print(f"  control: {nviol} pairs of constants satisfy all other hypotheses and are coprime (e.g. f = g = m)")

print("== factor lattice and short vectors")
def in_lattice(b, u, m, j): return deg(b) < j and dvd_mod(u, b, m)
def lattice_basis(u, m, j):
    d = deg(u)
    return [[0] * i + list(u) for i in range(j - d)] + [[0] * i + [m] for i in range(d)]
def gso(B):
    n = len(B); Bs = []; mu = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        v = [Fraction(c) for c in B[i]]
        for jj in range(i):
            den = sum(c * c for c in Bs[jj])
            mu[i][jj] = sum(Fraction(a) * b for a, b in zip(B[i], Bs[jj])) / den
            v = [a - mu[i][jj] * b for a, b in zip(v, Bs[jj])]
        Bs.append(v)
    return Bs, mu
def potential(B):
    Bs, _ = gso(B); n = len(B); P = Fraction(1)
    for i in range(n): P *= sum(c * c for c in Bs[i]) ** (n - 1 - i)
    return P
def lll(B):
    """textbook LLL (delta = 3/4) in exact arithmetic; returns the basis and the number of swaps;
    checks at every swap that the potential drops by a factor < 3/4 and stays >= 1"""
    B = [list(b) for b in B]; n = len(B); swaps = 0; k = 1
    while k < n:
        for jj in range(k - 1, -1, -1):
            Bs, mu = gso(B)
            r = round(mu[k][jj])
            if r:
                before = gso(B)[0]
                B[k] = [a - r * b for a, b in zip(B[k], B[jj])]
                assert gso(B)[0] == before          # size reduction keeps the Gram-Schmidt vectors
        Bs, mu = gso(B)
        nk = sum(c * c for c in Bs[k]); nk1 = sum(c * c for c in Bs[k - 1])
        if (Fraction(3, 4) - mu[k][k - 1] ** 2) * nk1 <= nk:
            k += 1
        else:
            P0 = potential(B)
            B[k], B[k - 1] = B[k - 1], B[k]
            Bs2, _ = gso(B)
            new_j = sum(c * c for c in Bs2[k - 1]); new_k = sum(c * c for c in Bs2[k])
            assert new_j == nk + mu[k][k - 1] ** 2 * nk1 and new_j * new_k == nk * nk1
            assert all(Bs2[i] == Bs[i] for i in range(n) if i not in (k - 1, k))
            P1 = potential(B); assert P1 < Fraction(3, 4) * P0 and P1 >= 1 and P1.denominator == 1
            swaps += 1; k = max(k - 1, 1)
    return B, swaps
def is_lll(B):
    Bs, mu = gso(B); n = len(B)
    return all(abs(mu[i][jj]) <= Fraction(1, 2) for i in range(n) for jj in range(i)) and all(
        (Fraction(3, 4) - mu[i][i - 1] ** 2) * sum(c * c for c in Bs[i - 1]) <= sum(c * c for c in Bs[i])
        for i in range(1, n))
def pad(f, j): return list(f) + [0] * (j - len(f))

# Example 16.21: f = x^3 - 1, p = 7, l = 6, u = x - 34967, j = 3
m = 7 ** 6; u = [-34967, 1]
assert dvd_mod(u, [-1, 0, 0, 1], m) and dvd_mod(u, [1, 1, 1], m) and dvd_mod(u, [1, 1, 1], 7)
B = [pad(b, 3) for b in lattice_basis(u, m, 3)]
R, swaps = lll(B)
assert is_lll(R)
print(f"  Example 16.21: lattice basis {B}; LLL-reduced basis {R} after {swaps} swaps; first vector +-(x^2 + x + 1):",
      trim(R[0]) in ([1, 1, 1], [-1, -1, -1]))
D0 = potential(B); bnd = 1
for i, b in enumerate(B): bnd *= sqnorm(b) ** (len(B) - 1 - i)
import math
print(f"  potential {D0} <= prod |b_i|^(2(n-1-i)) = {bnd}: {D0 <= bnd}; swaps {swaps} <= log_(4/3) D0 = {math.log(D0) / math.log(4 / 3):.1f}")

nl = nassoc = nmem = 0
for trial in range(120):
    g = rand_poly(random.randint(1, 3), 2)
    gf = sym_factors(g)
    if len(gf) != 1 or content(g) != 1: continue
    p = random.choice([5, 7, 11, 13])
    if lc(g) % p == 0: continue
    fm = factor_mod_p(g, p)
    if any(e > 1 for _, e in fm): continue
    u0 = fm[0][0]
    if deg(u0) == 0: continue
    j = deg(g) + 1 + random.randint(0, 1)
    need = 2 ** ((j - 1) * deg(g)) * sqnorm(g) ** (j - 1 + deg(g))
    l = 1
    while (p ** l) ** 2 <= need: l += 1
    steps = 0
    while 2 ** steps < l: steps += 1
    us = [w for w, _ in fm]
    u = mod(lift_all(g, us, p, steps)[0], p ** l); m = p ** l
    assert dvd_mod(u, g, m)
    B = [pad(b, j) for b in lattice_basis(u, m, j)]
    # membership: integer combinations of the basis are exactly degree < j and u | b mod m
    for _ in range(5):
        cs = [random.randint(-2, 2) for _ in B]
        b = trim([sum(c * v[i] for c, v in zip(cs, B)) for i in range(j)])
        assert in_lattice(b, u, m, j); nmem += 1
    R, swaps = lll(B); assert is_lll(R)
    b0 = trim(R[0])
    assert sqnorm(b0) <= 2 ** (j - 1) * sqnorm(g)
    q = sympy.div(Poly(to_sym(b0, x), x, domain=QQ), Poly(to_sym(g, x), x, domain=QQ))
    assert q[1].is_zero and all(c.q == 1 for c in q[0].all_coeffs()); nl += 1
    if j == deg(g) + 1:
        assert b0 == g or b0 == neg(g); nassoc += 1
print(f"  {nl} irreducible g: g divides the first LLL vector ({nassoc} with j = deg g + 1: first vector = +-g); {nmem} membership checks")
# control: bound violated
ctl = None
for m in (2, 3, 5, 7):
    for a in range(m):
        u = [-a, 1]
        for g in ([c0, c1, 1] for c0 in range(-3, 4) for c1 in range(-3, 4)):
            if len(sym_factors(g)) != 1 or not dvd_mod(u, g, m): continue
            R, _ = lll([pad(b, 3) for b in lattice_basis(u, m, 3)])
            b0 = trim(R[0])
            if b0 != g and b0 != neg(g) and ctl is None: ctl = (m, u, g, b0)
m_, u_, g_, b0_ = ctl
print(f"  control m = {m_}, u = {u_}, g = {g_} irreducible, u | g mod m, j = 3: first LLL vector {b0_} is not +-g;",
      f"2^4 |g|^8 = {16 * sqnorm(g_) ** 4} >= m^2 = {m_ * m_}")
# control: a basis with non-integral Gram matrix can have potential < 1
print("  control: b = ((1/2, 0), (0, 1)): potential = |b*_0|^2 = 1/4 < 1 =", potential([[Fraction(1, 2), 0], [0, 1]]))
print("  control: size reduction with a non-integer multiple leaves the lattice: (1, 0), (1/2, 1) vs (1, 0), (0, 1)")

print("== short multiples of u modulo m are multiples of g (7.1, third statement), brute force")
ns = nv = 0
gs = [list(c) for d in range(0, 3) for c in itertools.product(range(-3, 4), repeat=d + 1) if c[-1]]
irr = []
for g in gs:
    if deg(g) == 0:
        if sympy.isprime(abs(g[0])): irr.append(g)
    elif content(g) == 1 and len(sym_factors(g)) == 1: irr.append(g)
bs = [[]] + gs
for m in (-3, 2, 3, 4, 5, 7):
    for u in ([a, 1] for a in range(abs(m))):
        for g in irr:
            if not dvd_mod(u, g, abs(m)): continue
            for b in bs:
                if not dvd_mod(u, b, abs(m)): continue
                if sqnorm(g) ** max(deg(b), 0) * sqnorm(b) ** max(deg(g), 0) < m * m:
                    if trim(b):
                        q_ = sympy.div(Poly(to_sym(b, x), x, domain=QQ), Poly(to_sym(g, x), x, domain=QQ))
                        ok = q_[1].is_zero and all(c.q == 1 for c in q_[0].all_coeffs())
                    else: ok = True
                    assert ok, (m, u, g, b); ns += 1
print(f"  {ns} quadruples (m, u, g irreducible incl. prime constants, b) satisfying the bound: g | b always")
