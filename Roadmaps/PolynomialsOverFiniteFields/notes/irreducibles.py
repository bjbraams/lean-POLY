"""Layer 1-2 checks: the product formula for X^(q^n) - X, Gauss's identity, the bounds and the
asymptotics for N_q(n), and the factorization of irreducible polynomials over F_(q^k)."""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ff import GF, mobius, divisors, gcd

FIELDS = [(2, 1), (3, 1), (2, 2), (5, 1), (7, 1), (2, 3), (3, 2)]
NMAX = {2: 8, 3: 5, 4: 4, 5: 3, 7: 3, 8: 2, 9: 2}

print("== N_q(n) by enumeration, Gauss identity and Moebius formula")
Ncache = {}
for (p, r) in FIELDS:
    F = GF(p, r); q = F.q
    N = {n: len(F.monic_irreducibles(n)) for n in range(1, NMAX[q] + 1)}
    N[0] = 0
    Ncache[q] = N
    for n in range(1, NMAX[q] + 1):
        assert sum(d * N[d] for d in divisors(n)) == q ** n
        assert n * N[n] == sum(mobius(d) * q ** (n // d) for d in divisors(n))
    print(f"q={q}: N(1..)={[N[n] for n in range(1, NMAX[q] + 1)]}")

print("== product formula X^(q^n)-X = prod_{d|n} prod_{g monic irr deg d} g")
for (p, r) in FIELDS:
    F = GF(p, r); q = F.q
    for n in range(1, NMAX[q] + 1):
        if q ** n > 300:
            continue
        prod = (1,)
        for d in divisors(n):
            for g in F.monic_irreducibles(d):
                prod = F.pmul(prod, g)
        lhs = F.psub(F.X_pow(q ** n), (0, 1))
        assert prod == lhs, (q, n)
    print(f"q={q}: product formula ok for q^n <= 300")
F = GF(2)
print("n=0: X^(q^0) - X =", F.psub(F.X_pow(1), (0, 1)), "(zero polynomial) vs empty product 1")

print("== bounds")
worst_ratio = []
for q, N in Ncache.items():
    for n in range(0, max(N) + 1):
        Nn = N[n]
        assert n * Nn <= q ** n
        assert q ** n < n * Nn + 2 * q ** (n // 2), (q, n)
        assert q ** n - 2 * q ** (n / 2) <= n * Nn + 1e-9
        if n >= 1:
            assert q ** n <= 2 * n * Nn, (q, n)
        if n >= 1 and q ** n == 2 * n * Nn:
            print(f"  equality q^n = 2 n N(n) at q={q}, n={n}")
        if n >= 1:
            worst_ratio.append((abs(n * Nn / q ** n - 1) - 2 * q ** (-n / 2), q, n))
print("  n=0: q^0 = 1 > 2*0*N(0) = 0, so q^n <= 2 n N(n) needs n >= 1")
print("  max of |nN/q^n - 1| - 2 q^(-n/2) over the table:", max(worst_ratio)[0])
# the source's p_n >= 1/(2n) for q^n >= 16; we check q^n <= 2 n N for all n >= 1 also via the
# Moebius formula for larger q and n
for q in [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 25, 27, 32, 49, 64, 81, 125, 128]:
    for n in range(1, 41):
        nN = sum(mobius(d) * q ** (n // d) for d in divisors(n))
        assert nN <= q ** n < nN + 2 * q ** (n // 2)
        assert q ** n <= 2 * nN, (q, n)
        assert (q ** n - nN) ** 2 <= 4 * q ** n  # q^n - 2 q^(n/2) <= nN, exactly
print("  bounds verified by the Moebius formula for 18 prime powers q <= 128 and n <= 40")

print("== uniform asymptotics: max |nN/q^n - 1| over q^n >= M")
for M in [10, 100, 10 ** 4, 10 ** 8]:
    worst = 0
    for q in [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 25, 27, 32, 49, 64, 81, 125, 128]:
        for n in range(1, 60):
            if q ** n >= M:
                nN = sum(mobius(d) * q ** (n // d) for d in divisors(n))
                worst = max(worst, abs(nN / q ** n - 1))
    print(f"  M={M}: {worst:.3e}  (bound 2/sqrt(M) = {2 / math.sqrt(M):.3e})")

print("== factorization of irreducible f of degree m over F_(q^k): orbits of x -> x^(q^k)")
# roots of f live in F_(q^m); work inside a big field E = F_(p^R) containing F_(q^(mk)) is not
# needed: the factor degrees over F_(q^k) are the orbit lengths of x -> x^(q^k) on the roots of f
# in F_(q^m).  We verify the orbit description directly inside E = GF(p, r*m).
for (p, r, m) in [(2, 1, 2), (2, 1, 3), (2, 1, 4), (2, 1, 6), (3, 1, 2), (3, 1, 3), (2, 2, 2),
                  (2, 2, 3), (2, 3, 2), (5, 1, 2)]:
    q = p ** r
    E = GF(p, r * m)
    F = GF(p, r)
    # embed F into E: F's elements are the x in E with x^q = x
    sub = [x for x in E.elems if E.pw(x, q) == x]
    assert len(sub) == q
    # pick irreducible f over F of degree m: minimal polynomial of a generator of E^x over F
    gen = next(x for x in E.elems if E.order(x) == E.q - 1)
    roots = []
    y = gen
    while y not in roots:
        roots.append(y)
        y = E.pw(y, q)
    assert len(roots) == m
    for k in range(1, 9):
        seen, lens = set(), []
        for x in roots:
            if x in seen:
                continue
            orb, y = [], x
            while y not in orb:
                orb.append(y)
                y = E.pw(y, q ** k)
            seen |= set(orb)
            lens.append(len(orb))
        d = gcd(k, m)
        assert sorted(lens) == [m // d] * d, (p, r, m, k, lens)
print("  factor degrees over F_(q^k) are gcd(k,m) copies of m/gcd(k,m): verified for",
      "q in {2,3,4,5,8}, m <= 6, k <= 8")

print("== direct factorization over F_4 of the irreducible quadratics and quartics of F_2[X]")
F2, F4 = GF(2), GF(2, 2)
for m in [2, 3, 4]:
    for f in F2.monic_irreducibles(m):
        fac = F4.factor(f)   # coefficients 0,1 are the same elements in F4
        degs = sorted(F4.deg(g) for g, e in fac.items() for _ in range(e))
        d = gcd(2, m)
        assert degs == [m // d] * d and all(e == 1 for e in fac.values()), (f, fac)
print("  over F_4: X^2+X+1 splits into two linear factors; cubics stay irreducible;",
      "quartics split into two quadratics; all factors distinct")
