"""Layer 5 checks: q-polynomials over F = F_(q^m) inside a larger field E = F_(q^s):
additivity, F_q-linearity, roots form a subspace, multiplicity = natTrailingDegree,
subspace polynomials (and their q^k-th powers) are q-polynomials, permutation criterion,
composition."""
import sys, os, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ff import GF

def is_lin(q, f):
    def is_qpow(n):
        x = 1
        while x < n:
            x *= q
        return x == n
    return all(c == 0 or is_qpow(n) for n, c in enumerate(f))

def mult(E, f, b):
    """root multiplicity of b in f over E"""
    if not f:
        return None
    lin = (E.neg[b], 1)
    k = 0
    while f and E.pdvd(lin, f):
        f = E.pdivmod(f, lin)[0]
        k += 1
    return k

def natTrailing(f):
    return next(i for i, c in enumerate(f) if c)

random.seed(1)
# E = F_(p^s) with subfields: elements of F_(q) are x with x^q = x; F = F_(q^m) are x^(q^m) = x
for (p, s, rq, m) in [(2, 6, 1, 2), (2, 6, 1, 3), (2, 6, 2, 1), (3, 4, 1, 2), (2, 4, 1, 2),
                      (2, 4, 2, 1), (3, 4, 2, 1)]:
    E = GF(p, s); q = p ** rq
    Fq = [x for x in E.elems if E.pw(x, q) == x]
    Fm = [x for x in E.elems if E.pw(x, q ** m) == x]
    assert len(Fq) == q and len(Fm) == q ** m
    stats = dict(lin=0, perm=0)
    for trial in range(400):
        n = random.randint(0, 3)
        while q ** n > 70:
            n -= 1
        coeffs = [random.choice(Fm) if random.random() < 0.7 else 0 for _ in range(n + 1)]
        L = [0] * (q ** n + 1)
        for i, a in enumerate(coeffs):
            L[q ** i] = a
        L = E.trim(L)
        if not L:
            continue
        assert is_lin(q, L)
        stats['lin'] += 1
        # additivity and F_q-linearity on E
        for _ in range(20):
            b, c = random.choice(E.elems), random.choice(E.elems)
            assert E.peval(L, E.add[b][c]) == E.add[E.peval(L, b)][E.peval(L, c)]
            a = random.choice(Fq)
            assert E.peval(L, E.mul[a][b]) == E.mul[a][E.peval(L, b)]
        # roots in E form an F_q-subspace; multiplicity = natTrailingDegree
        roots = [b for b in E.elems if E.peval(L, b) == 0]
        rs = set(roots)
        for b in roots:
            for c in roots:
                assert E.add[b][c] in rs
            for a in Fq:
                assert E.mul[a][b] in rs
            assert mult(E, L, b) == natTrailing(L), (L, b)
        # permutation criterion on F = F_(q^m) (L has coefficients in F)
        valsF = {E.peval(L, x) for x in Fm}
        isperm = len(valsF) == len(Fm) and all(v in set(Fm) for v in valsF)
        only0 = all(x == 0 for x in Fm if E.peval(L, x) == 0)
        assert isperm == only0
        stats['perm'] += isperm
    # subspace polynomials: F_q-subspaces of F spanned by random elements
    for trial in range(60):
        gens = [random.choice(Fm) for _ in range(random.randint(0, 2))]
        U = {0}
        for g in gens:
            U = {E.add[u][E.mul[a][g]] for u in U for a in Fq}
        P = (1,)
        for u in U:
            P = E.pmul(P, (E.neg[u], 1))
        for k in range(0, 2):
            Pk = E.ppow(P, q ** k)
            if len(Pk) > 300:
                continue
            assert is_lin(q, Pk), (U, k)
            assert all(c in set(Fm) for c in Pk)
    # composition of q-polynomials
    for trial in range(60):
        def rnd():
            n = random.randint(0, 2)
            L = [0] * (q ** n + 1)
            for i in range(n + 1):
                L[q ** i] = random.choice(Fm)
            return E.trim(L)
        A, B = rnd(), rnd()
        comp = ()
        for i, a in enumerate(A):
            if a:
                comp = E.padd(comp, E.pmul((a,), E.ppow(B, i)))
        assert is_lin(q, comp)
    print(f"E=F_{p}^{s}, q={q}, m={m}: {stats['lin']} q-polynomials ({stats['perm']} permuting F_q^m):",
          "additivity, linearity, subspace of roots, multiplicity = natTrailingDegree,",
          "permutation criterion, subspace polynomials and their q-th powers, composition: ok")

# negative control: a polynomial additive over F_p but not F_q-linear: X^p over F_(q), q = p^2
E = GF(2, 4); q = 4
L = (0, 0, 1)  # X^2, a 2-polynomial but not a 4-polynomial
Fq = [x for x in E.elems if E.pw(x, q) == x]
bad = [(a, b) for a in Fq for b in E.elems if E.peval(L, E.mul[a][b]) != E.mul[a][E.peval(L, b)]]
print("negative control: X^2 over F_16 is additive but not F_4-linear, e.g. (a, beta) =", bad[0],
      "; is_lin(4, X^2) =", is_lin(4, L))
