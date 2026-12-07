"""Checks for 1.0 (the squarefree part over a perfect field of characteristic p).

Exhaustive over GF(2), GF(3), GF(4), GF(5) and small degrees, with the zero polynomial and the
constants, in the conventions of the Lean statements: gcd is monic, gcd 0 0 = 0, f / 0 = 0,
normalizedFactors 0 = 0, natDegree 0 = 0.
"""
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from functools import reduce
from ff import GF


def all_polys(F, maxdeg):
    yield ()
    for d in range(0, maxdeg + 1):
        for cs in itertools.product(range(F.q), repeat=d + 1):
            if cs[-1]:
                yield tuple(cs)


def deriv(F, f):
    res = []
    for i in range(1, len(f)):
        c = 0
        for _ in range(i % F.p):
            c = F.add[c][f[i]]
        res.append(c)
    return F.trim(res)


def gcd(F, f, g):          # Lean: monic gcd, gcd 0 0 = 0
    return F.pgcd(f, g)


def div(F, f, g):          # Lean: f / 0 = 0
    return F.pdivmod(f, g)[0] if g else ()


def prod(F, fs):
    return reduce(F.pmul, fs, (1,))


def scal(F, c, f):
    return F.trim([F.mul[c][x] for x in f])


def factors(F, f):         # normalizedFactors as a dict; empty for 0 and constants
    return F.factor(f) if len(f) > 1 else {}


def proot(F, f):
    """contract p f with p-th roots of the coefficients (a^(q/p))."""
    return F.trim([F.pw(f[i], F.q // F.p) for i in range(0, len(f), F.p)])


def check_field(p, r, maxdeg):
    F = GF(p, r)
    n = dict(polys=0, der0=0, T1=0, T2=0, cnt=0, rad=0)
    # p-th powers of all polynomials of degree <= maxdeg // p (and of 0)
    pth = {F.ppow(h, p) for h in all_polys(F, maxdeg // p)}
    t2_zero_fails = False
    for f in all_polys(F, maxdeg):
        n['polys'] += 1
        df = deriv(F, f)
        # API: f' = 0 iff f is a p-th power, with the explicit root
        assert (df == ()) == (f in pth), f
        if df == ():
            n['der0'] += 1
            assert F.ppow(proot(F, f), p) == f, f
        fac = factors(F, f)
        lc = f[-1] if f else 0
        u = gcd(F, f, df)
        v = div(F, f, u)
        # T1: f / gcd(f, f') = C lc * prod of the factors of multiplicity not divisible by p
        rhs = scal(F, lc, prod(F, [g for g, e in fac.items() if e % p]))
        assert v == rhs, (f, v, rhs)
        n['T1'] += 1
        # multiplicities in gcd(f, f')
        if f:
            ufac = factors(F, u)
            for g, e in fac.items():
                assert ufac.get(g, 0) == (e if e % p == 0 else e - 1), (f, g)
            assert set(ufac) <= set(fac)
            n['cnt'] += 1
        # T2: u / gcd(u, v^(deg f)) = prod of g^e over the factors with p | e
        nd = max(len(f) - 1, 0)
        w = div(F, u, gcd(F, u, F.ppow(v, nd)))
        rhs2 = prod(F, [F.ppow(g, e) for g, e in fac.items() if e % p == 0])
        if f:
            assert w == rhs2, (f, w, rhs2)
            n['T2'] += 1
            # prose: v squarefree, w' = 0, the root h of w, radical f = monic(v) * radical(h)
            assert all(e == 1 for e in factors(F, v).values())
            assert deriv(F, w) == ()
            h = proot(F, w)
            assert F.ppow(h, p) == w and (len(h) - 1) * p <= nd
            hfac = factors(F, h)
            assert hfac == {g: e // p for g, e in fac.items() if e % p == 0}
            assert set(factors(F, v)) | set(hfac) == set(fac)
            assert not (set(factors(F, v)) & set(hfac))
            n['rad'] += 1
        else:
            t2_zero_fails = (w != rhs2)
    print(f"GF({F.q}), degree <= {maxdeg}: {n['polys']} polynomials (with 0 and constants); "
          f"f' = 0 for {n['der0']}, each a p-th power with the explicit root; "
          f"T1 holds for {n['T1']}; multiplicities in gcd(f, f') for {n['cnt']}; "
          f"T2 holds for {n['T2']} nonzero; T2 fails for f = 0: {t2_zero_fails}")
    return F


def sqfree_part(F, f):
    """Squarefree part by the recursion of vzGG Exercise 14.27 (f nonzero)."""
    p = F.p
    res = (1,)
    while len(f) > 1:
        u = gcd(F, f, deriv(F, f))
        v = div(F, f, u)
        res = F.pmul(res, F.pgcd(v, ()))
        w = div(F, u, gcd(F, u, F.ppow(v, len(f) - 1)))
        f = proot(F, w)
    return res


def show(F, f):
    names = []
    for i, c in enumerate(f):
        if c:
            names.append((str(c) if (c != 1 or i == 0) else '') + ('X' if i else '')
                         + (f'^{i}' if i > 1 else ''))
    return ' + '.join(reversed(names)) if names else '0'


if __name__ == '__main__':
    fields = {}
    for (p, r, md) in [(2, 1, 10), (3, 1, 7), (2, 2, 5), (5, 1, 5)]:
        fields[p ** r] = check_field(p, r, md)

    # the recursion computes the radical
    for q, md in [(2, 9), (3, 6), (4, 4), (5, 5)]:
        F = fields[q]; cnt = 0
        for f in all_polys(F, md):
            if f:
                assert sqfree_part(F, f) == prod(F, list(factors(F, f))), f
                cnt += 1
        print(f"GF({q}): recursion gives the product of the distinct factors for {cnt} nonzero f")

    print("\nConcrete values")
    F2, F3 = fields[2], fields[3]
    def report(F, name, f):
        df = deriv(F, f); u = gcd(F, f, df); v = div(F, f, u)
        w = div(F, u, gcd(F, u, F.ppow(v, len(f) - 1)))
        print(f"GF({F.q}), f = {name}: f' = {show(F, df)}; gcd(f, f') = {show(F, u)}; "
              f"f/gcd = {show(F, v)}; w = {show(F, w)}; p-th root of w = {show(F, proot(F, w))}")
    report(F2, "X^2 + 1", (1, 0, 1))
    report(F2, "X^4 + X^2 + 1", (1, 0, 1, 0, 1))
    report(F3, "X^3 - 1", (2, 0, 0, 1))
    report(F3, "X^6 + X^3", (0, 0, 0, 1, 0, 0, 1))
    report(F3, "X (X + 1)^3", F3.pmul((0, 1), F3.ppow((1, 1), 3)))
    report(F3, "2 X^2 (X + 1)^3 (X + 2)^4",
           scal(F3, 2, prod(F3, [F3.ppow((0, 1), 2), F3.ppow((1, 1), 3), F3.ppow((2, 1), 4)])))
    report(fields[5], "3", (3,))
    # vzGG Exercise 14.27 (iv): f = a b^2 c^2 d^6 e^8 over GF(2)
    a, b, c, d, e = (0, 1), (1, 1), (1, 1, 1), (1, 1, 0, 1), (1, 0, 1, 1)
    assert all(F2.is_irreducible(x) for x in (a, b, c, d, e))
    f = prod(F2, [a, F2.ppow(b, 2), F2.ppow(c, 2), F2.ppow(d, 6), F2.ppow(e, 8)])
    u = gcd(F2, f, deriv(F2, f)); v = div(F2, f, u)
    w = div(F2, u, gcd(F2, u, F2.ppow(v, len(f) - 1)))
    assert v == a and w == prod(F2, [F2.ppow(b, 2), F2.ppow(c, 2), F2.ppow(d, 6), F2.ppow(e, 8)])
    assert proot(F2, w) == prod(F2, [b, c, F2.ppow(d, 3), F2.ppow(e, 4)])
    assert sqfree_part(F2, f) == prod(F2, [a, b, c, d, e])
    print(f"GF(2), f = a b^2 c^2 d^6 e^8 of degree {len(f) - 1}: v = a, w = b^2 c^2 d^6 e^8, "
          f"root = b c d^3 e^4, squarefree part = a b c d e")

    # negative control: GF(p)(t), f = X^p - t. Coefficients are polynomials in t over GF(p).
    # f' = 0, so gcd(f, f') = f and f / gcd = 1, while f is irreducible (Eisenstein at t) of
    # multiplicity 1; and f = h^p would need a p-th root of t: p * deg(a) = 1 + p * deg(b).
    for p in (2, 3, 5):
        coeffs = [0] * (p + 1); coeffs[p] = 1          # X^p (the constant term -t is killed)
        dcoeffs = [(i * coeffs[i]) % p for i in range(1, p + 1)]
        assert not any(dcoeffs)
        assert all((p * da) != 1 + p * db for da in range(50) for db in range(50))
    print("GF(p)(t), p = 2, 3, 5: (X^p - t)' = 0, f / gcd(f, f') = 1, not the product X^p - t "
          "of the factors of multiplicity 1; t has no p-th root")
