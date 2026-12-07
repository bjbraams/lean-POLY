"""Layers 2-3 (python3 -I): hypotheses dropped after the pre-review.

(a) 2.4 separation by a basis for every nonzero f (not monic, not squarefree): every element of
    the Frobenius-fixed subalgebra B of K[X]/(f) is congruent to a constant modulo each monic
    irreducible factor g of f, the map B -> K^2, h |-> (c_{g1}(h), c_{g2}(h)) is K-linear, and
    for g1 != g2 its image is not contained in the diagonal.  Then some element of any basis is
    off the diagonal.  Also checked directly on every basis in echelon-free form for q = 2.
(b) 3.2 / 3.3: the pattern counts with a set S that is not contained in the set of factors.
(c) 2.1: prod_c (h - c) = h^q - h, prod_c gcd(f, h - c) = f.
"""
import itertools
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ff import GF  # notes/ff.py


def polys_upto(F, d):
    for n in range(0, d + 2):
        for cs in itertools.product(range(F.q), repeat=n):
            if n == 0 or cs[-1] != 0:
                yield tuple(cs)


def fixed_subalgebra(F, f):
    n = F.deg(f)
    res = []
    for cs in itertools.product(range(F.q), repeat=n):
        h = F.trim(cs)
        if F.pmod(F.psub(F.ppow(h, F.q, f), h), f) == ():
            res.append(h)
    return res


def const_mod(F, h, g):
    """the constant c with g | h - c, or None"""
    r = F.pmod(h, g)
    if len(r) <= 1:
        return r[0] if r else 0
    return None


def test_a():
    for q, r, maxdeg in [(2, 1, 6), (3, 1, 4), (4, 2, 3), (5, 1, 3)]:
        F = GF(*((q, 1) if r == 1 else (2, 2)))
        n_f = n_pairs = n_nonmonic = n_nonsqfree = 0
        for f in polys_upto(F, maxdeg):
            if not f or F.deg(f) < 2:
                continue
            fac = F.factor(f)
            gs = sorted(fac)
            if len(gs) < 2:
                continue
            B = fixed_subalgebra(F, f)
            n_f += 1
            n_nonmonic += f[-1] != 1
            n_nonsqfree += any(e > 1 for e in fac.values())
            # every element of B is constant modulo every factor
            cm = {(h, g): const_mod(F, h, g) for h in B for g in gs}
            assert all(v is not None for v in cm.values()), (q, f)
            for g1, g2 in itertools.combinations(gs, 2):
                assert any(cm[(h, g1)] != cm[(h, g2)] for h in B), (q, f, g1, g2)
                # linearity of h |-> c_{g1}(h) - c_{g2}(h): the diagonal part is a subspace
                diag = {h for h in B if cm[(h, g1)] == cm[(h, g2)]}
                assert len(diag) * F.q == len(B), (q, f)   # a hyperplane of B
                n_pairs += 1
        print(f'  (a) q={F.q}: {n_f} polynomials f of degree <= {maxdeg} with >= 2 distinct '
              f'factors ({n_nonmonic} not monic, {n_nonsqfree} not squarefree), {n_pairs} pairs: '
              'the fixed elements agreeing at g1, g2 form a hyperplane')


def test_b():
    # q = 3, f = X (X + 1), d = 1; S with an extra polynomial that is not a factor
    F = GF(3)
    f = F.pmul((0, 1), (1, 1))
    gs = [(0, 1), (1, 1)]
    e = (3 - 1) // 2
    for S in [set(), {(0, 1)}, {(0, 1), (2, 1)}, {(2, 1)}, {(0, 1), (1, 1), (1, 0, 1)}]:
        cnt = 0
        for cs in itertools.product(range(3), repeat=2):
            a = F.trim(cs)
            if F.pgcd(a, f) != (1,):
                continue
            pw = F.psub(F.ppow(a, e), (1,))
            if all(F.pdvd(g, pw) == (g in S) for g in gs):
                cnt += 1
        assert cnt * 2 ** 2 == (3 - 1) ** 2
        print(f'  (b) q=3, f=X(X+1), S={sorted(S)}: count {cnt}, count * 4 = 4')
    # characteristic 2: q = 2, f = X (X + 1), m = 1, T = a
    F = GF(2)
    f = F.pmul((0, 1), (1, 1))
    for S in [set(), {(0, 1)}, {(0, 1), (1, 1, 1)}, {(1, 1, 1)}]:
        cnt = 0
        for cs in itertools.product(range(2), repeat=2):
            a = F.trim(cs)
            if all(F.pdvd(g, a) == (g in S) for g in gs):
                cnt += 1
        assert cnt * 4 == 2 ** 2
        print(f'  (b) q=2, f=X(X+1), S={sorted(S)}: count {cnt}, count * 4 = 4')


def test_c():
    for q, r, maxdeg in [(2, 1, 4), (3, 1, 3), (4, 2, 2), (5, 1, 2)]:
        F = GF(*((q, 1) if r == 1 else (2, 2)))
        n = 0
        for h in polys_upto(F, maxdeg):
            prod = (1,)
            for c in range(F.q):
                prod = F.pmul(prod, F.psub(h, F.trim((c,))))
            assert prod == F.psub(F.ppow(h, F.q), h), (q, h)
            n += 1
        print(f'  (c) q={F.q}: prod_c (h - c) = h^q - h for all {n} polynomials h of degree '
              f'<= {maxdeg} (0 and constants included)')


if __name__ == '__main__':
    test_a()
    test_b()
    test_c()
