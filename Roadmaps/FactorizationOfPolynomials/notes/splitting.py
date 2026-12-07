"""Checks for Layers 2-3: separation by a basis of the Berlekamp subalgebra, equal-degree
splitting for odd q (signs, equidistribution, proportion of proper splittings, number of coprime
residues) and the trace variant in characteristic 2."""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from functools import reduce
from ff import GF

random.seed(2)
X = (0, 1)

def prod(F, fs): return reduce(F.pmul, fs, (1,))
def const(c): return (c,) if c else ()
def residues(F, n):
    for cs in itertools.product(range(F.q), repeat=n):
        yield F.trim(cs)
def coprime(F, a, f): return F.pgcd(a, f) == (1,)

def products_equal_degree(F, d, rmax):
    irr = F.monic_irreducibles(d)
    for r in range(0, rmax + 1):
        for sub in itertools.combinations(irr, r):
            yield list(sub)

def nullspace_basis(F, f):
    """a basis of {h : deg h < n, f | h^q - h} over F_q (brute force: spanning set reduced)"""
    n = F.deg(f)
    B = [h for h in residues(F, n) if F.pmod(F.psub(F.ppow(h, F.q, f), h), f) == ()]
    basis = []; span = {()}
    for h in B:
        if h not in span:
            basis.append(h)
            span = {F.padd(s, tuple(F.mul[c][x] for x in h)) if c else s for s in span for c in range(F.q)}
            span = {F.trim(s) for s in span}
    assert len(span) == len(B)
    return basis

print("== separation by a basis of the Berlekamp subalgebra")
for (p, r, degs) in [(2, 1, [(1, 1, 2), (1, 2, 3), (2, 3)]), (3, 1, [(1, 1, 1), (1, 2), (2, 2)]), (5, 1, [(1, 1, 1), (1, 2)])]:
    F = GF(p, r); cnt = 0
    for ds in degs:
        for _ in range(4):
            fac = []
            for d in ds:
                g = random.choice([u for u in F.monic_irreducibles(d) if u not in fac])
                fac.append(g)
            f = prod(F, fac)
            basis = nullspace_basis(F, f)
            assert len(basis) == len(fac)
            for g1, g2 in itertools.combinations(fac, 2):
                ok = False
                for h in basis:
                    c1 = [c for c in range(F.q) if F.pdvd(g1, F.psub(h, const(c)))]
                    c2 = [c for c in range(F.q) if F.pdvd(g2, F.psub(h, const(c)))]
                    assert len(c1) == 1 and len(c2) == 1
                    ok = ok or c1 != c2
                assert ok; cnt += 1
    print(f"  F_{F.q}: {cnt} pairs of factors separated")

print("== equal-degree splitting, q odd")
for (p, r, cases) in [(3, 1, [(1, 3), (2, 3)]), (5, 1, [(1, 3), (2, 2)]), (7, 1, [(1, 3)]), (3, 2, [(1, 3)])]:
    F = GF(p, r); q = F.q
    for d, rmax in cases:
        e = (q ** d - 1) // 2
        # exactly one of g | a^e - 1, g | a^e + 1 for g irreducible of degree d, g not dividing a
        nx = 0
        for g in F.monic_irreducibles(d)[:6]:
            for a in list(residues(F, d + 1))[:300]:
                if not F.pdvd(g, a):
                    ae = F.ppow(a, e, g)
                    assert (F.pmod(F.psub(ae, (1,)), g) == ()) != (F.pmod(F.padd(ae, (1,)), g) == ()); nx += 1
        nf = 0; tested_r = set()
        allprods = list(products_equal_degree(F, d, rmax))
        random.shuffle(allprods)
        for fac in allprods[:40] + [[]] + [x for x in allprods if len(x) == 1][:2]:
            f = prod(F, fac); n = F.deg(f); rr = len(fac)
            if q ** n > 20000: continue
            cop = [a for a in residues(F, n) if coprime(F, a, f)]
            want = 1
            for g in fac: want *= q ** F.deg(g) - 1
            assert len(cop) == want
            pattern = {}
            proper = 0
            for a in cop:
                ae = F.ppow(a, e, f) if n > 0 else ()
                P = F.psub(ae, (1,))
                S = frozenset(i for i, g in enumerate(fac) if F.pdvd(g, P))
                pattern[S] = pattern.get(S, 0) + 1
                gg = F.pgcd(P, f)
                assert gg == prod(F, [fac[i] for i in S])
                if gg != (1,) and gg != f: proper += 1
            for k in range(rr + 1):
                for S in itertools.combinations(range(rr), k):
                    assert pattern.get(frozenset(S), 0) * 2 ** rr == len(cop)
            assert proper * 2 ** max(rr - 1, 0) == (2 ** max(rr - 1, 0) - 1) * len(cop)
            nf += 1; tested_r.add(rr)
        print(f"  F_{q}, d = {d}: xor on {nx} pairs; equidistribution and proportion on {nf} products, r in {sorted(tested_r)}")
# control: q even, (q^d - 1)/2 rounds down and the sign dichotomy fails
F = GF(2, 2); g = (2, 1, 1) if F.is_irreducible((2, 1, 1)) else F.monic_irreducibles(2)[0]
d = 2; e = (F.q ** d - 1) // 2
bad = [a for a in residues(F, 2) if a and not F.pdvd(g, a)
       and F.pmod(F.psub(F.ppow(a, e, g), (1,)), g) != ()]
print(f"control F_4, g = {g}, e = {e}: {len(bad)} of 15 units a with a^e != 1 = -1 (no dichotomy)")
# control: factors of different degrees, F_3, f = X (X^2 + 1), d = 2
F = GF(3); fac = [(0, 1), (1, 0, 1)]; f = prod(F, fac); e = (3 ** 2 - 1) // 2
pat = {}
for a in residues(F, 3):
    if coprime(F, a, f):
        P = F.psub(F.ppow(a, e, f), (1,))
        S = frozenset(i for i, g in enumerate(fac) if F.pdvd(g, P)); pat[S] = pat.get(S, 0) + 1
print("control F_3, f = X (X^2 + 1), exponent (3^2 - 1)/2 = 4: pattern counts", sorted((sorted(k), v) for k, v in pat.items()))

print("== trace splitting in characteristic 2")
def T(F, a, m, f):
    acc = (); t = F.pmod(a, f)
    for i in range(m):
        acc = F.padd(acc, t); t = F.pmod(F.pmul(t, t), f)
    return acc
for (r, cases) in [(1, [(1, 2), (2, 1), (3, 2), (4, 2)]), (2, [(1, 3), (2, 2)]), (3, [(1, 3)])]:
    F = GF(2, r); q = F.q
    for d, rmax in cases:
        m = r * d; nf = 0
        allprods = list(products_equal_degree(F, d, rmax)); random.shuffle(allprods)
        for fac in allprods[:30] + [[]]:
            f = prod(F, fac); n = F.deg(f); rr = len(fac)
            if q ** n > 20000: continue
            pattern = {}
            for a in residues(F, n):
                t = T(F, a, m, f)
                S = []
                for i, g in enumerate(fac):
                    z, o = F.pdvd(g, t), F.pdvd(g, F.padd(t, (1,)))
                    assert z != o
                    if z: S.append(i)
                assert F.pgcd(t, f) == prod(F, [fac[i] for i in S])
                pattern[frozenset(S)] = pattern.get(frozenset(S), 0) + 1
            for k in range(rr + 1):
                for S in itertools.combinations(range(rr), k):
                    assert pattern.get(frozenset(S), 0) * 2 ** rr == q ** n
            nf += 1
        print(f"  F_{q}, d = {d}, m = {m}: dichotomy and equidistribution on {nf} products")
# control: wrong length m (m = 2 for a factor of degree 3 over F_2)
F = GF(2); g = (1, 1, 0, 1)
bad = [a for a in residues(F, 3) if not F.pdvd(g, T(F, a, 2, g)) and not F.pdvd(g, F.padd(T(F, a, 2, g), (1,)))]
print(f"control F_2, g = X^3 + X + 1, m = 2: {len(bad)} of 8 residues a with T_2(a) not in F_2 mod g")

print("== coprime residues modulo a squarefree f with factors of arbitrary degrees")
for (p, r, md) in [(2, 1, 6), (3, 1, 4), (2, 2, 3), (5, 1, 3)]:
    F = GF(p, r); q = F.q; cnt = 0
    for cs in itertools.product(range(q), repeat=md):
        for d in range(0, md + 1):
            f = F.trim(list(cs[:d]) + [1])
            if len(f) != d + 1: continue
            fac = F.factor(f)
            if any(e > 1 for e in fac.values()) or q ** d > 3000: continue
            want = 1
            for g in fac: want *= q ** F.deg(g) - 1
            assert sum(1 for a in residues(F, d) if coprime(F, a, f)) == want; cnt += 1
        if cnt > 400: break
    print(f"  F_{q}: {cnt} monic squarefree f, count = prod (q^deg g - 1)")
print("  control f = X^2 over F_2 (not squarefree): 2 coprime residues, not (2 - 1)^2 = 1")
