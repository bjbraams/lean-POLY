"""Layer 4 checks: permutation polynomials, Hermite's criterion (both forms), Lemma 7.3, the
character criterion, monomials, Theorem 7.10, Theorem 7.11, Dickson polynomials, q!."""
import sys, os, itertools, cmath, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ff import GF, gcd

def is_perm(F, f):
    return len({F.peval(f, c) for c in F.elems}) == F.q

def reduce_mod(F, f):
    return F.pmod(f, F.psub(F.X_pow(F.q), (0, 1)))

def deg(F, f):
    return len(f) - 1  # -1 for zero polynomial (degree "bot")

def hermite(F, f, with_p_restriction=True):
    q, p = F.q, F.p
    roots = [c for c in F.elems if F.peval(f, c) == 0]
    if len(roots) != 1:
        return False
    for t in range(1, q - 1):
        if with_p_restriction and t % p == 0:
            continue
        if deg(F, reduce_mod(F, F.ppow(f, t))) > q - 2:
            return False
    return True

def hermite2(F, f):
    q, p = F.q, F.p
    if deg(F, reduce_mod(F, F.ppow(f, q - 1))) != q - 1:
        return False
    for t in range(1, q - 1):
        if t % p == 0:
            continue
        if deg(F, reduce_mod(F, F.ppow(f, t))) > q - 2:
            return False
    return True

def powersum_crit(F, a):
    q = F.q
    for t in range(0, q - 1):
        s = 0
        for c in F.elems:
            s = F.add[s][F.pw(a[c], t)]
        if s != 0:
            return False
    s = 0
    for c in F.elems:
        s = F.add[s][F.pw(a[c], q - 1)]
    return s != 0

def addchars(F):
    """all additive characters of F_q = (Z/p)^r as dicts element -> complex"""
    p, r = F.p, F.r
    def vec(a):
        return [(a // p ** i) % p for i in range(r)]
    chars = []
    for w in itertools.product(range(p), repeat=r):
        chars.append({a: cmath.exp(2j * math.pi * sum(x * y for x, y in zip(w, vec(a))) / p)
                      for a in F.elems})
    return chars  # first one (w = 0) is trivial

def char_crit(F, f, chars):
    vals = [F.peval(f, c) for c in F.elems]
    return all(abs(sum(psi[v] for v in vals)) < 1e-9 for psi in chars[1:])

for (p, r) in [(2, 1), (3, 1), (2, 2), (5, 1), (7, 1), (2, 3), (3, 2)]:
    F = GF(p, r); q = F.q
    chars = addchars(F)
    # all polynomials of degree < q if q <= 5, else a random sample plus all of degree <= 3
    import random
    random.seed(q)
    if q <= 5:
        polys = [F.trim(c) for c in itertools.product(range(q), repeat=q)]
    else:
        polys = [F.trim(tuple(random.randrange(q) for _ in range(q))) for _ in range(3000)]
        polys += [F.trim(c) for c in itertools.product(range(q), repeat=4)]
        # make sure some permutation polynomials are included: compositions of linear maps
        # with x^k, k coprime to q-1
        for k in range(1, q):
            if gcd(k, q - 1) == 1:
                for a in range(1, q):
                    for b in range(q):
                        polys.append(F.padd(F.pmul((a,), F.X_pow(k)), (b,)))
    nperm = 0
    for f in polys:
        P = is_perm(F, f)
        nperm += P
        assert P == hermite(F, f), f
        assert P == hermite2(F, f), f
        assert P == powersum_crit(F, [F.peval(f, c) for c in F.elems]), f
        assert P == char_crit(F, f, chars), f
        # modByMonic invariance
        assert P == is_perm(F, reduce_mod(F, f))
        # Corollary 7.5
        d = deg(F, f)
        if d > 1 and (q - 1) % d == 0:
            assert not P
    if q <= 5:
        assert nperm == math.factorial(q), (q, nperm)
    # high-degree polynomials too (degree >= q): reduction invariance and Hermite
    for _ in range(300):
        f = F.trim(tuple(random.randrange(q) for _ in range(2 * q + 1)))
        P = is_perm(F, f)
        assert P == hermite(F, f) == hermite2(F, f) == is_perm(F, reduce_mod(F, f))
    # degree-one polynomials
    for a in range(1, q):
        for b in range(q):
            assert is_perm(F, (b, a))
    # monomials
    for k in range(0, 3 * q):
        P = is_perm(F, F.X_pow(k))
        if k >= 1:
            assert P == (gcd(k, q - 1) == 1), (q, k)
        else:
            assert not P and (gcd(0, q - 1) == 1) == (q == 2)
    # Theorem 7.10: X^r g(X^s)^((q-1)/s)
    cnt710 = 0
    for r_ in range(0, q + 2):
        for s in [s for s in range(1, q) if (q - 1) % s == 0]:
            for gco in itertools.product(range(q), repeat=2):
                g = F.trim(gco)
                gs = F.trim(sum(([c] + [0] * (s - 1) for c in g), [])) if g else ()
                if not all(F.peval(gs, c) != 0 for c in F.elems if c != 0):
                    continue
                f = F.pmul(F.X_pow(r_), F.ppow(gs, (q - 1) // s))
                if r_ >= 1 and gcd(r_, q - 1) == 1:
                    assert is_perm(F, f), (q, r_, s, g)
                    cnt710 += 1
                if r_ == 0 and gcd(0, q - 1) == 1 and not is_perm(F, f):
                    neg710 = (q, s, g)
    # Theorem 7.11 for odd q
    if p != 2:
        sq = {F.mul[c][c] for c in F.elems if c}
        def eta(x):
            return 0 if x == 0 else (1 if x in sq else -1)
        for a in F.elems:
            f = F.padd(F.X_pow((q + 1) // 2), (0, a))
            a2m1 = F.add[F.mul[a][a]][F.neg[1]]
            assert is_perm(F, f) == (eta(a2m1) == 1), (q, a)
    # Dickson D_k(x, a): D_0 = 2, D_1 = x, D_{k+2} = x D_{k+1} - a D_k
    for a in F.elems:
        Dm, D = (F.add[1][1],) if F.add[1][1] else (), (0, 1)
        Ds = [F.trim(Dm), D]
        for k in range(2, 40):
            Ds.append(F.psub(F.pmul((0, 1), Ds[-1]), F.pmul((a,), Ds[-2])))
        for k in range(0, 40):
            P = is_perm(F, Ds[k])
            if a != 0:
                assert P == (gcd(k, q * q - 1) == 1), (q, a, k)
            elif k >= 1:
                assert P == (gcd(k, q - 1) == 1)
    print(f"q={q}: {len(polys)} polynomials; perm <-> Hermite (7.4) <-> Hermite (7.6) <->",
          "power sums (7.3) <-> characters (7.7) <-> reduced form; Cor. 7.5; degree one;",
          "monomials (k = 0 fails: X^0 = 1); Thm 7.10 instances:", cnt710,
          "; Thm 7.11" if p != 2 else "", "; Dickson k < 40, all a != 0",
          f"; #perm of degree < q = q! = {math.factorial(q)}" if q <= 5 else "")
print("negative controls: a = 0 in Dickson gives X^k (q=2, k=3: X^3 permutes F_2 though",
      "gcd(3, q^2-1) = 3); r = 0 in Thm 7.10 fails at", neg710 if 'neg710' in dir() else None)
F = GF(2)
print("  check q=2,k=3,a=0:", is_perm(F, F.X_pow(3)), gcd(3, 3))
