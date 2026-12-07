# Sync with POLY (be3d095): checks for the two statements whose hypotheses were dropped.
# Run: python3 -I sync-poly.py
# Polynomials over Z are lists of ints, lowest degree first, no trailing zeros.
import itertools, random
from math import gcd
random.seed(7)

def trim(a):
    a = list(a)
    while a and a[-1] == 0: a.pop()
    return a
def red(a, m): return trim([c % m for c in a]) if m != 0 else trim(a)
def add(a, b):
    n = max(len(a), len(b)); return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])
def neg(a): return [-c for c in a]
def sub(a, b): return add(a, neg(b))
def mul(a, b):
    if not a or not b: return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return trim(r)
def divmod_monic(a, h):
    a = list(a); d = len(h) - 1; q = [0] * max(len(a) - d, 0)
    for i in range(len(a) - 1, d - 1, -1):
        c = a[i]; q[i - d] = c
        for j in range(d + 1): a[i - d + j] -= c * h[j]
    return trim(q), trim(a[:d])
def deg(a): return len(a) - 1

# ---- polynomials over F_p (p prime)
def inv(c, p): return pow(c, -1, p)
def monic_p(a, p):
    a = red(a, p)
    return red([c * inv(a[-1], p) for c in a], p) if a else a
def mod_p(a, b, p):   # remainder of a by b over F_p, b != 0
    a = red(a, p); b = monic_p(b, p)
    return red(divmod_monic(a, b)[1], p)
def gcd_p(a, b, p):
    a, b = red(a, p), red(b, p)
    while b: a, b = b, mod_p(a, b, p)
    return monic_p(a, p)
def der(a): return trim([i * a[i] for i in range(1, len(a))])
def squarefree_p(a, p):
    a = red(a, p)
    return bool(a) and gcd_p(a, der(a), p) == [1]

# ---- resultant of g with a monic h: determinant of multiplication by g on Z[X]/(h)
def det(M):
    from fractions import Fraction
    n = len(M); M = [[Fraction(x) for x in r] for r in M]; d = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i] != 0), None)
        if piv is None: return 0
        if piv != i: M[i], M[piv] = M[piv], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n): M[r][c] -= f * M[i][c]
    assert d.denominator == 1
    return int(d)
def norm_mod(g, h):
    d = deg(h)
    if d == 0: return 1
    cols = []
    for i in range(d):
        r = divmod_monic(mul(g, [0] * i + [1]), h)[1]
        cols.append(r + [0] * (d - len(r)))
    return det(cols)
def coprime_mod(g, h, p):
    # h monic: g, h coprime in (Z/p)[X]  iff  the norm of g in (Z/p)[X]/(h) is a unit of Z/p
    N = norm_mod(g, h)
    return abs(N) == 1 if p == 0 else gcd(N, p) == 1

print("== 4.2 exists_hensel_lift_int without primality of p ==")
def lifts(f, h, p, k):
    """All monic h_k of degree deg h, coefficients in [0, p^k), h_k = h mod p, with
    f = g_k h_k mod p^k for some g_k (then g_k = g mod p, because the monic h is not a zero
    divisor modulo p)."""
    d = deg(h); M = p ** k; out = []
    base = [c % p for c in h[:d]]
    for t in itertools.product(range(p ** (k - 1)), repeat=d):
        hk = [base[i] + p * t[i] for i in range(d)] + [1]
        if not red(divmod_monic(f, hk)[1], M): out.append(hk)
    return out
tot = 0; stats = {}
for p in (4, 6, 8, 9, 10, 12, 2, 3, 5):
    n = 0; bad = 0; nonuniq = 0
    for _ in range(400):
        dh = random.choice((1, 1, 2)); dg = random.choice((0, 1, 2))
        h = [random.randrange(-3, 4) for _ in range(dh)] + [1]
        g = trim([random.randrange(-3, 4) for _ in range(dg + 1)])
        if not coprime_mod(g, h, p): continue
        # f = g h + p e, e of any degree: p may divide lc(f), deg f may exceed deg g + deg h
        e = trim([random.randrange(-2, 3) for _ in range(random.choice((0, 1, 2, 4)))])
        f = add(mul(g, h), [p * c for c in e])
        for k in (1, 2, 3):
            if p ** ((k - 1) * dh) > 3000: continue
            L = lifts(f, h, p, k); n += 1
            if len(L) == 0: bad += 1
            if len(L) != 1: nonuniq += 1
    stats[p] = (n, bad, nonuniq); tot += n
    print(f"p = {p:2d}: {n} cases (f, g, h, k), no lift: {bad}, number of lifts mod p^k != 1: {nonuniq}")
    assert bad == 0 and nonuniq == 0
print("total", tot)
# negative control: not coprime
f = [0, 0, 1]                     # X^2 = X * X modulo 2, g = h = X
print("control p = 2, f = X^2, g = h = X (not coprime): monic h_2 mod 4 with h_2 | f:",
      lifts(f, [0, 1], 2, 2))
# README check: p = 6
f, g, h = [8, 3, 1], [1, 1], [2, 1]
assert not red(sub(f, mul(g, h)), 6) and coprime_mod(g, h, 6)
L = lifts(f, h, 6, 2); print("p = 6, f = X^2+3X+8, g = X+1, h = X+2: h_2 mod 36 =", L)
assert L == [[32, 1]] and not red(sub(f, mul([7, 1], [-4, 1])), 36)
# p = 0: C 0 | a  iff a = 0, ZMod 0 = Z: hypothesis is f = g h, lift (g, h) for every k
# (0^0 = 1 for k = 0). p = 1: C 1 divides everything, lift (g, h).
print("p = 0 and p = 1: the pair (g, h) is a lift for every k (C 0 | a iff a = 0; C 1 | a always)")

print("== 4.4 exists_C_pow_dvd_sub_mul_of_dvd without u.Monic ==")
def monic_assoc(u, p, l):
    """For u with u mod p != 0: the monic u0 of degree deg(u mod p) with (u) = (u0) in
    (Z/p^l)[X] (u = unit * u0); found by search, unique."""
    ub = monic_p(u, p); d = deg(ub); M = p ** l; out = []
    for t in itertools.product(range(p ** (l - 1)), repeat=d):
        u0 = [ub[i] + p * t[i] for i in range(d)] + [1]
        if not red(divmod_monic(u, u0)[1], M): out.append(u0)
    assert len(out) == 1, (u, p, l, out)
    return out[0]
def divides_mod(u, v, p, l):
    """exists w with v = u w mod p^l (l >= 1)."""
    if not red(u, p):                      # u = p u1
        if red(v, p): return False
        if l == 1: return True
        raise NotImplementedError
    return not red(divmod_monic(v, monic_assoc(u, p, l))[1], p ** l)
cnt = {}; viol = 0
for p, l, rng in ((2, 1, 2), (2, 2, 2), (2, 3, 1), (3, 1, 2), (3, 2, 1), (5, 1, 1)):
    hyp = 0; nonmonic = 0; plc = 0; zero_u = 0
    M = p ** l
    polys_gq = [trim(t) for d in (1, 2, 3) for t in itertools.product(range(-rng, rng + 1), repeat=d)]
    us = [trim(t) for t in itertools.product(range(M), repeat=3)]
    if len(us) > 600: us = random.sample(us, 600)
    for g in polys_gq:
        if not g: continue
        for q in polys_gq:
            if not q or deg(q) > 1: continue
            f = mul(g, q)
            if not squarefree_p(f, p): continue
            for u in us:
                if not red(u, p):
                    # u = 0 mod p: u | g mod p forces g = 0 mod p, so f = 0 mod p, not squarefree
                    assert red(g, p); zero_u += 1; continue
                if not divides_mod(u, g, p, 1): continue
                if not divides_mod(u, f, p, l): continue
                hyp += 1
                if u[-1] != 1: nonmonic += 1
                if u[-1] % p == 0: plc += 1
                if not divides_mod(u, g, p, l): viol += 1
    print(f"p = {p}, l = {l}: hypotheses hold in {hyp} cases, u not monic in {nonmonic}, "
          f"p | lc(u) in {plc}, violations so far {viol}; u = 0 mod p never satisfies them ({zero_u})")
assert viol == 0
# README check
f, g, u, w = [-1, 0, 1], [-1, 1], [-4, 1, 3], [7, 6]
assert not red(sub(mul([4, 3], [7, 6]), [1]), 9)
assert not red(sub(g, mul(u, w)), 9) and not red(sub(f, mul(u, mul(w, [1, 1]))), 9)
assert squarefree_p(f, 3) and not red(sub(g, mul(u, [1])), 3)
print("p = 3, l = 2, f = X^2-1, g = X-1, u = 3X^2+X-4 = (3X+4)(X-1): g = u (6X+7) mod 9: ok")
# control: f not squarefree mod p, u not monic
f, g, u = mul([-1, 1], [-6, 1]), [-1, 1], [-12, 2]
print("control f = (X-1)(X-6), p = 5, g = X-1, u = 2X-12: u|f mod 25:", divides_mod(u, f, 5, 2),
      " u|g mod 5:", divides_mod(u, g, 5, 1), " u|g mod 25:", divides_mod(u, g, 5, 2),
      " f squarefree mod 5:", squarefree_p(f, 5))
