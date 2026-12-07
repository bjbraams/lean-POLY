# Layers 6-8: commuting polynomials, Fried's theorem, the Kozen-Landau procedure.
# Run: python3 -I check_commuting_fried_kl.py > check_commuting_fried_kl.out
import os, random
from itertools import permutations
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'polylib.py')).read())
random.seed(3)
Q = Ring()

# ---- Layer 6 ----
print("Chebyshev T_m o T_n = T_n o T_m = T_mn, m, n <= 6:",
      all(comp(cheb(m, Q), cheb(n, Q), Q) == comp(cheb(n, Q), cheb(m, Q), Q) == cheb(m * n, Q)
          for m in range(7) for n in range(7)))
for n in [2, 3]:
    k = 2
    g = neg(cheb(k, Q), Q)
    print(f"-T_2 commutes with T_{n}:", comp(g, cheb(n, Q), Q) == comp(cheb(n, Q), g, Q))
# commutant of x^n: eps x^k with eps^(n-1) = 1, over F13 (contains the 12th roots of unity)
F13 = Ring(13)
for n, k in [(3, 2), (4, 3), (5, 1)]:
    good = [e for e in range(1, 13) if comp(scal(e, X(k), F13), X(n), F13)
            == comp(X(n), scal(e, X(k), F13), F13)]
    print(f"F13: eps with eps x^{k} commuting with x^{n}:", good,
          "; eps^(n-1) = 1 exactly for:", [e for e in range(1, 13) if pow(e, n - 1, 13) == 1])
# negative control (characteristic p): x^p + x commutes with x^p and with T_p = x^p over F_p
for p in [3, 5]:
    R = Ring(p)
    g = add(X(p), X(), R)
    print(f"F{p}: T_p = x^p:", cheb(p, R) == X(p), "; x^p + x commutes with x^p:",
          comp(g, X(p), R) == comp(X(p), g, R))


# uniqueness of the commutant of a quadratic, brute force over F3, F5; failure over F2
def commutants(R, s, k):
    return [p for p in all_polys(R, k) if comp(p, s, R) == comp(s, p, R)]


for p in [3, 5]:
    R = Ring(p)
    for c in range(p):
        s = trim([c, 0, 1], R)
        counts = [len(commutants(R, s, k)) for k in range(1, 4)]
        assert max(counts) <= 1, (p, c, counts)
    print(f"F{p}: every x^2 + c has at most one commuting polynomial of each degree 1..3")
F2 = Ring(2)
print("F2: polynomials of degree 2 commuting with x^2:", commutants(F2, X(2), 2))

# chains: x^j and T_j pairwise commute
print("chains x^j, T_j pairwise commute, j <= 6:",
      all(comp(X(i), X(j), Q) == comp(X(j), X(i), Q) for i in range(1, 7) for j in range(1, 7)))

# Ritt's normal forms commute (over F13: eps of order dividing m - 1 or q)
ok = True
for m, n in [(2, 3), (3, 4), (4, 2)]:
    for e in range(1, 13):
        if pow(e, m - 1, 13) == 1:
            f, g = X(m), scal(e, X(n), F13)
            ok &= comp(f, g, F13) == comp(g, f, F13)
print("form 1 commutes (F13):", ok)
ok, bad = True, []
for m in range(2, 6):
    for n in range(2, 6):
        for s in [1, -1]:
            for t in [1, -1]:
                f, g = scal(s, cheb(m, Q), Q), scal(t, cheb(n, Q), Q)
                c = comp(f, g, Q) == comp(g, f, Q)
                if c != (s ** (n - 1) == t ** (m - 1)):
                    ok = False
                if not c:
                    bad.append((m, n, s, t))
print("form 2: (s T_m, t T_n) commute iff s^(n-1) = t^(m-1), m, n in 2..5:", ok,
      "; e.g. not commuting:", bad[:2])
q, P = 3, [2, 1]  # R = x P(x^3) = 2x + x^4 over F13; eps = 3 has 3^3 = 1
Rq = mul(X(), comp(P, X(q), F13), F13)
def it(k):
    r = X()
    for _ in range(k):
        r = comp(r, Rq, F13)
    return r
ok = all(comp(scal(e1, it(k), F13), scal(e2, it(l), F13), F13)
         == comp(scal(e2, it(l), F13), scal(e1, it(k), F13), F13)
         for e1 in [1, 3, 9] for e2 in [1, 3, 9] for k in range(1, 3) for l in range(0, 3))
print("form 3: (e1 R^k, e2 R^l), R = 2x + x^4, e^3 = 1 over F13, commute:", ok)
ok2 = comp(scal(2, Rq, F13), Rq, F13) == comp(Rq, scal(2, Rq, F13), F13)
print("negative control: e = 2 (2^3 != 1): 2R commutes with R:", ok2)


# ---- Layer 7 ----
def bivar_sepdiff(f, R):
    # dict (i, j) -> coeff for (f(x) - f(y))/(x - y) = sum_i a_i sum_{j<i} x^j y^(i-1-j)
    d = {}
    for i, a in enumerate(f):
        for j in range(i):
            d[(j, i - 1 - j)] = R.norm(d.get((j, i - 1 - j), 0) + a)
    return {k: v for k, v in d.items() if v}


def bmul(a, b, R):
    r = {}
    for (i, j), u in a.items():
        for (k, l), v in b.items():
            r[(i + k, j + l)] = R.norm(r.get((i + k, j + l), 0) + u * v)
    return {k: v for k, v in r.items() if v}


# separatedDifference_mul: S * (x - y) = f(x) - f(y)
ok = True
for _ in range(50):
    f = [Fraction(random.randint(-4, 4)) for _ in range(random.randint(1, 6))]
    f = trim(f, Q)
    lhs = bmul(bivar_sepdiff(f, Q), {(1, 0): 1, (0, 1): -1}, Q)
    rhs = {}
    for i, a in enumerate(f):
        if i:
            rhs[(i, 0)] = rhs.get((i, 0), 0) + a
            rhs[(0, i)] = rhs.get((0, i), 0) - a
    ok &= lhs == {k: v for k, v in rhs.items() if v}
print("separatedDifference * (x - y) = f(x) - f(y), 50 random:", ok)
print("constant f: separated difference =", bivar_sepdiff([5], Q), "(zero)")

# chain rule: S_{g o h}(x, y) = S_g(h(x), h(y)) * S_h(x, y)
def subst(Sg, h, R):
    # evaluate sum c x^i y^j at x -> h(x), y -> h(y): bivariate
    r = {}
    for (i, j), c in Sg.items():
        hx, hy = pw(h, i, R), pw(h, j, R)
        for a, u in enumerate(hx):
            for b, v in enumerate(hy):
                if u and v:
                    r[(a, b)] = R.norm(r.get((a, b), 0) + c * u * v)
    return {k: v for k, v in r.items() if v}


ok = True
for _ in range(30):
    g = trim([Fraction(random.randint(-3, 3)) for _ in range(random.randint(1, 4))], Q)
    h = trim([Fraction(random.randint(-3, 3)) for _ in range(random.randint(1, 4))], Q)
    ok &= bivar_sepdiff(comp(g, h, Q), Q) == bmul(subst(bivar_sepdiff(g, Q), h, Q),
                                                  bivar_sepdiff(h, Q), Q)
print("chain rule for separated differences, 30 random:", ok)
print("x^4 = x^2 o x^2: S = (x + y)(x^2 + y^2):",
      bivar_sepdiff(X(4), Q) == bmul({(1, 0): 1, (0, 1): 1}, {(2, 0): 1, (0, 2): 1}, Q))

# Lemma 1 of 1.5: D_n(x,a) - D_n(y,a) factorization, n = 5 over F11 (zeta = 3), n = 7 over F29.
for n, p, z in [(5, 11, 3), (7, 29, 7), (3, 7, 2)]:
    R = Ring(p)
    assert pow(z, n, p) == 1 and all(pow(z, k, p) != 1 for k in range(1, n))
    for a in [0, 1, 5]:
        prod = {(0, 0): 1}
        for k in range(1, (n - 1) // 2 + 1):
            c = pow(z, k, p)
            ci = pow(c, -1, p)
            quad = {(2, 0): 1, (1, 1): R.norm(-(c + ci)), (0, 2): 1,
                    (0, 0): R.norm((c - ci) ** 2 * a)}
            prod = bmul(prod, {k2: v for k2, v in quad.items() if v}, R)
        print(f"F{p}, n = {n}, a = {a}: S(D_n(x,a)) = product of dicksonQuadratic:",
              bivar_sepdiff(dickson(n, a, R), R) == prod)

# Schinzel's Remark p. 57: x^p - x in characteristic p: S = (x - y)^(p-1) - 1 factors
p = 5
R = Ring(p)
S = bivar_sepdiff(sub(X(p), X(), R), R)
prod = {(0, 0): 1}
for c in range(1, p):
    prod = bmul(prod, {(1, 0): 1, (0, 1): p - 1, (0, 0): p - c}, R)
print("F5: S(x^5 - x) = prod_{c != 0} (x - y - c):", S == prod)


# Lemma 3 of 1.5 shape: D_5(x,1) - 2 = (x - 2)(x^2 + x - 1)^2, D_5 + 2 = (x + 2)(x^2 - x - 1)^2
D5 = dickson(5, 1, Q)
print("D_5 - 2 = (x - 2)(x^2 + x - 1)^2:", sub(D5, [2], Q) == mul([-2, 1], pw([-1, 1, 1], 2, Q), Q))
print("D_5 + 2 = (x + 2)(x^2 - x - 1)^2:", add(D5, [2], Q) == mul([2, 1], pw([-1, -1, 1], 2, Q), Q))


# Schur and Burnside: subgroups of S_n generated by the n-cycle and one more permutation.
def closure(gens, n):
    idp = tuple(range(n))
    G, frontier = {idp}, [idp]
    while frontier:
        new = []
        for g in frontier:
            for s in gens:
                h = tuple(s[g[i]] for i in range(n))
                if h not in G:
                    G.add(h)
                    new.append(h)
        frontier = new
    return G


def two_transitive(G, n):
    pairs = {(g[0], g[1]) for g in G}
    return len(pairs) == n * (n - 1)


def primitive(G, n):
    # transitive by construction (contains the n-cycle); blocks containing 0 of size 1 < b < n
    for b in range(2, n):
        if n % b:
            continue
        from itertools import combinations
        for rest in combinations(range(1, n), b - 1):
            B = frozenset((0,) + rest)
            if all(frozenset(g[i] for i in B) == B or not (frozenset(g[i] for i in B) & B)
                   for g in G):
                return False
    return True


def affine(G, p):
    # with e = identity labelling (the cycle is x -> x + 1): every g is x -> a x + b
    return all(any(all(g[x] == (a * x + b) % p for x in range(p)) for a in range(1, p)
                   for b in range(p)) for g in G)


for n in [4, 6]:
    cyc = tuple((i + 1) % n for i in range(n))
    seen, viol, prims = set(), 0, 0
    for s in permutations(range(n)):
        G = frozenset(closure([cyc, s], n))
        if G in seen:
            continue
        seen.add(G)
        if primitive(G, n):
            prims += 1
            viol += not two_transitive(G, n)
    print(f"n = {n}: {len(seen)} groups <c, s>; primitive: {prims}; primitive but not "
          f"2-transitive: {viol}")
cyc4 = (1, 2, 3, 0)
D4 = closure([cyc4, (0, 3, 2, 1)], 4)
print("n = 4: D4 = <(0123), reflection> primitive:", primitive(D4, 4), "; 2-transitive:",
      two_transitive(D4, 4))
for p in [5, 7]:
    cyc = tuple((i + 1) % p for i in range(p))
    seen, viol = set(), 0
    for s in permutations(range(p)):
        G = frozenset(closure([cyc, s], p))
        if G in seen:
            continue
        seen.add(G)
        if not two_transitive(G, p) and not affine(G, p):
            viol += 1
    print(f"p = {p}: {len(seen)} groups <c, s>; neither 2-transitive nor affine: {viol}")


# ---- Layer 8: Kozen-Landau ----
def reverse(f):
    return trim(list(reversed(f)), Q) if False else list(reversed(f))


def kozen_landau(f, r, R):
    n = natdeg(f)
    s = n // r
    rev = trim(list(reversed(f)), R)
    u = rev
    k = [1]
    try:
        rinv = R.inv(r)
    except ValueError:
        rinv = 0  # Ring.inverse of a non-unit is 0
    for j in range(1, s):
        kr = pw(k, r, R)
        uj = u[j] if j < len(u) else 0
        krj = kr[j] if j < len(kr) else 0
        k = add(k, [0] * j + [R.norm(rinv * (uj - krj))], R)
    # h = reflect s k
    kk = k + [0] * (s + 1 - len(k))
    h = trim(list(reversed(kk[:s + 1])), R)
    g, rem = [], f
    digits = []
    for i in range(r + 1):
        q, d = divmod_monic(rem, h, R)
        digits.append(d)
        rem = q
    g = trim([d[0] if d else 0 for d in digits], R)
    normal = (g and g[-1] == 1 and h and h[-1] == 1 and natdeg(g) == r and (h[0] == 0)
              and comp(g, h, R) == f)
    return (g, h) if normal else None


F5 = Ring(5)
f = [1, 1, 3, 3, 2, 1, 1]  # vzGG Exercise 20.3(v): x^6 + x^5 + 2x^4 + 3x^3 + 3x^2 + x + 1
for r in [2, 3]:
    print(f"vzGG 20.3(v), F5, r = {r}:", kozen_landau(f, r, F5))
print("X^4 over Q, r = 2:", kozen_landau(X(4), 2, Q))
ok = True
for _ in range(100):
    r, s = random.randint(1, 3), random.randint(1, 3)
    g = trim([Fraction(random.randint(-3, 3)) for _ in range(r)] + [Fraction(1)], Q)
    h = trim([Fraction(0)] + [Fraction(random.randint(-3, 3)) for _ in range(s - 1)]
             + [Fraction(1)], Q)
    out = kozen_landau(comp(g, h, Q), r, Q)
    ok &= out == (g, h)
print("Kozen-Landau recovers (g, h) from g o h, 100 random normal decompositions over Q:", ok)
print("x^3 + x over Q, r = 3 (indecomposable degree 3 has only g = f, h = x):",
      kozen_landau([0, 1, 0, 1], 3, Q), "; r = 1:", kozen_landau([0, 1, 0, 1], 1, Q))
print("x^4 + x over Q, r = 2 (no decomposition):", kozen_landau([0, 1, 0, 0, 1], 2, Q))
# r not a unit: two normal decompositions of x^4 + x^2 over F2 with deg g = 2
F2 = Ring(2)
print("F2: x^2 o (x^2 + x) =", comp(X(2), [0, 1, 1], F2), "; (x^2 + x) o x^2 =",
      comp([0, 1, 1], X(2), F2), "(r = 2 not a unit: uniqueness fails)")
# normalization over a field: f = 3 (2x + 1)^2 o (x^2 + 1): normal form of f / lc(f)
fq = comp(scal(3, pw([1, 2], 2, Q), Q), [1, 0, 1], Q)
fn = scal(Fraction(1) / fq[-1], fq, Q)
print("normalization: f / lc(f) =", fn, "normal decomposition:", kozen_landau(fn, 2, Q))
# reversal congruence and powRootApprox
F7 = Ring(7)
ok = True
for _ in range(50):
    r, s = random.choice([2, 3, 4, 5]), random.randint(1, 4)
    g = [random.randrange(7) for _ in range(r)] + [1]
    h = [0] + [random.randrange(7) for _ in range(s - 1)] + [1]
    f = comp(g, h, F7)
    frev = list(reversed(f))
    hrev = trim(list(reversed(h)), F7)
    diff = sub(pw(hrev, r, F7), trim(frev, F7), F7)
    ok &= all(c == 0 for c in diff[:s])
print("F7: (h*)^r = f* mod x^s for 50 random normal decompositions:", ok)
print("F2, r = 2 (not a unit), f = x^4 + x^2: kozenLandau gives", kozen_landau([0, 0, 1, 0, 1], 2, F2),
      "although x^2 o (x^2 + x) is also a normal decomposition")
