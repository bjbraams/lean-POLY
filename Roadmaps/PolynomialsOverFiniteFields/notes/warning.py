"""Layer 6 checks: Warning's second theorem N >= q^(n-d) (no nonvanishing hypothesis, d >= n
included), Lemma 6.10 on parallel affine subspaces, and the norm forms of Example 6.7."""
import sys, os, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ff import GF

random.seed(7)

def rand_mvpoly(F, n, maxdeg):
    """dict exponent-tuple -> coeff; total degree <= maxdeg (may be zero polynomial)"""
    mons = [e for e in itertools.product(range(maxdeg + 1), repeat=n) if sum(e) <= maxdeg]
    f = {}
    for e in mons:
        if random.random() < 0.4:
            c = random.randrange(F.q)
            if c:
                f[e] = c
    return f

def tdeg(f):
    return max((sum(e) for e in f), default=0)  # Mathlib: totalDegree 0 = 0

def ev(F, f, x):
    s = 0
    for e, c in f.items():
        t = c
        for xi, ei in zip(x, e):
            t = F.mul[t][F.pw(xi, ei)]
        s = F.add[s][t]
    return s

for (p, r) in [(2, 1), (3, 1), (2, 2), (5, 1)]:
    F = GF(p, r); q = F.q
    tested = 0
    tight = 0
    for n in range(1, 5 if q <= 3 else 4):
        pts = list(itertools.product(range(q), repeat=n))
        for trial in range(250):
            k = random.randint(0, 3)
            fs = [rand_mvpoly(F, n, random.randint(0, 2)) for _ in range(k)]
            if random.random() < 0.1:
                fs.append({})  # the zero polynomial
            d = sum(tdeg(f) for f in fs)
            S = [x for x in pts if all(ev(F, f, x) == 0 for f in fs)]
            N = len(S)
            if N >= 1:
                assert N >= q ** max(n - d, 0), (q, n, fs, N)
                tested += 1
                tight += (N == q ** max(n - d, 0) and d < n)
            if d < n:
                assert N % p == 0
            # Lemma 6.10: parallel affine subspaces of dimension d (if d <= n): translates of a
            # random d-dim linear subspace
            if 0 <= d <= n:
                for _ in range(3):
                    basis = []
                    span = {tuple([0] * n)}
                    while len(basis) < d:
                        v = tuple(random.randrange(q) for _ in range(n))
                        if v in span:
                            continue
                        basis.append(v)
                        span = {tuple(F.add[u[i]][F.mul[a][v[i]]] for i in range(n))
                                for u in span for a in range(q)}
                    a1 = tuple(random.randrange(q) for _ in range(n))
                    a2 = tuple(random.randrange(q) for _ in range(n))
                    Sset = set(S)
                    c1 = sum(1 for u in span if tuple(F.add[a1[i]][u[i]] for i in range(n)) in Sset)
                    c2 = sum(1 for u in span if tuple(F.add[a2[i]][u[i]] for i in range(n)) in Sset)
                    assert (c1 - c2) % p == 0, (q, n, d, c1, c2)
    print(f"q={q}: Warning's second theorem on {tested} systems with a common zero",
          f"({tight} attain q^(n-d)); Warning's first theorem; Lemma 6.10 on parallel translates: ok")

# Lemma 6.10 negative control: dimension d - 1 instead of d
F = GF(2); q = 2
# f = x0 x1 (d = 2) in n = 3 variables, lines (dim 1) parallel to e0: {(t,0,0)} meets S twice,
# {(t,1,1)} meets S once (t = 0)
f = {(1, 1, 0): 1}
S = {x for x in itertools.product(range(2), repeat=3) if ev(F, f, x) == 0}
l1 = sum(1 for t in range(2) if (t, 0, 0) in S); l2 = sum(1 for t in range(2) if (t, 1, 1) in S)
print("negative control (dimension d - 1 = 1 < d = 2): parallel lines meet S in", l1, "and", l2,
      "points, not congruent mod 2")

# norm forms: F_q^n over F_q, n = 1, 2, 3; zero only at 0, homogeneous of degree n
def norm_form_values(p, r, n):
    q = p ** r
    E = GF(p, r * n); F = [x for x in E.elems if E.pw(x, q) == x]
    # basis of E over F: greedy
    basis, span = [], {0}
    while len(span) < E.q:
        v = next(x for x in E.elems if x not in span)
        basis.append(v)
        span = {E.add[u][E.mul[a][v]] for u in span for a in F}
    zeros = 0
    for c in itertools.product(F, repeat=n):
        y = 0
        for ci, bi in zip(c, basis):
            y = E.add[y][E.mul[ci][bi]]
        Nm = 1
        for i in range(n):
            Nm = E.mul[Nm][E.pw(y, q ** i)]
        assert Nm in F
        zeros += (Nm == 0)
    return zeros

for (p, r, n) in [(2, 1, 1), (2, 1, 2), (2, 1, 3), (3, 1, 2), (3, 1, 3), (2, 2, 2), (5, 1, 2)]:
    z = norm_form_values(p, r, n)
    assert z == 1
print("norm forms of F_(q^n)/F_q, (q, n) in {(2,1),(2,2),(2,3),(3,2),(3,3),(4,2),(5,2)}: only zero",
      "is 0, so N = 1 is not divisible by p at d = n")
# explicit: F_4 over F_2 basis {1, w}: N(x + y w) = x^2 + x y + y^2 ; over F_9 = F_3(i): x^2 + y^2
F2 = GF(2)
print("  F_4/F_2: x^2 + xy + y^2 vanishes only at 0:",
      [(x, y) for x in range(2) for y in range(2) if (x * x + x * y + y * y) % 2 == 0])
print("  F_9/F_3: x^2 + y^2 vanishes only at 0:",
      [(x, y) for x in range(3) for y in range(3) if (x * x + y * y) % 3 == 0])
print("  negative control, x^2 + y^2 over F_5 (F_5(i) is not a field): zeros",
      [(x, y) for x in range(5) for y in range(5) if (x * x + y * y) % 5 == 0][:3])
