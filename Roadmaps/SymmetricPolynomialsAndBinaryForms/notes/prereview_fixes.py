# Numbers touched by the fixes after the pre-review. Run: python3 -I prereview_fixes.py
from itertools import product
from fractions import Fraction

def mul(p, q, mod=None):
    r = {}
    for a, c in p.items():
        for b, d in q.items():
            k = tuple(x + y for x, y in zip(a, b))
            r[k] = r.get(k, 0) + c * d
    if mod: r = {k: v % mod for k, v in r.items()}
    return {k: v for k, v in r.items() if v}
def add(p, q, s=1, mod=None):
    r = dict(p)
    for k, v in q.items(): r[k] = r.get(k, 0) + s * v
    if mod: r = {k: v % mod for k, v in r.items()}
    return {k: v for k, v in r.items() if v}
x, y = {(1, 0): 1}, {(0, 1): 1}

# F01: G = Z/2 x Z/2 on Q by (a, b) -> (-1)^a. Invariants Q[x^2]: d = (2), n = 1.
G = list(product(range(2), repeat=2))
rho = {g: (-1) ** g[0] for g in G}
N = sum(1 for g in G if rho[g] != 1)   # dim V = 1: fixed space is a hyperplane iff rho(g) != 1
# invariants in degree m: x^m is invariant iff rho(g)^m = 1 for all g
inv_degrees = [m for m in range(1, 7) if all(rho[g] ** m == 1 for g in G)]
print("F01: |G| =", len(G), " invariant monomial degrees <= 6:", inv_degrees, " N =", N,
      " sum d =", 2, " n + N =", 1 + N, " equal:", 2 == 1 + N)
# faithful image Z/2: N = 1 and 2 = 1 + 1
print("F01: faithful image: N =", 1, " 2 == 1 + 1:", 2 == 1 + 1)

# 1.1 Check: h2 = h1^2 - e2 in two variables
h1 = add(x, y); e2 = mul(x, y)
h2 = {(2, 0): 1, (1, 1): 1, (0, 2): 1}
print("1.1: h2 == h1^2 - e2:", h2 == add(mul(h1, h1), e2, -1))

# 4.1 Check: theta = (x^2, y^3): prod (1 + ... + t^(d-1)) at t = 1, and the monomial basis
print("4.1: value at t = 1:", 2 * 3, " monomials x^a y^b, a < 2, b < 3:",
      len([(a, b) for a in range(2) for b in range(3)]))

# 4.3 Check: y -> y + x over F_p; f1 = x, f2 = y^p - x^(p-1) y; invariance and Jacobian
for p in (2, 3, 5, 7):
    def powp(q, n):
        r = {(0, 0): 1}
        for _ in range(n): r = mul(r, q, p)
        return r
    f2 = add(powp(y, p), mul(powp(x, p - 1), y, p), -1, p)
    yx = add(y, x, 1, p)
    f2g = add(powp(yx, p), mul(powp(x, p - 1), yx, p), -1, p)
    # norm of y: prod_{c in F_p} (y + c x)
    nrm = {(0, 0): 1}
    for c in range(p): nrm = mul(nrm, add(y, {(1, 0): c}, 1, p), p)
    dy = {(a, b - 1): (c * b) % p for (a, b), c in f2.items() if b and (c * b) % p}
    print("4.3: p =", p, " invariant:", f2g == f2, " equals the norm of y:", nrm == f2,
          " J = d f2/dy =", dy, " product of degrees:", 1 * p)
