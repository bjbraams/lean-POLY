# Layer 1 checks: complete and power-sum generators, Newton's identity for h, power sums
# determining tuples.  Run: python3 -I check_generators.py
from itertools import combinations, combinations_with_replacement, product
import sympy as sp

def esym(xs, k):
    return sp.Add(*[sp.Mul(*c) for c in combinations(xs, k)]) if k >= 0 else 0
def hsym(xs, k):
    return sp.Add(*[sp.Mul(*c) for c in combinations_with_replacement(xs, k)]) if k >= 0 else 0
def psum(xs, k):
    return sp.Add(*[x**k for x in xs])

x = sp.symbols('x0:4')
print("Newton for h: k h_k = sum_{i<k} p_{k-i} h_i, 4 variables")
for k in range(0, 7):
    lhs = k * hsym(x, k)
    rhs = sp.Add(*[psum(x, k - i) * hsym(x, i) for i in range(k)])
    print(" k =", k, sp.expand(lhs - rhs) == 0)

print("e in terms of h (3 variables): e2 = h1^2 - h2, e3 = h1^3 - 2 h1 h2 + h3")
y = x[:3]
print(" ", sp.expand(esym(y, 2) - (hsym(y, 1)**2 - hsym(y, 2))) == 0,
      sp.expand(esym(y, 3) - (hsym(y, 1)**3 - 2*hsym(y, 1)*hsym(y, 2) + hsym(y, 3))) == 0)
print("  negative coefficients: over N the h's do not generate e2 (no N-combination works)")

print("Power sums over Z, 2 variables: e2 = a p1^2 + b p2 forces a = 1/2")
a, b = sp.symbols('a b')
z = x[:2]
sol = sp.solve(sp.Poly(sp.expand(esym(z, 2) - a*psum(z, 1)**2 - b*psum(z, 2)), *z).coeffs(), [a, b])
print(" ", sol)

print("Z/4, 2 variables: 2*(p1^2 - p2) = 4 x0 x1 = 0, so the nonzero 2*(Y1^2 - Y2) is a relation")
print(" ", sp.expand(2*(psum(z, 1)**2 - psum(z, 2))))
print("F_2, 2 variables: p2 - p1^2 =", sp.expand(psum(z, 2) - psum(z, 1)**2), "= 0 mod 2")

print("Tuples: power sums p1..pn equal but no permutation when n! = 0")
for p, n in [(2, 2), (3, 3), (5, 5)]:
    a1 = [1] * n; b1 = [0] * n
    same = all(sum(t**k for t in a1) % p == sum(t**k for t in b1) % p for k in range(1, n + 1))
    print("  F_%d, n = %d, (1,..,1) vs (0,..,0): equal power sums %s" % (p, n, same))
print("F_5, n = 3 (3! = 6 != 0): tuples with equal p1..p3 are permutations of each other")
ok = True
vals = list(product(range(5), repeat=3))
sig = {}
for t in vals:
    key = tuple(sum(u**k for u in t) % 5 for k in (1, 2, 3))
    sig.setdefault(key, set()).add(tuple(sorted(t)))
print("  ", all(len(v) == 1 for v in sig.values()))
