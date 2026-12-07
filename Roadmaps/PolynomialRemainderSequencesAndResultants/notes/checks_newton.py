"""Layer 1 without an owned divided difference: the Newton coefficient is the coefficient of X^k
of Mathlib's Lagrange.interpolate on Finset.Ico i (i+k+1).  Mathlib's junk conventions are
reproduced: basisDivisor x y = C (x-y)^{-1} * (X - C y) with 0^{-1} = 0, x / 0 = 0."""
from fractions import Fraction as Fr
import itertools, random

def inv(x): return Fr(0) if x == 0 else 1 / Fr(x)
def div(x, y): return Fr(x) * inv(y)
def padd(p, q):
    n = max(len(p), len(q)); r = [Fr(0)] * n
    for i, c in enumerate(p): r[i] += c
    for i, c in enumerate(q): r[i] += c
    return r
def pmul(p, q):
    if not p or not q: return []
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, c in enumerate(p):
        for j, d in enumerate(q): r[i + j] += c * d
    return r
def norm(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p
def coeff(p, k): return p[k] if k < len(p) else Fr(0)
def basis_divisor(x, y): return [-(inv(x - y)) * y, inv(x - y)]
def interpolate(s, a, b):
    tot = []
    for i in s:
        bi = [Fr(1)]
        for j in s:
            if j != i: bi = pmul(bi, basis_divisor(a[i], a[j]))
        tot = padd(tot, pmul([Fr(b[i])], bi))
    return norm(tot)
def nodal(s, a):
    r = [Fr(1)]
    for j in s: r = pmul(r, [-Fr(a[j]), Fr(1)])
    return r
def Ico(i, j): return list(range(i, j))
def show(p): return [str(c) for c in norm(p)]

def recurrence(a, b, i, k):
    lhs = coeff(interpolate(Ico(i, i + k + 2), a, b), k + 1)
    rhs = div(coeff(interpolate(Ico(i + 1, i + k + 2), a, b), k)
              - coeff(interpolate(Ico(i, i + k + 1), a, b), k), a[i + k + 1] - a[i])
    return lhs, rhs
def add_node(a, b, i, n):
    full = interpolate(Ico(i, i + n + 2), a, b)
    lhs = padd(full, pmul([-coeff(full, n + 1)], nodal(Ico(i, i + n + 1), a)))
    return norm(lhs), interpolate(Ico(i, i + n + 1), a, b)
def newton(a, b, i, n):
    rhs = []
    for k in range(n + 1):
        c = coeff(interpolate(Ico(i, i + k + 1), a, b), k)
        rhs = padd(rhs, pmul([c], nodal(Ico(i, i + k), a)))
    return interpolate(Ico(i, i + n + 1), a, b), norm(rhs)

random.seed(7)
bad = 0
for p in [2, 3, 5, 7]:  # also exercised over Q with small integer nodes
    pass
for trial in range(400):
    N = 9
    a = random.sample(range(-12, 13), N); b = [random.randint(-9, 9) for _ in range(N)]
    for i in range(0, 4):
        for k in range(0, 4):
            l, r = recurrence(a, b, i, k); bad += (l != r)
            l, r = add_node(a, b, i, k); bad += (l != r)
            l, r = newton(a, b, i, k); bad += (l != r)
print("random distinct nodes, i = 0..3, k (or n) = 0..3, 400 trials: failures", bad)

print("-- README instances")
a = [0, 1, 2, 3]; b = [1, 3, 7, 13]
print("X^2+X+1 at 0,1,2,3: coefficients on a0..ak:",
      [str(coeff(interpolate(Ico(0, k + 1), a, b), k)) for k in range(4)])
print("  recurrence k=0,1,2 at i=0:", [tuple(map(str, recurrence(a, b, 0, k))) for k in range(3)])
print("  recurrence k=0,1 at i=1:", [tuple(map(str, recurrence(a, b, 1, k))) for k in range(2)])
print("  Newton n=3:", [show(x) for x in newton(a, b, 0, 3)])
a = [2, 5]; b = [4, 10]
print("nodes 2,5 values 4,10: recurrence k=0:", tuple(map(str, recurrence(a, b, 0, 0))))
a = [7, 1, 3, 4]; b = [9, 2, 0, 5]   # index 1..3 carries the nodes 1,3,4 with values 2,0,5
print("nodes a1..a3 = 1,3,4, values 2,0,5: interpolant", show(interpolate(Ico(1, 4), a, b)))
print("  sub-interpolants on a1,a2 and a2,a3:", show(interpolate(Ico(1, 3), a, b)),
      show(interpolate(Ico(2, 4), a, b)))
print("  recurrence i=1,k=1:", tuple(map(str, recurrence(a, b, 1, 1))))
print("  recurrence i=1,k=0 and i=2,k=0:", tuple(map(str, recurrence(a, b, 1, 0))),
      tuple(map(str, recurrence(a, b, 2, 0))))
print("  add node i=1,n=1:", [show(x) for x in add_node(a, b, 1, 1)])
print("  Newton i=1,n=2:", [show(x) for x in newton(a, b, 1, 2)])
print("  Newton coefficients on a1; a1,a2; a1,a2,a3:",
      [str(coeff(interpolate(Ico(1, 2 + k), a, b), k)) for k in range(3)])
w = [Fr(b[j]) * inv((a[j] - a[l1]) * (a[j] - a[l2])) for j, l1, l2 in [(1, 2, 3), (2, 1, 3), (3, 1, 2)]]
print("  explicit formula terms:", [str(x) for x in w], "sum", str(sum(w)))
a = [0, 1, 3]; b = [0, 1, 27]
print("nodes 0,1,3, values of y^3: coefficient of X^2:", str(coeff(interpolate(Ico(0, 3), a, b), 2)),
      "; recurrence", tuple(map(str, recurrence(a, b, 0, 1))))
a = [5]; b = [8]
print("n = 0: interpolant on one node", show(interpolate(Ico(0, 1), a, b)), "Newton",
      [show(x) for x in newton(a, b, 0, 0)])
print("-- negative controls (nodes not distinct)")
a = [1, 1]; b = [3, 5]
print("nodes 1,1 values 3,5: interpolant", show(interpolate(Ico(0, 2), a, b)), "recurrence",
      tuple(map(str, recurrence(a, b, 0, 0))))
a = [0, 1, 0]; b = [1, 2, 5]
print("nodes 0,1,0 values 1,2,5: interpolant", show(interpolate(Ico(0, 3), a, b)),
      "recurrence k=1 (lhs, rhs):", tuple(map(str, recurrence(a, b, 0, 1))))
print("  add node n=1 (lhs, rhs):", [show(x) for x in add_node(a, b, 0, 1)])
print("  Newton n=2 (lhs, rhs):", [show(x) for x in newton(a, b, 0, 2)])
a = [0, 0, 1]; b = [1, 5, 2]
print("nodes 0,0,1 values 1,5,2: recurrence k=1:", tuple(map(str, recurrence(a, b, 0, 1))),
      "add node n=1:", [show(x) for x in add_node(a, b, 0, 1)],
      "Newton n=2:", [show(x) for x in newton(a, b, 0, 2)])
# only the end nodes distinct is not enough
a = [0, 1, 1, 2]; b = [1, 2, 5, 3]
print("nodes 0,1,1,2 values 1,2,5,3 (end nodes distinct): recurrence k=2:",
      tuple(map(str, recurrence(a, b, 0, 2))))
print("-- polynomials of degree <= k")
f = lambda x: 2 * x**3 - x + 4
a = [3, -1, 0, 2, 5]; b = [f(x) for x in a]
print("f = 2X^3 - X + 4: coefficient of X^k on a1..a_{1+k}, k = 3:",
      str(coeff(interpolate(Ico(1, 5), a, b), 3)), "; on 5 nodes, k = 4:",
      str(coeff(interpolate(Ico(0, 5), a, b), 4)))
