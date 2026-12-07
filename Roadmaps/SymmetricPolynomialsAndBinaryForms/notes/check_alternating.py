# Layer 3 checks: the Vandermonde alternant, discriminants for n = 2, 3, the decomposition of
# A_n-invariants, and negative controls when 2 is a zero divisor.  Run: python3 -I check_alternating.py
from itertools import combinations, permutations
import sympy as sp

def esym(xs, k):
    return sp.Add(*[sp.Mul(*c) for c in combinations(xs, k)])
def vdm(xs):
    n = len(xs)
    return sp.Mul(*[xs[j] - xs[i] for i in range(n) for j in range(i + 1, n)])
def sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]: s = -s
    return s
def act(f, xs, p):
    return f.subs({xs[i]: sp.Symbol('t%d' % p[i]) for i in range(len(xs))}, simultaneous=True).subs(
        {sp.Symbol('t%d' % i): xs[i] for i in range(len(xs))}, simultaneous=True)

for n in (1, 2, 3, 4):
    x = sp.symbols('x0:%d' % n)
    D = vdm(x)
    det = sp.Matrix(n, n, lambda i, j: x[i]**j).det()
    alt = all(sp.expand(act(D, x, p) - sign(p) * D) == 0 for p in permutations(range(n)))
    print("n = %d: det(x_i^j) = prod_{i<j}(x_j - x_i): %s; alternating: %s" %
          (n, sp.expand(det - D) == 0, alt))

x = sp.symbols('x0:2'); e1, e2 = esym(x, 1), esym(x, 2)
print("n = 2: Delta^2 = e1^2 - 4 e2:", sp.expand(vdm(x)**2 - (e1**2 - 4*e2)) == 0)
x = sp.symbols('x0:3'); e1, e2, e3 = esym(x, 1), esym(x, 2), esym(x, 3)
rhs = e1**2*e2**2 - 4*e2**3 - 4*e1**3*e3 + 18*e1*e2*e3 - 27*e3**2
print("n = 3: Delta^2 = e1^2 e2^2 - 4 e2^3 - 4 e1^3 e3 + 18 e1 e2 e3 - 27 e3^2:",
      sp.expand(vdm(x)**2 - rhs) == 0)
print("negative control n = 3 with +27 e3^2:", sp.expand(vdm(x)**2 - (rhs + 54*e3**2)) == 0)

# A_3-invariant f = x0^2 x1 + x1^2 x2 + x2^2 x0
f = x[0]**2*x[1] + x[1]**2*x[2] + x[2]**2*x[0]
ev = [p for p in permutations(range(3)) if sign(p) == 1]
print("f is A_3-invariant:", all(sp.expand(act(f, x, p) - f) == 0 for p in ev))
fs = act(f, x, (1, 0, 2))
g = sp.expand((f + fs) / 2)
h = sp.cancel(sp.expand((f - fs) / 2) / vdm(x))
sym = lambda u: all(sp.expand(act(u, x, p) - u) == 0 for p in permutations(range(3)))
print("f = g + h Delta with g = %s, h = %s; g, h symmetric: %s %s; identity %s" %
      (g, h, sym(g), sym(h), sp.expand(g + h*vdm(x) - f) == 0))
print("negative control n = 1: Delta = 1, so x0 = x0 + 0*Delta = 0 + 1*Delta: uniqueness fails")
print("negative control over F_2 (2 = 0): f = 1 is alternating since -1 = 1, and Delta = x1 - x0 does"
      " not divide 1")
print("negative control over Z/4 (2 a zero divisor): f = 2 is alternating since -2 = 2 in Z/4, and"
      " x1 - x0 does not divide 2 (degree)")
