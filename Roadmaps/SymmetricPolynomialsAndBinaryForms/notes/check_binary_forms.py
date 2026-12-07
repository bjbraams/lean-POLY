# Layer 5 checks: Cayley-Sylvester, Hermite reciprocity, the invariant algebras for d = 2, 3, 4,
# and the raising/lowering derivations.  a_i is the coefficient of x^(d-i) y^i.
# Run: python3 -I check_binary_forms.py
from itertools import combinations_with_replacement
import sympy as sp

def box(k, d, N):  # partitions of N into at most k parts, each at most d; 0 for N < 0
    if N < 0: return 0
    c = [[0] * (N + 1) for _ in range(k + 1)]  # dynamic count by generating function q-binomial
    from functools import lru_cache
    @lru_cache(None)
    def f(n, parts, mx):
        if n == 0: return 1
        if parts == 0 or mx == 0: return 0
        return sum(f(n - t, parts - 1, t) for t in range(1, min(mx, n) + 1))
    return f(N, k, d)

def cs(d, k):
    return box(k, d, d * k // 2) - box(k, d, d * k // 2 - 1) if (d * k) % 2 == 0 else 0

print("Cayley-Sylvester m(d,k), d = 1..8 (rows), k = 0..8 (columns):")
for d in range(1, 9):
    print("  d = %d:" % d, [cs(d, k) for k in range(0, 9)])
print("Hermite reciprocity m(d,k) = m(k,d) for d, k <= 10:",
      all(cs(d, k) == cs(k, d) for d in range(0, 11) for k in range(0, 11)))
print("box(k,d,N) = box(d,k,N) for k, d, N <= 8:",
      all(box(k, d, N) == box(d, k, N) for k in range(9) for d in range(9) for N in range(-2, 9)))
print("junk: box(k,d,N) = 0 for N < 0:", box(3, 3, -1), "; box(0,0,0) =", box(0, 0, 0))

def series(ds, K):
    c = [1] + [0] * K
    for e in ds:
        for i in range(e, K + 1): c[i] += c[i - e]
    return c
K = 16
print("d = 2: m(2,k) = coefficients of 1/(1-t^2):", [cs(2, k) for k in range(K + 1)] == series([2], K))
print("d = 3: m(3,k) = coefficients of 1/(1-t^4):", [cs(3, k) for k in range(K + 1)] == series([4], K))
print("d = 4: m(4,k) = coefficients of 1/((1-t^2)(1-t^3)):",
      [cs(4, k) for k in range(K + 1)] == series([2, 3], K))
print("negative control d = 5: 1/((1-t^4)(1-t^8)) is wrong:", [cs(5, k) for k in range(K + 1)] ==
      series([4, 8], K), "; m(5,k) =", [cs(5, k) for k in range(13)])

def ops(d):
    a = sp.symbols('a0:%d' % (d + 1))
    A = lambda m: a[m] if 0 <= m <= d else 0
    def raise_(P):  # Omega a_i = (d - i + 1) a_{i-1}
        return sp.expand(sum(sp.diff(P, a[i]) * (d - i + 1) * A(i - 1) for i in range(d + 1)))
    def lower(P):  # Delta a_i = (i + 1) a_{i+1}
        return sp.expand(sum(sp.diff(P, a[i]) * (i + 1) * A(i + 1) for i in range(d + 1)))
    return a, raise_, lower

def kernel_dim(d, k):
    a, R, L = ops(d)
    mons = [sp.Mul(*c) for c in combinations_with_replacement(a, k)]
    cs_ = sp.symbols('c0:%d' % len(mons))
    P = sum(c * m for c, m in zip(cs_, mons))
    eqs = sp.Poly(R(P), *a).coeffs() + sp.Poly(L(P), *a).coeffs() if k > 0 else []
    if not eqs: return 1
    M = sp.Matrix([[sp.diff(e, c) for c in cs_] for e in eqs])
    return len(mons) - M.rank()
print("dim of common kernel of raising and lowering = m(d,k):")
for d, k in [(2, 1), (2, 2), (2, 4), (3, 2), (3, 4), (4, 2), (4, 3), (4, 4), (5, 4), (6, 2), (6, 3)]:
    print("  (d,k) = (%d,%d): kernel %d, Cayley-Sylvester %d" % (d, k, kernel_dim(d, k), cs(d, k)))

a, R, L = ops(2); disc2 = a[1]**2 - 4*a[0]*a[2]
print("quadratic: discrim killed:", R(disc2) == 0 and L(disc2) == 0, "; a0 killed:", R(a[0]) == 0 and L(a[0]) == 0)
a, R, L = ops(3); A_, B_, C_, D_ = a
disc3 = B_**2*C_**2 - 4*A_*C_**3 - 4*B_**3*D_ - 27*A_**2*D_**2 + 18*A_*B_*C_*D_
print("cubic: Cubic.discr killed:", R(disc3) == 0 and L(disc3) == 0)
a, R, L = ops(4)
I = 12*a[0]*a[4] - 3*a[1]*a[3] + a[2]**2
J = 72*a[0]*a[2]*a[4] + 9*a[1]*a[2]*a[3] - 27*a[0]*a[3]**2 - 27*a[4]*a[1]**2 - 2*a[2]**3
print("quartic: I killed:", R(I) == 0 and L(I) == 0, "; J killed:", R(J) == 0 and L(J) == 0)
print("quartic: Jacobian of (I, J) in (a0..a4) has rank 2 (algebraic independence):",
      sp.Matrix([[sp.diff(I, v) for v in a], [sp.diff(J, v) for v in a]]).subs(
          {a[0]: 1, a[1]: 0, a[2]: 2, a[3]: 0, a[4]: 3}).rank() == 2)

# invariance under explicit SL_2(Q) substitutions, f(x,y) -> f(px + qy, rx + sy)
x, y = sp.symbols('x y')
def coeffs_after(cf, g):
    d = len(cf) - 1; p, q, r, s = g
    f = sum(cf[i] * (p*x + q*y)**(d - i) * (r*x + s*y)**i for i in range(d + 1))
    P = sp.Poly(sp.expand(f), x, y)
    return [P.coeff_monomial(x**(d - i) * y**i) for i in range(d + 1)]
g = (2, 3, sp.Rational(1, 3), 1)  # det = 2 - 1 = 1
f4 = [1, -2, 5, 7, -3]
ev = lambda P, cf: P.subs(dict(zip(a, cf)))
print("I, J at f and at g.f (det g = 1):", ev(I, f4), ev(I, coeffs_after(f4, g)), ev(J, f4),
      ev(J, coeffs_after(f4, g)))
print("ArithStat checks: x^4 - y^4 has I =", ev(I, [1, 0, 0, 0, -1]), ", J =", ev(J, [1, 0, 0, 0, -1]))

# characteristic 2 negative control: a1 is invariant for binary quadratics over F_2
from itertools import product as P_
ok = True
for cf in P_(range(2), repeat=3):
    for gg in [(1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 1)]:
        new = [c % 2 for c in coeffs_after(list(cf), gg)]
        ok &= new[1] == cf[1]
print("negative control F_2: middle coefficient a1 of a binary quadratic is SL_2(F_2)-invariant:",
      ok, "(a degree-1 invariant, while m(2,1) =", cs(2, 1), ")")
