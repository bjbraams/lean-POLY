"""Checks for Layers 2-4: Tarski queries of specialized integer families and uniform elimination,
compared on a grid of rational parameters by exact computation in sympy."""
import itertools
import sympy as sp

X = sp.symbols('X')

def sgn(v):
    return int(sp.sign(v))

def real_roots(p):
    p = sp.Poly(p, X)
    if p.is_zero:
        return []
    if p.degree() == 0:
        return []
    return sorted(set(sp.real_roots(p)), key=float)

def tarski_query(P, q):
    return sum(sgn(sp.Poly(q, X).eval(r)) for r in real_roots(P))

grid = [sp.Rational(k, 2) for k in range(-4, 5)]

# 1. TaQ(1, X^2 - a) = number of real roots: 2, 1, 0 as sign(a) = +, 0, -.
ok = all(tarski_query(X**2 - a, 1) == {1: 2, 0: 1, -1: 0}[sgn(a)] for a in grid)
print('TaQ(1, X^2 - a) = 2,1,0 by sign(a):', ok)

# 2. Root family whose degree drops: P = a X^2 + X. a != 0: roots 0, -1/a; a = 0: root 0.
ok = all(tarski_query(a * X**2 + X, 1) == (2 if a != 0 else 1) for a in grid)
print('TaQ(1, a X^2 + X) = 2 if a != 0 else 1:', ok)
# Tarski query against Q = X: sign sum over roots {0, -1/a}: sign(-1/a) = -sign(a).
ok = all(tarski_query(a * X**2 + X, X) == (-sgn(a) if a != 0 else 0) for a in grid)
print('TaQ(X, a X^2 + X) = -sign(a):', ok)
# Root family specializing to zero: P = a X, a = 0 gives TaQ = 0 (no roots of the zero polynomial).
print('TaQ(1, 0) = 0:', tarski_query(sp.Integer(0) * X, 1) == 0)

# 3. Uniform elimination: exists t, a t^2 + b t + c = 0  iff
#    (a != 0 and b^2 - 4ac >= 0) or (a = 0 and b != 0) or (a = b = c = 0).
def solvable(a, b, c):
    p = a * X**2 + b * X + c
    if sp.Poly(p, X).is_zero:
        return True
    return len(real_roots(p)) > 0
def description(a, b, c):
    return (a != 0 and b**2 - 4*a*c >= 0) or (a == 0 and b != 0) or (a == 0 and b == 0 and c == 0)
small = [sp.Integer(k) for k in range(-2, 3)]
ok = all(solvable(a, b, c) == description(a, b, c) for a, b, c in itertools.product(small, repeat=3))
print('exists t, a t^2 + b t + c = 0 matches the sign description on {-2..2}^3:', ok)
# Negative control: dropping the degenerate strata (only b^2 - 4ac >= 0) is wrong at (0, 0, 1)
# (claims solvable; it is not) and correct at (0,1,5) only by accident.
print('negative control (0,0,1): discriminant test says', sp.Integer(0)**2 - 0 >= 0,
      'but solvable =', solvable(0, 0, 1))

# 4. exists t, t^2 = x  iff  x >= 0
ok = all((len(real_roots(X**2 - x)) > 0) == (x >= 0) for x in grid)
print('exists t, t^2 = x  iff  x >= 0:', ok)

# 5. Strictly positive root of X^3 + aX + b (BPR Exercise 2.14) is not used; instead the
#    projection of the circle x^2 + y^2 = 1 to x is [-1, 1], and of x y = 1 is x != 0.
ok1 = all((len(real_roots(X**2 + x**2 - 1)) > 0) == (-1 <= x <= 1) for x in grid)
ok2 = all((len(real_roots(x * X - 1)) > 0) == (x != 0) for x in grid)
print('projection of the circle = [-1,1]:', ok1, '; projection of xy = 1 is x != 0:', ok2)

# 6. Reduction to a monic polynomial (3.1): TaQ(Q, P) = TaQ(a^deg Q * Q.scaleRoots a, N), where N is
#    the integral normalization of P and a its leading coefficient; without rescaling it fails.
def integral_normalization(P):
    p = sp.Poly(P, X); n = p.degree(); a = p.LC()
    return sum((1 if i == n else p.coeff_monomial(X**i) * a**(n - 1 - i)) * X**i for i in range(n + 1))
def rescale(Q, a):
    q = sp.Poly(Q, X); m = q.degree()
    return sp.expand(a**m * sum(q.coeff_monomial(X**i) * a**(m - i) * X**i for i in range(m + 1)))
for P, Q in [(2*X - 2, X), (2*X - 3, X - 2), (3*X**2 - 1, X), (-2*X**2 + X + 1, X**2 - X)]:
    a = sp.Poly(P, X).LC(); N = integral_normalization(P)
    print('P =', P, 'Q =', Q, ': TaQ =', tarski_query(P, Q), '| normalized with rescaling =',
          tarski_query(N, rescale(Q, a)), '| without rescaling =', tarski_query(N, Q))

# 7. One-variable sets (1.3): {x^3 - x >= 0} = {-1, 0, 1} U (-1, 0) U (1, oo), tested on a grid.
grid2 = [sp.Rational(k, 4) for k in range(-12, 13)]
desc = lambda v: v in (-1, 0, 1) or (-1 < v < 0) or v > 1
print('{x^3 - x >= 0} matches points and intervals:', all((v**3 - v >= 0) == desc(v) for v in grid2))
