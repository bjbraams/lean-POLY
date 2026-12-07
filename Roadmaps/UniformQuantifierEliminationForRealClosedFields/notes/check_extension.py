"""Checks for Layers 2 and 6: the negative control for uniformity (an archimedean condition), and
the extension of semialgebraic sets from the real algebraic numbers to the reals."""
import sympy as sp

t, x = sp.symbols('t x')

# 1. Negative control for IsUniformlySemialgebraic: S(x) = "exists n in N, |x| <= n" holds for every
#    real x, so over R it is the semialgebraic set univ. In an ordered field containing an infinite
#    element (here R(t) ordered by t > every real, signs read off leading coefficients at t -> oo)
#    the element t fails S, while the constant description "univ" would accept it. Signs of n - t:
def sign_at_infinity(expr):
    num, den = sp.fraction(sp.together(expr))
    return int(sp.sign(sp.Poly(num, t).LC())) * int(sp.sign(sp.Poly(den, t).LC()))
print('sign(n - t) for n = 0..5 in R(t), t infinite:', [sign_at_infinity(n - t) for n in range(6)])
print('so t satisfies no |x| <= n: S is not decided by one sign condition in all real closed fields')

# 2. Independence of the description (6.3). Over the real algebraic numbers, the set {x^2 < 2} is
#    also described by (x - r)(x + r) < 0 with r = sqrt 2 algebraic, and by -r < x < r.
#    The three descriptions define the same subset of R (tested on rationals and some reals).
r = sp.sqrt(2)
descs = [lambda v: v**2 < 2, lambda v: (v - r) * (v + r) < 0, lambda v: (-r < v) and (v < r)]
pts = [sp.Rational(k, 7) for k in range(-14, 15)] + [sp.pi / 3, -sp.E / 2, sp.sqrt(3), r, -r]
print('three descriptions of {x^2 < 2} agree on test reals:',
      all(len({bool(d(v)) for d in descs}) == 1 for v in pts))

# 3. Negative control for the definition (BPR p. 72): S = [0, 4] in the real algebraic numbers
#    equals ([0, pi) U (pi, 4]) intersected with the algebraic numbers, but only [0, 4] is the
#    extension; pi itself is in the extension of the description x (4 - x) >= 0.
print('pi is algebraic:', sp.pi.is_algebraic, '; pi in Ext([0,4]) via x(4-x) >= 0:',
      bool(sp.pi * (4 - sp.pi) >= 0), '; pi in [0,pi) U (pi,4]:', False)

# 4. Finite sets (BPR Exercise 2.16): {sqrt 2} described by x^2 - 2 = 0 and x > 0 has the
#    extension {sqrt 2} in R: the real solutions of the description.
sols = [s for s in sp.solve(x**2 - 2, x) if s > 0]
print('real solutions of x^2 - 2 = 0, x > 0:', sols)

# 5. Trace (6.3): Ext(S) restricted to the algebraic numbers is S. For S = {x^2 < 2} the algebraic
#    test points in the extension are exactly those in S.
alg = [sp.Rational(k, 5) for k in range(-10, 11)] + [sp.sqrt(2) - sp.Rational(1, 100), sp.root(2, 3)]
print('trace of the extension equals S on algebraic test points:',
      all(bool(descs[1](v)) == bool(v**2 < 2) for v in alg))
