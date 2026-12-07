# Checks of 8.3 (third revision): least N with all coefficients of (x+y)^N f positive.
import sympy as sp
x, y = sp.symbols('x y')
def least_N(f, Nmax):
    d = sp.Poly(f, x, y).total_degree()
    for N in range(Nmax + 1):
        P = sp.Poly(sp.expand((x + y)**N * f), x, y)
        if all(P.coeff_monomial(x**i * y**(N + d - i)) > 0 for i in range(N + d + 1)):
            return N
    return None
for e in (sp.Rational(1, 10), sp.Rational(1, 40)):
    print('eps', e, 'least N', least_N((x - y)**2 + e*(x + y)**2, 100))
g = x**2 - x*y + y**2
print('x^2-xy+y^2 least N', least_N(g, 20))
print(sp.expand((x + y)**2 * g)); print(sp.expand((x + y)**3 * g))
print('(x^2-2y^2)^2 up to 60:', least_N((x**2 - 2*y**2)**2, 60))
for N in range(0, 30):
    P = sp.Poly(sp.expand((x + y)**N * (x - y)**2), x, y)
    assert min(P.coeffs()) <= -1 or N == 0 and min(P.coeffs()) <= -1
print('(x+y)^N (x-y)^2 has a coefficient <= -1 for N < 30')
