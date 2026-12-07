# Checks for Layers 5-6 of CyclotomicPolynomialsAndMahlerMeasure.
# Run: python3 -I kronecker_mahler_checks.py > kronecker_mahler_checks.out
import numpy as np
import mpmath as mp
from sympy import symbols, Poly, minimal_polynomial, cos, pi, Rational, nroots, sqrt, cyclotomic_poly

mp.mp.dps = 30
x, y = symbols('x y')


def mahler1(coeffs_high_first):
    """One-variable Mahler measure |a_d| prod max(1,|root|), mpmath."""
    c = [mp.mpc(v) for v in coeffs_high_first]
    while c and c[0] == 0:
        c = c[1:]
    if not c:
        return mp.mpf(0)
    if len(c) == 1:
        return abs(c[0])
    roots = mp.polyroots(c, maxsteps=200, extraprec=60)
    M = abs(c[0])
    for r in roots:
        M *= max(1, abs(r))
    return M


print("== Layer 5: Kronecker")
for name, f in [("Phi1*Phi2*Phi3", Poly((x - 1) * (x + 1) * (x**2 + x + 1), x)),
                ("-Phi3", Poly(-(x**2 + x + 1), x)),
                ("x^2*Phi6", Poly(x**2 * (x**2 - x + 1), x)),
                ("x^3-x-1 (control)", Poly(x**3 - x - 1, x)),
                ("2x-1 (not monic, control)", Poly(2 * x - 1, x)),
                ("x(x-1) (f(0)=0)", Poly(x * (x - 1), x))]:
    print(f" M({name}) = {mp.nstr(mahler1(f.all_coeffs()), 15)}")
# 2x - 1: monic fails; all roots in the closed unit disc; f(0) != 0; not a product of Phi_n
print(" 2x-1: root 1/2 in the closed disc, f(0) = -1 != 0, leading coefficient 2: not +-prod Phi_n")
print(" x(x-1): monic, roots 0, 1 in the closed disc, f(0) = 0: not a product of Phi_n, but"
      " M = 1 and x(x-1) = X^1 * Phi_1 in the M = 1 classification")

print("== 2 cos(r pi)")
for r in [Rational(2, 7), Rational(1, 5), Rational(1, 6), Rational(2, 9), Rational(1, 1),
          Rational(1, 2), Rational(3, 10)]:
    beta = 2 * cos(r * pi)
    mp_ = minimal_polynomial(beta, x)
    rts = Poly(mp_, x).nroots(n=20)
    ok = all(abs(complex(z).imag) < 1e-15 and abs(complex(z).real) <= 2 + 1e-15 for z in rts)
    print(f" r = {r}: minpoly {mp_}, roots real in [-2,2]: {ok}")
for name, mpol in [("golden ratio x^2-x-1", x**2 - x - 1), ("1+sqrt2: x^2-2x-1", x**2 - 2 * x - 1),
                   ("x^3-3x+1", x**3 - 3 * x + 1), ("x^2-5 (sqrt5)", x**2 - 5)]:
    rts = Poly(mpol, x).nroots(n=20)
    print(f" {name}: roots {[complex(z).real for z in rts]}, all in [-2,2]:",
          all(abs(complex(z).real) <= 2 for z in rts))
print(" golden ratio = 2cos(pi/5):", mp.nstr((1 + mp.sqrt(5)) / 2 - 2 * mp.cos(mp.pi / 5), 5))
print(" control beta = 1/2: real, in [-2,2], not integral; 2cos(r pi) = 1/2 would give cos(r pi) = 1/4,"
      " excluded by Niven (rational values of 2cos(r pi) are 0, +-1, +-2)")


# ---------- several variables ----------

def m1_values(coeff_rows, ys):
    """For P(x,y) = sum_j c_j(y) x^j given as rows (list of polys in y, low first), compute the
    one-variable log Mahler measure in x at each y on the unit circle."""
    out = []
    for yy in ys:
        c = [sum(complex(a) * yy**k for k, a in enumerate(row)) for row in coeff_rows]
        out.append(float(mp.log(mahler1(list(reversed(c))))) if any(abs(v) > 0 for v in c) else 0.0)
    return np.array(out)


def m_iterated(coeff_rows, N=4000):
    ts = (np.arange(N) + 0.5) / N
    ys = np.exp(2j * np.pi * ts)
    return m1_values(coeff_rows, ys).mean()


def m_direct(f, N=1500):
    ts = (np.arange(N) + 0.5) / N
    X = np.exp(2j * np.pi * ts)[:, None]
    Y = np.exp(2j * np.pi * ts)[None, :]
    v = np.abs(f(X, Y))
    with np.errstate(divide='ignore'):
        L = np.where(v > 0, np.log(np.where(v > 0, v, 1)), 0.0)
    return L.mean()


print("== Layer 6: several variables")
L2 = mp.nsum(lambda n: 1 / (3 * n + 1)**2 - 1 / (3 * n + 2)**2, [0, mp.inf])
smyth = 3 * mp.sqrt(3) / (4 * mp.pi) * L2
print(" Smyth: m(1+x+y) = 3sqrt3/(4pi) L(chi_-3, 2) =", mp.nstr(smyth, 12))
# rows: coefficient of x^j as polynomial in y (low first)
P1 = [[1, 1], [1]]  # 1 + y + x
print(" m(1+x+y), iterated Jensen (x inner):", round(m_iterated(P1), 6))
print(" m(1+x+y), direct midpoint grid 1500^2:", round(m_direct(lambda X, Y: 1 + X + Y), 6))
print(" m(x+y) =", round(m_iterated([[0, 1], [1]]), 6), " (expected 0)")
print(" m(2+xy) =", round(m_iterated([[2], [0, 1]]), 6), " log 2 =", round(float(mp.log(2)), 6))
prod = lambda X, Y: (1 + X + Y) * (2 + X)
print(" m((1+x+y)(2+x)) direct =", round(m_direct(prod), 5), " m(1+x+y)+log2 =",
      round(float(smyth + mp.log(2)), 5))
print(" one variable: m(x-2) =", round(m_iterated([[-2], [1]]), 6))
# rename: 1 + x + y with a dummy variable z has the same measure; collapse x, y -> x gives 1 + 2x
print(" non-injective rename control: m(1+2x) =", float(mp.log(2)), " vs m(1+x+y) =", float(smyth))
# powers of variables: 1 + x^2 + y^3
print(" m(1+x^2+y^3) direct =", round(m_direct(lambda X, Y: 1 + X**2 + Y**3), 5),
      " = m(1+x+y) =", round(float(smyth), 5))
print(" exponent 0 control: 1 + x^0 + y = 2 + y, m = log 2 =", round(float(mp.log(2)), 5))
# leading coefficient bound: P = y + x(2+y), lc in x = 2 + y
print(" P = y + (2+y)x: m(P) =", round(m_iterated([[0, 1], [2, 1]]), 6), " m(lc) = m(2+y) =",
      round(float(mp.log(2)), 6))
print(" P = 1 + x + y: m(lc) = m(1) = 0 <=", round(float(smyth), 6))
print(" P = x y - 3 as poly in x: lc = y, m(lc) = 0 <= m(P) =", round(m_iterated([[-3], [0, 1]]), 6))
# integer polynomials: m >= 0; control with coefficient 1/2
for name, rows in [("1+x+y", P1), ("x-y", [[0, -1], [1]]), ("1+x+y-xy", [[1, 1], [1, -1]]),
                   ("2xy+x+y+3", [[3, 1], [1, 2]])]:
    print(f" integer {name}: m = {round(m_iterated(rows), 6)}")
print(" control 1/2 + x/4 (not integral): m = log(1/2) =", round(m_iterated([[0.5], [0.25]]), 6))
# coefficient bounds
for name, rows, coeffs, d in [("(1+x)(1+y)", [[1, 1], [1, 1]], [1, 1, 1, 1], (1, 1)),
                              ("1+x+y", P1, [1, 1, 1], (1, 1)),
                              ("1+x+y-xy", [[1, 1], [1, -1]], [1, 1, 1, 1], (1, 1)),
                              ("(1+x)^2(1+y)", [[1, 1], [2, 2], [1, 1]], [1, 1, 2, 2, 1, 1], (2, 1))]:
    m = m_iterated(rows)
    M = float(np.exp(m))
    L = sum(abs(c) for c in coeffs)
    l2 = float(np.sqrt(sum(abs(c)**2 for c in coeffs)))
    print(f" {name}: M = {M:.6f}, L = {L}, 2^(d1+d2) M = {2**sum(d) * M:.6f}, sqrt(sum a^2) = {l2:.6f};"
          f" M <= l2 <= L: {M <= l2 + 1e-9 <= L + 1e-9}, L <= 2^d M: {L <= 2**sum(d) * M + 1e-6}")
# coefficient bound for (1+x)^2 (1+y): coefficient of x^1 y^0 is 2 <= C(2,1) C(1,0) M = 2 * 1
print(" (1+x)^2(1+y): coefficient 2 at x y^0 vs C(2,1) C(1,0) M = 2: sharp")
print(" control: without the binomial factors, |a| <= M fails: 2 > 1")
print(" Catalan control: m(1+x+y-xy) = 2/pi * G =", round(float(2 / mp.pi * mp.catalan), 6))
