"""Checks for Layer 4 (Ljunggren's classification of x^n + e x^m + e').

Run: python3 -I check_trinomial.py > check_trinomial.out
"""
import math

import sympy as sp

x = sp.symbols('x')


def exceptional(n, m, e, e2):
    d = math.gcd(n, m)
    n1, m1 = n // d, m // d
    return (n1 + m1) % 3 == 0 and ((n1 % 2 == 1 and m1 % 2 == 1 and e == 1)
                                   or (n1 % 2 == 0 and e2 == 1)
                                   or (m1 % 2 == 0 and e == e2))


cases = 0
exc_cases = 0
for n in range(3, 31):
    for m in range(1, n):
        if not 2 * m < n:
            continue
        for e in (1, -1):
            for e2 in (1, -1):
                f = x ** n + e * x ** m + e2
                fl = sp.factor_list(f)
                irr = len(fl[1]) == 1 and fl[1][0][1] == 1
                exc = exceptional(n, m, e, e2)
                assert irr == (not exc), (n, m, e, e2, fl)
                d = math.gcd(n, m)
                n1, m1 = n // d, m // d
                # common roots of f and its reversal x^n f(1/x) are roots of unity of order dividing 6d
                rev = sp.expand(x ** n * f.subs(x, 1 / x))
                g = sp.gcd(f, rev)
                if sp.degree(g, x) > 0:
                    assert sp.rem(x ** (6 * d) - 1, g, x) == 0, (n, m, e, e2, g)
                if exc:
                    q = x ** (2 * d) + (e ** m1) * (e2 ** n1) * x ** d + 1
                    quo, r = sp.div(f, q, x)
                    assert r == 0, (n, m, e, e2)
                    flq = sp.factor_list(quo)
                    assert len(flq[1]) == 1 and flq[1][0][1] == 1, (n, m, e, e2, flq)
                    # the opposite sign of the middle term is wrong in these cases
                    qbad = x ** (2 * d) - (e ** m1) * (e2 ** n1) * x ** d + 1
                    assert sp.rem(f, qbad, x) != 0, (n, m, e, e2)
                    exc_cases += 1
                cases += 1
print("trinomials x^n + e x^m + e', 3 <= n <= 30, 1 <= m, 2m < n:", cases)
print("exceptional cases (all of the form (x^2d + e^m1 e'^n1 x^d + 1) * irreducible):", exc_cases)
print("common roots with the reversal divide x^(6d) - 1 in every case")
print("negative control: the factor with the opposite middle sign never divides (checked)")
print("== n = 2m excluded: x^36 - x^18 + 1 =", "irreducible" if len(sp.factor_list(x ** 36 - x ** 18 + 1)[1]) == 1 else "reducible",
      "; Phi_108 equal:", sp.expand(sp.cyclotomic_poly(108, x) - (x ** 36 - x ** 18 + 1)) == 0)
print("   x^4 + x^2 + 1 =", sp.factor(x ** 4 + x ** 2 + 1), "(n = 2m, exceptional pattern not covered)")
print("== Selmer: x^n + x + 1")
for n in range(1, 31):
    f = x ** n + x + 1
    fl = sp.factor_list(f)
    irr = len(fl[1]) == 1 and fl[1][0][1] == 1
    assert irr == (n == 2 or n % 3 != 2), n
print("irreducible iff n = 2 or n mod 3 != 2, for n = 1..30;", "x^5 + x + 1 =", sp.factor(x ** 5 + x + 1))
print("x^n - x - 1 irreducible for n = 2..30:",
      all(len(sp.factor_list(x ** n - x - 1)[1]) == 1 for n in range(2, 31)))

print("== common roots with the mirror for every 0 < m < n <= 24 (not only 2m < n)")
bad = []
for n in range(2, 25):
    for m in range(1, n):
        d = math.gcd(n, m)
        for e in (1, -1):
            for e2 in (1, -1):
                f = x ** n + e * x ** m + e2
                mir = sp.expand(x ** n * f.subs(x, 1 / x))
                g = sp.gcd(f, mir)
                if sp.degree(g, x) > 0 and sp.rem(x ** (6 * d) - 1, g, x) != 0:
                    bad.append((n, m, e, e2))
print("violations of z^(6d) = 1:", bad)
