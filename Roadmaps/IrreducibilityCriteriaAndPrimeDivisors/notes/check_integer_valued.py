"""Checks for Layers 5 and 6 (integer-valued polynomials, fixed divisors, prime divisors).

Run: python3 -I check_integer_valued.py > check_integer_valued.out
"""
import math
import random
from fractions import Fraction

import sympy as sp

x = sp.symbols('x')
random.seed(5)


def binom_poly(k):
    return sp.expand(sp.prod([x - i for i in range(k)], sp.Integer(1)) / sp.Integer(math.factorial(k)))


def delta_coeffs(f, m):
    vals = [sp.Rational(f.subs(x, j)) for j in range(m + 1)]
    cs = []
    for k in range(m + 1):
        cs.append(sum((-1) ** (k - j) * math.comb(k, j) * vals[j] for j in range(k + 1)))
    return cs


print("== fixed divisor gcd_n f(n) = gcd(c_0..c_m), c_k = Delta^k f(0)")
for trial in range(400):
    m = random.randint(0, 6)
    c = [random.randint(-12, 12) for _ in range(m + 1)]
    if all(ci == 0 for ci in c):
        continue
    f = sp.expand(sum(c[k] * binom_poly(k) for k in range(m + 1)))
    assert delta_coeffs(f, m) == c
    g = 0
    for n in range(-40, 41):
        g = math.gcd(g, int(f.subs(x, n)))
    assert g == math.gcd(*[abs(ci) for ci in c]), (c, g)
    # m! f has integer coefficients (degree of f may be < m if c_m = 0; use deg f)
    d = sp.degree(f, x) if f != 0 else 0
    assert all(sp.Rational(co).q == 1 for co in sp.Poly(math.factorial(d) * f, x).all_coeffs())
print("random integer combinations of binomial polynomials: fixed divisor = gcd of the c_k; deg(f)! f in Z[x]")

print("== primitive f in Z[x] of degree m: fixed divisor divides m!")
for trial in range(300):
    m = random.randint(1, 6)
    co = [random.randint(-9, 9) for _ in range(m + 1)]
    if co[0] == 0 or math.gcd(*co) != 1:
        continue
    f = sum(co[i] * x ** (m - i) for i in range(m + 1))
    g = 0
    for n in range(-30, 31):
        g = math.gcd(g, int(f.subs(x, n)))
    assert math.factorial(m) % g == 0, (f, g)
print("ok; attained: x(x-1)...(x-m+1) has fixed divisor m!:",
      [math.gcd(*[int(sp.prod([n - i for i in range(m)])) for n in range(-20, 21)]) == math.factorial(m) for m in range(1, 8)])
print("negative control: non-primitive 6x has fixed divisor 6, not dividing 1! = 1;",
      "x^2 + x has fixed divisor", math.gcd(*[n * n + n for n in range(-10, 11)]), "dividing 2! = 2")
print("non-primitive negative control for the gcd(c_k): x^3 - x = 6 C(x,3) + 6 C(x,2) + 0 C(x,1)? c =",
      delta_coeffs(x ** 3 - x, 3), "fixed divisor", math.gcd(*[n ** 3 - n for n in range(-10, 11)]))

print("== rational functions with integer values")
R1 = (x ** 2 + 1) / (x + 1)  # = x - 1 + 2/(x+1)
vals = [n for n in range(-50, 51) if n != -1 and sp.Rational(R1.subs(x, n)).q == 1]
print("(x^2+1)/(x+1) integer at", vals, ": finitely many, so not a polynomial (consistent)")
R2 = sp.cancel((x ** 3 - x) / (6 * x + 6))  # = x(x-1)/6, not integer-valued, but a polynomial
print("(x^3-x)/(6x+6) =", R2, "is a polynomial; integer at n = 0, 1, 3, 4, 6, ...:",
      [n for n in range(0, 13) if sp.Rational(R2.subs(x, n)).q == 1])
print("junk value: RatFunc.eval at the pole x = -1 of 1/(x+1) is 0, an integer; finitely many poles do not",
      "affect the hypothesis 'integer at infinitely many integers'")

print("== prime divisors")


def has_root_mod(coeffs, p):
    return any(sum(c * pow(r, len(coeffs) - 1 - i, p) for i, c in enumerate(coeffs)) % p == 0 for r in range(p))


primes = list(sp.primerange(2, 2000))
schur = [1, 0, -11, 0, 36, 0, -36]
print("(x^2-2)(x^2-3)(x^2-6) = x^6 - 11x^4 + 36x^2 - 36 has a root mod p for every p < 2000:",
      all(has_root_mod(schur, p) for p in primes), "; no rational root:",
      all(sp.Poly(x ** 6 - 11 * x ** 4 + 36 * x ** 2 - 36, x).eval(r) != 0 for r in [1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 9, -9, 12, -12, 18, -18, 36, -36]))
print("a value is never 0, so a root mod p gives a nonzero value divisible by p")
print("x^2 + 1: primes without a root mod p below 60:", [p for p in primes if p < 60 and not has_root_mod([1, 0, 1], p)],
      "(all 3 mod 4)")
print("x^3 - 2: primes below 60 without a root:", [p for p in primes if p < 60 and not has_root_mod([1, 0, 0, -2], p)])
print("(2x - 1)(x^2 + 1): primes below 60 that are not prime divisors:",
      [p for p in primes if p < 60 and not has_root_mod([2, -1, 2, -1], p)], "(none: the rational root 1/2 gives every odd p, and f(1) = 2 gives p = 2)")
common = [p for p in primes if p < 200 and has_root_mod([1, 0, 1], p) and has_root_mod([1, 0, -2], p)]
print("common prime divisors of x^2+1 and x^2-2 below 200:", common, "(2 and p = 1 mod 8)")
print("Schur argument: f = x^2 + 1, f(1) = 2, known primes {2, 5}: f(1 + 2*10*k)/2 for k = 1..4 =",
      [((1 + 2 * 10 * k) ** 2 + 1) // 2 for k in range(1, 5)], "are 1 mod 10, so have a new prime factor")
print("negative control: constant f = 6 has prime divisors {2, 3} only; f = 0 has none")
print("integer-valued non-integral: x(x+1)/2 prime divisors include", sorted({p for p in primes[:10] if any((n * (n + 1) // 2) % p == 0 and n * (n + 1) != 0 for n in range(1, 50))}))
