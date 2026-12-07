"""Checks for Layer 2 (Osada and Brauer).

Run: python3 -I check_dominant.py > check_dominant.out
"""
import itertools
import random

import mpmath as mp
import sympy as sp

mp.mp.dps = 50
x = sp.symbols('x')
random.seed(2)


def roots_abs(f):
    p = sp.Poly(f, x)
    rs = mp.polyroots([mp.mpf(int(c)) for c in p.all_coeffs()], maxsteps=400, extraprec=200)
    return [abs(r) for r in rs]


def irreducible(f):
    fl = sp.factor_list(f)
    return len(fl[1]) == 1 and fl[1][0][1] == 1


print("== Osada (a): random monic f with |a0| = p prime > 1 + sum |a_i|, i = 1..n-1")
cnt = 0
for n in range(1, 8):
    for _ in range(60):
        a = [random.randint(-3, 3) for _ in range(n - 1)]
        s = 1 + sum(abs(c) for c in a)
        p = sp.nextprime(s + random.randint(0, 5))
        sign = random.choice([1, -1])
        f = x ** n + sum(a[i - 1] * x ** i for i in range(1, n)) + sign * p
        assert all(r > 1 for r in roots_abs(f)), f
        assert irreducible(f), f
        cnt += 1
print("cases:", cnt, "all roots outside the closed unit disc, all irreducible")
print("x^3 + x + 3 irreducible:", irreducible(x ** 3 + x + 3))
print("negative control x^2 + 3x + 2 = (x+1)(x+2): p = 2, 1 + 3 = 4 > 2:", sp.factor(x ** 2 + 3 * x + 2))
print("prime needed: x^2 + 5x + 6 has |a0| = 6 > 1 + 5? no; x^2 + x + 6 vs (x^2+x+6) irreducible;",
      "composite example x^2 + 2x - 8? |a0|=8 > 3:", sp.factor(x ** 2 + 2 * x - 8))
print("== Osada (b): equality p = 1 + sum |a_i| and no root of unity among the roots")
print("x^2 + x + 2:", sp.factor(x ** 2 + x + 2), "roots abs", [mp.nstr(r, 8) for r in roots_abs(x ** 2 + x + 2)])
print("x^2 + x - 2 (root 1):", sp.factor(x ** 2 + x - 2))
print("x^3 - x^2 + x - 3? p=3 = 1+1+1:", sp.factor(x ** 3 - x ** 2 + x - 3))
eq_cnt = 0
bad = []
for n in range(2, 7):
    for coeffs in itertools.product(range(-2, 3), repeat=n - 1):
        s = 1 + sum(abs(c) for c in coeffs)
        if not sp.isprime(s):
            continue
        for sign in (1, -1):
            f = x ** n + sum(coeffs[i - 1] * x ** i for i in range(1, n)) + sign * s
            # roots of unity among roots: check gcd with x^k - 1 for k up to 2n+2 (enough for degree n)
            has_ru = any(sp.gcd(f, x ** k - 1) != 1 for k in range(1, 4 * n + 3))
            if has_ru:
                continue
            eq_cnt += 1
            if not irreducible(f):
                bad.append(f)
print("equality cases without roots of unity:", eq_cnt, "reducible ones:", bad)

print("== Brauer: x^n - c1 x^(n-1) - ... - cn, c1 >= ... >= cn >= 1")
bcnt = 0
for n in range(1, 8):
    for _ in range(40):
        c = sorted([random.randint(1, 6) for _ in range(n)], reverse=True)
        f = x ** n - sum(c[i - 1] * x ** (n - i) for i in range(1, n + 1))
        ra = roots_abs(f)
        outer = [r for r in ra if r >= 1]
        assert len(outer) == 1, (f, ra)
        if n >= 2:
            assert all(abs(r - 1) > mp.mpf("1e-30") for r in ra), f
        assert irreducible(f), f
        bcnt += 1
print("cases:", bcnt, "exactly one root with |z| >= 1, none on the circle for n >= 2 (n = 1, c1 = 1 gives x - 1), all irreducible")
print("c = (1,1,...,1): x^4 - x^3 - x^2 - x - 1 roots abs",
      [mp.nstr(r, 10) for r in roots_abs(x ** 4 - x ** 3 - x ** 2 - x - 1)])
print("(x - 1) p for c = (2,1): ", sp.expand((x - 1) * (x ** 2 - 2 * x - 1)),
      "Perron equality |b1| = 3 = 1 + 1 + 1, and (x-1)p(1) = 0")
print("negative control: non-monotone c = (1, 2): x^2 - x - 2 =", sp.factor(x ** 2 - x - 2))
print("negative control: c_n = 0 allowed? c=(1,0): x^2 - x =", sp.factor(x ** 2 - x))
print("negative control: c = (3, 3, 4) increasing tail: ", sp.factor(x ** 3 - 3 * x ** 2 - 3 * x - 4))
