"""Checks for Layer 3 (polynomials with small values; truncated exponential).

Run: python3 -I check_small_values.py > check_small_values.out
"""
import itertools
import math
import random
from fractions import Fraction

import sympy as sp

x = sp.symbols('x')
random.seed(3)


def irreducible_Q(f):
    fl = sp.factor_list(sp.Poly(f, x, domain='QQ'))
    return len(fl[1]) == 1 and fl[1][0][1] == 1


print("== Polya's lemma: g in Z[x] of degree k, k+1 distinct integers => some |g(d)| >= k!/2^k")
worst = {}
for k in range(0, 7):
    best = None
    # the extremal case: nodes 0..k and g with leading coefficient 1 minimising max |g(i)|
    for _ in range(3000):
        coeffs = [1] + [random.randint(-6, 6) for _ in range(k)]
        g = sum(c * x ** (k - i) for i, c in enumerate(coeffs))
        m = max(abs(int(g.subs(x, i))) for i in range(k + 1))
        best = m if best is None else min(best, m)
    worst[k] = best
    assert best >= Fraction(math.factorial(k), 2 ** k)
    print(f"k={k}: min over samples of max|g(i)|, i=0..k: {best}; bound k!/2^k = {Fraction(math.factorial(k), 2 ** k)}")
print("(random sampling only; the lemma is proved by the Lagrange leading-coefficient formula)")

print("== Polya's theorem examples (m = ceil(n/2), bound m!/2^m)")
for n in range(1, 13):
    m = (n + 1) // 2
    print(f"n={n}: m={m}, m!/2^m = {Fraction(math.factorial(m), 2 ** m)} = {float(Fraction(math.factorial(m), 2 ** m)):.4f}")
f = 2 * (sp.prod([x - i for i in range(1, 11)]) + 1)
vals = [abs(int(f.subs(x, i))) for i in range(1, 11)]
print("f = 2((x-1)...(x-10)+1): values at 1..10:", vals, "bound 5!/2^5 = 3.75; irreducible over Q:",
      irreducible_Q(f), "; content 2, so reducible in Z[x]")
print("for n <= 6 the bound m!/2^m is below 1, so no integer value qualifies: the theorem is vacuous there")
# negative control: the strict bound; (x-1)(x-2)(x-3)(x-4)+1 = (x^2-5x+5)^2 times (x^2-5x+5)^2 has degree 8
q = (x ** 2 - 5 * x + 5) ** 2
f8 = sp.expand(q * q)
print("negative control: f = (x^2-5x+5)^4 (degree 8, bound 3/2) takes value 1 at x = 1..4 only;",
      "values at 0..5:", [int(f8.subs(x, i)) for i in range(0, 6)])

print("== Schur, sign -1: prod (x - a_i) - 1 irreducible (all subsets of {-3..3} of size 1..6)")
cnt = 0
for n in range(1, 7):
    for s in itertools.combinations(range(-3, 4), n):
        f = sp.expand(sp.prod([x - a for a in s]) - 1)
        assert irreducible_Q(f), s
        cnt += 1
print("cases:", cnt)

print("== Schur, sign +1: prod (x - a_i) + 1 reducible exactly for {c, c+2} and {c..c+3}")
cnt = 0
red = []
for n in range(1, 8):
    for s in itertools.combinations(range(-4, 5), n):
        f = sp.expand(sp.prod([x - a for a in s]) + 1)
        irr = irreducible_Q(f)
        exc = (n == 2 and s[1] - s[0] == 2) or (n == 4 and s[3] - s[0] == 3)
        assert irr == (not exc), s
        if not irr:
            fl = sp.factor_list(f)
            assert len(fl[1]) == 1 and fl[1][0][1] == 2, (s, fl)
            red.append(s)
        cnt += 1
print("cases:", cnt, "reducible (all squares):", len(red), "e.g.", red[:3])
print("(x)(x-2)+1 =", sp.factor(x * (x - 2) + 1), "; x(x-1)(x-2)(x-3)+1 =", sp.factor(x * (x - 1) * (x - 2) * (x - 3) + 1))
print("negative control: {0,1,2,4} (not consecutive):", sp.factor(x * (x - 1) * (x - 2) * (x - 4) + 1))

print("== Schur squares: prod (x - a_i)^2 + 1 irreducible")
cnt = 0
for n in range(1, 6):
    for s in itertools.combinations(range(-3, 4), n):
        f = sp.expand(sp.prod([(x - a) ** 2 for a in s]) + 1)
        assert irreducible_Q(f), s
        cnt += 1
print("cases:", cnt)
print("negative control (sign -1): (x-1)^2 (x-2)^2 - 1 =", sp.factor((x - 1) ** 2 * (x - 2) ** 2 - 1))

print("== truncated exponential e_n = sum_{k<=n} x^k/k!")
for n in range(1, 21):
    e = sum(sp.Rational(1, math.factorial(k)) * x ** k for k in range(n + 1))
    assert irreducible_Q(e), n
print("irreducible over Q for n = 1..20")
print("n = 0: e_0 = 1 is a unit (not irreducible)")
e4 = sp.expand(24 * sum(sp.Rational(1, math.factorial(k)) * x ** k for k in range(5)))
print("4! e_4 =", e4, "; coefficient of x^3 is", sp.Poly(e4, x).coeff_monomial(x ** 3),
      "not divisible by 3: Eisenstein at p = 3 fails")


def vp(n, p):
    if n == 0:
        return math.inf
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vpq(q, p):
    q = Fraction(q)
    return vp(q.numerator, p) - vp(q.denominator, p)


def lower_hull(points):
    pts = sorted(points)
    hull = []
    for P in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (P[0] - x1) >= (P[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(P)
    return hull


print("== Coleman: vertices of the p-adic Newton polygon of e_n at N_t = p^t floor(n/p^t)")
bad = 0
for p in [2, 3, 5, 7]:
    for n in range(1, 60):
        pts = [(j, Fraction(-vp(math.factorial(j), p))) for j in range(n + 1)]
        hull = lower_hull(pts)
        vx = sorted({h[0] for h in hull})
        expected = sorted({p ** t * (n // p ** t) for t in range(0, 12)})
        if vx != expected:
            bad += 1
            print("mismatch", p, n, vx, expected)
        # slopes (in coefficient coordinates) on [N_{t+1}, N_t] equal (p^t - 1)/((p-1) p^t) up to sign
        for (a, ya), (b, yb) in zip(hull, hull[1:]):
            s = (yb - ya) / (b - a)
            # find t with a = N_{t+1}, b = N_t
            ts = [t for t in range(12) if p ** (t + 1) * (n // p ** (t + 1)) == a and p ** t * (n // p ** t) == b]
            assert ts, (p, n, a, b)
            t = ts[0]
            assert s == -Fraction(p ** t - 1, (p - 1) * p ** t), (p, n, a, b, s)
print("vertex/slope mismatches:", bad)
print("slope denominators p^t; with p^k | n every slope has t >= k, so p^k divides the degree of every factor")
