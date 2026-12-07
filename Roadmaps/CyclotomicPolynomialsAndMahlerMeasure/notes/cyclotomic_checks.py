# Checks for Layers 1-4 of CyclotomicPolynomialsAndMahlerMeasure (exact integer arithmetic).
# Run: python3 -I cyclotomic_checks.py > cyclotomic_checks.out
from functools import lru_cache
from math import gcd, comb
import sympy
from sympy import Poly, symbols, discriminant, resultant, primerange, factorint, totient

x = symbols('x')


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                r[i + j] += u * v
    return r


def pdivexact(a, b):
    # exact division of integer polynomials (coefficient lists, low degree first), b monic
    a = a[:]
    q = [0] * (len(a) - len(b) + 1)
    for k in range(len(q) - 1, -1, -1):
        c = a[k + len(b) - 1]
        q[k] = c
        for j, v in enumerate(b):
            a[k + j] -= c * v
    assert all(v == 0 for v in a), "inexact division"
    return q


@lru_cache(None)
def cyc(n):
    if n == 0:
        return (1,)
    xn = [-1] + [0] * (n - 1) + [1]
    for d in sympy.divisors(n):
        if d < n:
            xn = pdivexact(xn, list(cyc(d)))
    while len(xn) > 1 and xn[-1] == 0:
        xn.pop()
    return tuple(xn)


def comp_neg(a):
    return tuple(((-1) ** i) * c for i, c in enumerate(a))


def expand(a, k):
    r = [0] * ((len(a) - 1) * k + 1)
    for i, c in enumerate(a):
        r[i * k] = c
    return tuple(r)


def rad(n):
    r = 1
    for p in factorint(n):
        r *= p
    return r


def coeff(a, i):
    return a[i] if 0 <= i < len(a) else 0


print("== 1.1 Phi_{2n}(x) = Phi_n(-x) for odd n > 1")
bad = [n for n in range(3, 400, 2) if cyc(2 * n) != comp_neg(cyc(n))]
print("odd 3..399 failures:", bad)
print("n = 1 (negative control): Phi_2 =", cyc(2), " Phi_1(-x) =", comp_neg(cyc(1)),
      " equal:", cyc(2) == comp_neg(cyc(1)))
print("n = 2 (even, negative control): Phi_4 =", cyc(4), " Phi_2(-x) =", comp_neg(cyc(2)),
      " equal:", cyc(4) == comp_neg(cyc(2)))

print("== 1.2 Phi_n(x) = Phi_rad(n)(x^(n/rad n)) for n >= 1")
bad = [n for n in range(1, 400) if cyc(n) != expand(cyc(rad(n)), n // rad(n))]
print("1..399 failures:", bad)
print("n = 0: Phi_0 =", cyc(0), " rad 0 = prod of primeFactors(0) = 1, 0/1 = 0, expand 0 Phi_1 =",
      "C(Phi_1(1)) = 0, so the rule fails at n = 0 (negative control)")


def disc_formula(n):
    phi = int(totient(n)) if n > 0 else 0
    den = 1
    for p in (factorint(n) if n > 1 else {}):
        den *= p ** (phi // (p - 1))
    num = n ** phi
    assert num % den == 0
    return (-1) ** (phi // 2) * (num // den), num, den


print("== 2 discriminant of Phi_n")
bad = []
for n in range(1, 61):
    P = Poly(list(reversed(cyc(n))), x)
    d = discriminant(P) if P.degree() >= 1 else None
    f, num, den = disc_formula(n)
    if P.degree() >= 1 and d != f:
        bad.append((n, d, f))
print("1..60 failures:", bad)
for n in [1, 2, 3, 4, 5, 6, 8, 12]:
    P = Poly(list(reversed(cyc(n))), x)
    print(" n =", n, " disc =", discriminant(P), " formula =", disc_formula(n)[0])
print(" n = 0: formula gives", disc_formula(0)[0], "(Phi_0 = 1)")
# negative control: the sign without the exponent phi/2
print(" negative control n = 3: (-1)^phi * n^phi / prod =", (-1) ** 2 * 9 // 3,
      " but disc Phi_3 =", discriminant(Poly([1, 1, 1], x)))
# negative control: dropping the prime product
print(" negative control n = 4: n^phi =", 4 ** 2, " but |disc Phi_4| =",
      abs(discriminant(Poly([1, 0, 1], x))))

print("== 2.4 Res(Phi_n, g) >= 0 for n >= 3, g in Z[x]")
import random
random.seed(1)
neg = 0
for n in range(3, 40):
    for _ in range(20):
        g = [random.randint(-5, 5) for _ in range(random.randint(1, 6))]
        if all(c == 0 for c in g):
            continue
        r = resultant(Poly(list(reversed(cyc(n))), x), Poly(list(reversed(g)), x))
        if r < 0:
            neg += 1
print(" negative resultants for 3 <= n < 40 (740 random g):", neg)
r1 = resultant(Poly([1, -1], x), Poly([1, 2], x))
r2 = resultant(Poly([1, 1], x), Poly([1, -2], x))
print(" negative control n = 1, g = x + 2: Res =", r1, "; n = 2, g = x - 2: Res =", r2)
# signed resultant table for the prose corollary
bad = []
for n in range(1, 40):
    for m in range(n + 1, 80):
        r = resultant(Poly(list(reversed(cyc(n))), x), Poly(list(reversed(cyc(m))), x))
        q, rmd = divmod(m, n)
        fac = factorint(q) if rmd == 0 else {}
        if rmd == 0 and len(fac) == 1:
            p = list(fac)[0]
            exp = p ** int(totient(n))
        else:
            exp = 1
        if r != exp:
            bad.append((n, m, r, exp))
print(" signed Res(Phi_n, Phi_m) = p^phi(n) or 1 for 1 <= n < m < 80, failures:", bad[:5])

print("== 3.1 Phi_pq (x^p - 1)(x^q - 1) = (x^pq - 1)(x - 1)")
bad = []
for p in primerange(2, 40):
    for q in primerange(2, 40):
        if p == q:
            continue
        lhs = pmul(pmul(list(cyc(p * q)), [-1] + [0] * (p - 1) + [1]), [-1] + [0] * (q - 1) + [1])
        rhs = pmul([-1] + [0] * (p * q - 1) + [1], [-1, 1])
        if lhs != rhs:
            bad.append((p, q))
print(" failures for primes p != q < 40:", bad)
# negative control p = q
p = 3
lhs = pmul(pmul(list(cyc(9)), [-1, 0, 0, 1]), [-1, 0, 0, 1])
rhs = pmul([-1] + [0] * 8 + [1], [-1, 1])
print(" negative control p = q = 3: identity holds:", lhs == rhs)

print("== 3.2 Migotti, 3.3 at most two odd prime factors")
bad = [(p, q) for p in primerange(2, 200) for q in primerange(2, 200)
       if p < q and not set(cyc(p * q)) <= {-1, 0, 1}]
print(" Phi_pq, p < q < 200, failures:", bad)
cnt, bad = 0, []
for n in range(1, 3000):
    odd = [p for p in factorint(n) if p % 2 == 1]
    if len(odd) <= 2:
        cnt += 1
        if not set(cyc(n)) <= {-1, 0, 1}:
            bad.append(n)
print(" n < 3000 with <= 2 odd prime factors:", cnt, "checked, failures:", bad)
print(" negative control n = 105 = 3*5*7 (three odd primes): coefficients", sorted(set(cyc(105))))
print(" negative control n = 385 = 5*7*11: coefficients", sorted(set(cyc(385))))

print("== 3.4, 3.5 n < 105 and Phi_105")
bad = [n for n in range(0, 105) if not set(cyc(n)) <= {-1, 0, 1}]
print(" n < 105 failures:", bad)
c = cyc(105)
print(" deg Phi_105 =", len(c) - 1, " coeffs not in {-1,0,1}:",
      [(i, v) for i, v in enumerate(c) if v not in (-1, 0, 1)])
print(" Phi_105 coefficients low to high:", list(c))
first = min(n for n in range(1, 2000) if not set(cyc(n)) <= {-1, 0, 1})
print(" least n with a coefficient outside {-1,0,1}:", first)


def trunc_cyc_prod(primes, N):
    """Phi_{prod primes} modulo x^N, as a power series via the Moebius product."""
    n = 1
    for p in primes:
        n *= p
    series = [1] + [0] * (N - 1)
    for d in sympy.divisors(n):
        mu = sympy.mobius(n // d)
        if mu == 0:
            continue
        # x^d - 1 = -(1 - x^d)
        if mu == 1:
            fac = [0] * N
            fac[0] = -1
            if d < N:
                fac[d] += 1
            series = pmul(series, fac)[:N]
        else:
            # (x^d - 1)^{-1} = -(1 + x^d + x^{2d} + ...)
            fac = [0] * N
            for k in range(0, N, d):
                fac[k] = -1
            series = pmul(series, fac)[:N]
    return series


print("== 4.2 truncation, 4.3 Schur, 4.4 Suzuki")
sets = [[3, 5, 7], [5, 7, 11], [11, 13, 17, 19, 23], [67, 71, 73, 79, 83, 89, 97],
        [67, 71, 73, 79, 83, 89, 97, 101, 103]]
for s in sets:
    M = max(s)
    assert all(p + q > M for p in s for q in s if p != q)
    t = len(s)
    ser = trunc_cyc_prod(s, M + 1)
    # truncation identity: Phi * (1 - x) == 1 - sum x^p mod x^{M+1}
    lhs = pmul(ser, [1, -1])[:M + 1]
    rhs = [0] * (M + 1)
    rhs[0] = 1
    for p in s:
        rhs[p] -= 1
    ok = lhs == rhs
    count_ok = all(ser[k] == 1 - sum(1 for q in s if q <= k) for k in range(M + 1))
    print(f" s = {s}: t = {t}, truncation ok {ok}, count formula ok {count_ok},"
          f" coeff x^max = {ser[M]} (1-t = {1 - t}), coeff x^(max-2) = {ser[M - 2]} (2-t = {2 - t}),"
          f" in Phi_2n: {(-1) ** M * ser[M]}, {(-1) ** (M - 2) * ser[M - 2]}")
s = [7, 11, 13, 17]
ser = trunc_cyc_prod(s, max(s) + 1)
print(" negative control, even t = 4, s =", s, ": coeff x^max =", ser[max(s)], " (1-t =", 1 - 4, ")")
s = [3, 5, 11]
ser = trunc_cyc_prod(s, max(s) + 1)
print(" negative control, 3 + 5 <= 11, s =", s, ": coeff x^max =", ser[max(s)], " (1-t = -2)")
# t = 1 and the x^(max-2) clause
for p in [2, 3, 5]:
    c = cyc(p)
    print(f" t = 1, s = {{{p}}}: coeff x^p = {coeff(c, p)} (0), coeff x^(p-2) = {coeff(c, p - 2)} (1)")


def primes_for(t):
    # Prasolov's dyadic route: find k with at least t primes in (2^k, 2^{k+1}]
    k = 1
    while True:
        ps = list(primerange(2 ** k + 1, 2 ** (k + 1) + 1))
        if len(ps) >= t:
            return k, ps[:t]
        k += 1


for t in [1, 2, 3, 5, 7, 9, 11, 15, 21]:
    k, ps = primes_for(t)
    assert ps[0] + ps[1] > ps[-1] if t >= 2 else True
    print(f" t = {t}: dyadic interval (2^{k}, 2^{k+1}], primes {ps[:3]}...{ps[-1]}")

# Suzuki: every integer z in [-12, 12] is a coefficient of some Phi_n, i <= deg
found = {}
for n in range(1, 2000):
    c = cyc(n)
    for v in set(c):
        if v not in found:
            found[v] = (n, c.index(v))
print(" coefficient values of Phi_n, n < 2000:", sorted(found))
print(" witnesses for -2..2:", {z: found[z] for z in [-2, -1, 0, 1, 2]})
# larger values from Schur sets via truncated series
for s in sets[2:]:
    M = max(s)
    ser = trunc_cyc_prod(s, M + 1)
    print(f"  s = {s}: values {ser[M]}, {ser[M - 2]} in Phi_n and {-ser[M]}, {-ser[M - 2]} in Phi_2n")
