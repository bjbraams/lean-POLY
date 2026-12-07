# Layers 4-5: Dickson polynomials and Ritt's second theorem.
# Run: python3 -I check_dickson_ritt2.py > check_dickson_ritt2.out
import os, random
from math import comb
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'polylib.py')).read())
random.seed(2)
Q = Ring()


def dcoeff(n, i):
    return n * comb(n - i, i) // (n - i) if n != i else 0  # Lean: Nat division, x / 0 = 0


# sub_mul_dicksonCoeff: (n - i) * c = n * C(n - i, i) for 2i <= n.
print("integrality, n <= 40:", all((n - i) * dcoeff(n, i) == n * comb(n - i, i)
                                  for n in range(41) for i in range(n // 2 + 1)))
print("junk: dicksonCoeff 0 0 =", dcoeff(0, 0), "; dicksonCoeff 4 3 (2i > n) =", 4 * comb(1, 3) // 1)


# dickson_one_eq_sum against the recurrence, for several a in Q and in Z/p.
def dsum(n, a, R):
    f = []
    for i in range(n // 2 + 1):
        f = add(f, scal(dcoeff(n, i) * (-a) ** i, X(n - 2 * i), R), R)
    return f


ok = all(dsum(n, a, R) == dickson(n, a, R) for R in [Q, Ring(2), Ring(3), Ring(7)]
         for n in range(1, 16) for a in [0, 1, 2, 3, -1])
print("explicit formula = recurrence, n = 1..15, a in {0,1,2,3,-1}, Q, F2, F3, F7:", ok)
print("n = 0: sum gives", dsum(0, 1, Q), "but D_0 =", dickson(0, 1, Q), "(n != 0 needed)")
print("D_n(x, 0) = x^n for n = 1..10:", all(dickson(n, 0, Q) == X(n) for n in range(1, 11)),
      "; D_0(x, 0) =", dickson(0, 0, Q))

# dickson_one_one_comp_two_mul_X over Z, Z/2, Z/4, F3.
for R in [Q, Ring(2), Ring(4), Ring(3)]:
    print(f"D_n(2x,1) = 2 T_n, n <= 12, modulus {R.p}:",
          all(comp(dickson(n, 1, R), [0, 2], R) == scal(2, cheb(n, R), R) for n in range(13)))
print("negative control: D_3(x,1) = 2 T_3(x) fails:", dickson(3, 1, Q), "vs", scal(2, cheb(3, Q), Q))

# Lemma 5 (rigidity): brute force over F7 and F11.
def rigidity(p, n):
    R = Ring(p)
    D = dickson(n, 1, R)
    sols = []
    for a in range(1, p):
        Da = comp(D, [0, a], R)
        for b in range(p):
            Dab = comp(D, [b, a], R)
            for d in range(p):
                lhs = add(Dab, [d], R)
                for c in range(p):
                    if lhs == scal(c, D, R):
                        sols.append((a, b, c, d))
    return sols


for p in [7, 11]:
    for n in range(2, 7):
        if n % p == 0:
            continue
        sols = rigidity(p, n)
        good = all(b == 0 and c == pow(a, n, p) and (n == 2 or (d == 0 and a in (1, p - 1)))
                   for a, b, c, d in sols)
        print(f"Lemma 5, F{p}, n = {n}: {len(sols)} solutions, all satisfy the conclusion: {good}")
sols = rigidity(7, 7)
print("negative control F7, n = 7 (n = 0 in F): solutions with b != 0:",
      sum(1 for s in sols if s[1] != 0))

# Lemma 4 (Pell): Q = L o D_d o M^-1 with (Q - q1)(Q - q2) = (t - x1)(t - x2) S^2.
def pell_check(d, lam, mu, gam, beta, eps):
    # Q(t) = lam * D_d((t - beta)/gam) + mu ; q = mu +- 2 lam ; xi = beta +- 2 gam
    Dd = dickson(d, 1, Q)
    Mi = [Fraction(-beta, 1) / gam, Fraction(1) / gam]
    Qp = add(scal(lam, comp(Dd, Mi, Q), Q), [mu], Q)
    q1, q2, x1, x2 = mu + 2 * lam * eps, mu - 2 * lam * eps, beta + 2 * gam, beta - 2 * gam
    lhs = mul(sub(Qp, [q1], Q), sub(Qp, [q2], Q), Q)
    lin = mul([-x1, 1], [-x2, 1], Q)
    S2, r = divmod_monic(scal(Fraction(1), lhs, Q), lin, Q) if True else None
    # Lemma's formula
    L = [Fraction(q1 + q2, 2), None]
    best = None
    for e in [1, -1]:
        Lp = [Fraction(q1 + q2) / 2, e * Fraction(q1 - q2) / 4]
        Mp = [-Fraction(4) / (x1 - x2) * Fraction(x1 + x2) / 2, Fraction(4) / (x1 - x2)]
        cand = comp(Lp, comp(Dd, Mp, Q), Q)
        if cand == Qp:
            best = e
    return r == [], best


for d in range(0, 7):
    for (lam, mu, gam, beta, eps) in [(1, 0, 1, 0, 1), (3, 5, 2, -1, 1), (-2, 1, 3, 4, -1)]:
        divisible, e = pell_check(d, Fraction(lam), Fraction(mu), Fraction(gam), Fraction(beta),
                                  eps)
        print(f"Lemma 4, d = {d}, (lam,mu,gam,beta,eps) = {(lam, mu, gam, beta, eps)}: "
              f"(t-x1)(t-x2) | (Q-q1)(Q-q2): {divisible}; formula holds with eps = {e}")

# Lemma 17/18 in characteristic 2: x R_n^2 = D_{2n+1}(x,1), t^3 R'^2 = 1 mod R, R(0) = 1.
F2 = Ring(2)
Rs = [[1], [1, 1]]
for n in range(2, 12):
    Rs.append(add(mul(X(), Rs[-1], F2), Rs[-2], F2))
ok = all(mul(X(), pw(Rs[n], 2, F2), F2) == dickson(2 * n + 1, 1, F2) for n in range(12))
print("char 2: x R_n^2 = D_{2n+1}(x,1), n < 12:", ok)
ok = all(divmod_monic(add(mul(X(3), pw(deriv(Rs[n], F2), 2, F2), F2), [1], F2), Rs[n], F2)[1] == []
         and Rs[n][0] == 1 for n in range(12))
print("char 2: R_n(0) = 1 and R_n | t^3 R_n'^2 + 1 (lambda = 1), n < 12:", ok)
F3 = Ring(3)
D5 = dickson(5, 1, F3)
q, r = divmod_monic(D5, X(), F3)
print("negative control char 3: D_5 / x =", q, "is a square:",
      any(mul(s, s, F3) == q for s in all_polys(F3, 2)))

# Lemma 1 of Section 1.4 (sufficiency) for both normal forms.
ok = True
for _ in range(50):
    n = random.randint(2, 4)
    P = [Fraction(random.randint(-3, 3)) for _ in range(random.randint(1, 3))] + [Fraction(1)]
    r = random.randint(0, 3)
    G0 = mul(X(r), pw(P, n, Q), Q)
    B0 = mul(X(r), comp(P, X(n), Q), Q)
    ok &= comp(G0, X(n), Q) == comp(X(n), B0, Q)
print("first normal form: (x^r P^n) o x^n = x^n o (x^r P(x^n)), 50 random:", ok)
ok = all(comp(dickson(m, a ** n, Q), dickson(n, a, Q), Q) == comp(dickson(n, a ** m, Q),
                                                                  dickson(m, a, Q), Q)
         for m in range(1, 7) for n in range(1, 7) for a in [Fraction(2), Fraction(-3, 2)])
print("second normal form: D_m(D_n(x,a), a^n) = D_n(D_m(x,a), a^m), m, n <= 6:", ok)

# Lemma 3: y^m - x^n type; negative control with non-coprime degrees: y^2 - x^2 = (y-x)(y+x).
print("non-coprime degrees: G = H = x^2: G(y) - H(x) = (y - x)(y + x) is reducible")

# The counterexample: x^p o (x^(p-1) + x) = (x^(p-1) + x) o x^p in characteristic p.
for p in [3, 5, 7]:
    R = Ring(p)
    A = add(X(p - 1), X(), R)
    print(f"p = {p}: identity:", comp(X(p), A, R) == comp(A, X(p), R),
          "; (x^p)' = 0:", deriv(X(p), R) == [])
# p = 3 fits the first normal form: x^2 + x = (x + 1/2)^2 - 1/4 is a linear transform of x^2.
R3 = Ring(3)
h = comp(X(2), [R3.inv(2), 1], R3)
print("p = 3: x^2 + x = (x + 1/2)^2 - 1/4 over F3:", add(h, [-R3.inv(4)], R3) == add(X(2), X(), R3))
# p >= 5: x^(p-1) + x is not of the form l1 o x^(p-1) o l2 (brute force over F_p, p = 5, 7).
for p in [5, 7]:
    R = Ring(p)
    A = add(X(p - 1), X(), R)
    found = any(add(scal(lam, comp(X(p - 1), [b, a], R), R), [c], R) == A
                for lam in range(1, p) for a in range(1, p) for b in range(p) for c in range(p))
    print(f"p = {p}: x^(p-1) + x = lam (a x + b)^(p-1) + c over F{p}:", found)
