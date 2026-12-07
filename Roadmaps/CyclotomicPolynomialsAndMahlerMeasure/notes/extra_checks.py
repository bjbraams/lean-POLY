# Extra checks for README 2.2, 3.1 (Lam-Leung form) and 6.2.
# Run: python3 -I extra_checks.py > extra_checks.out
from sympy import symbols, cyclotomic_poly, Poly, resultant, expand, nroots
x = symbols('x')
print("== 2.2 negative control n = 1, g = x - 2: Res(Phi_1, g) =", resultant(x - 1, x - 2, x),
      "(sympy sign convention Res(f,g) = lc(f)^deg g prod g(roots f) for f = x - 1: g(1) = -1)")
print("== 3.1 Lam-Leung form for p < q primes < 40")
bad = []
primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
for p in primes:
    for q in primes:
        if p == q:
            continue
        N = (p - 1) * (q - 1)
        sol = [(r, s) for r in range(N // p + 1) for s in range(N // q + 1) if r * p + s * q == N]
        assert len(sol) == 1, (p, q, sol)
        r, s = sol[0]
        A = sum(x**(i * p) for i in range(r + 1)) * sum(x**(j * q) for j in range(s + 1))
        B = sum(x**(i * p) for i in range(r + 1, q)) * sum(x**(j * q) for j in range(s + 1, p))
        lhs = expand(A - expand(B) / x**(p * q))
        if expand(lhs - cyclotomic_poly(p * q, x)) != 0:
            bad.append((p, q))
        # supports: coefficients of A and B in {0,1}
        assert all(c in (0, 1) for c in Poly(A, x).all_coeffs())
print(" failures:", bad, "(unique (r, s) with rp + sq = (p-1)(q-1) in every case)")
print("== 6.2 control: 1 + 3x + x^2, middle coefficient 3")
rts = Poly(x**2 + 3 * x + 1, x).nroots()
M = 1
for z in rts:
    M *= max(1, abs(complex(z)))
print(" roots", rts, " M =", M, " < 3:", M < 3)
