"""Checks for Layer 7 (Hilbert's irreducibility theorem on an arithmetic progression).

Run: python3 -I check_hilbert.py 2>/dev/null > check_hilbert.out
"""
import sympy as sp

x, t = sp.symbols('x t')


def irr(f):
    fl = sp.factor_list(sp.Poly(f, x, domain='QQ'))
    return len(fl[1]) == 1 and fl[1][0][1] == 1


print("== x^2 - t: every t = 2 mod 3 gives an irreducible specialization (no square is 2 mod 3)")
print(all(irr(x ** 2 - k) for k in range(2, 600, 3)))
print("   negative control: the progression t = 1 mod 3 contains the squares 1, 4, 16, ...:",
      [k for k in range(1, 50, 3) if not irr(x ** 2 - k)])

print("== several polynomials: x^2 - t, x^3 - t, F0 = t - 1; progression t = 2 mod 3 and t = 3 mod 7")
ok = True
for k in range(-500, 500):
    if k % 3 == 2 and k % 7 == 3:
        ok &= irr(x ** 2 - k) and irr(x ** 3 - k) and (k - 1 != 0)
print(ok, "(x^3 - t: t = 3 mod 7 is not a cube mod 7; x^2 - t: t = 2 mod 3 not a square)")

print("== a Galois group without an n-cycle: F = x^4 - 2(t+2)x^2 + (t-2)^2 (roots +-sqrt t +- sqrt 2)")
F = x ** 4 - 2 * (t + 2) * x ** 2 + (t - 2) ** 2
print("F irreducible over Q(t):", sp.factor_list(F, x, t), )
print("t = 3 mod 8 (t and 2t never squares): irreducible for t = 3..400:",
      all(irr(F.subs(t, k)) for k in range(3, 400, 8)))
F3 = sp.expand(F.subs(t, 3))
print("F(3, x) =", F3, "; reducible modulo every prime below 200:",
      all(len([f for f in sp.factor_list(F3, modulus=p)[1] if True]) > 1 or sp.factor_list(F3, modulus=p)[1][0][1] > 1
          for p in sp.primerange(2, 200)))
print("so no single residue class modulo one prime certifies irreducibility here; the resolvent route")
print("certifies it by the absence of roots of x^2 - t and x^2 - 2t (and x^2 - 2) on the progression")

print("== x^2 - t^2 is reducible over Q(t): excluded by the hypothesis; every specialization reducible:",
      all(not irr(x ** 2 - k ** 2) for k in range(1, 30)))
print("== F0 nonzero is needed: F0 = 0 would forbid every t")
print("== integral points matter: x^2 - t over Q, t = 1/4 + ... rational parameters are a different question")
