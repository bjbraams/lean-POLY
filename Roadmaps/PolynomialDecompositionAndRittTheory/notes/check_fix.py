# Checks added in the fix round: hypotheses dropped from statements, the sharpness route of 5.2,
# and the concrete instances quoted in the README Checks.
# Run: python3 -I check_fix.py > check_fix.out
import os
from itertools import product as iproduct
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'polylib.py')).read())
Q, F2, F3, F5, F7 = Ring(), Ring(2), Ring(3), Ring(5), Ring(7)


def polys_upto(R, d):
    for k in range(-1, d + 1):
        if k < 0:
            yield []
        else:
            yield from all_polys(R, k)


def is_square_poly(f, R):
    """Return some S with S^2 = f over F_p (brute force on the degree), or None."""
    if not f:
        return []
    if deg(f) % 2:
        return None
    for S in all_polys(R, deg(f) // 2):
        if mul(S, S, R) == f:
            return S
    return None


# --- Pell (4.3) over the non-closed fields F3, F5, F7: every solution of the hypothesis has the
# stated form with eps = +-1 in the field.
for p, D in [(3, 5), (5, 3), (7, 2)]:
    R = Ring(p)
    nsol = nbad = 0
    inv4 = R.inv(4)
    for Qp in polys_upto(R, D):
        d = natdeg(Qp)
        Dd = dickson(d, 1, R)
        for q1 in range(p):
            for q2 in range(p):
                if q1 == q2:
                    continue
                lhs = mul(sub(Qp, [q1], R), sub(Qp, [q2], R), R)
                for x1 in range(p):
                    for x2 in range(p):
                        if x1 == x2:
                            continue
                        lin = mul([-x1, 1], [-x2, 1], R)
                        quo, rem = divmod_monic(lhs, trim(lin, R), R)
                        if rem or is_square_poly(quo, R) is None:
                            continue
                        nsol += 1
                        good = False
                        for e in (1, -1):
                            L = trim([(q1 + q2) * R.inv(2), e * (q1 - q2) * inv4], R)
                            c = 4 * R.inv(x1 - x2)
                            M = trim([-c * (x1 + x2) * R.inv(2), c], R)
                            good |= comp(L, comp(Dd, M, R), R) == trim(Qp, R)
                        nbad += not good
    print(f"Pell over F{p}, deg Q <= {D}: solutions of the hypothesis: {nsol}; "
          f"not of the stated form: {nbad}")

# --- Sharpness of 5.2: x^(p-1) + x is no lam * A0(alpha x + beta) + c with A0 = x^(p-1) or
# A0 = D_{p-1}(x, a), for p = 5, 7 (all parameters in F_p), and the coefficient argument.
for p in [5, 7]:
    R = Ring(p)
    A = add(X(p - 1), X(), R)
    found = 0
    for a in range(p):
        A0 = dickson(p - 1, a, R)
        for lam in range(1, p):
            for al in range(1, p):
                for be in range(p):
                    T = scal(lam, comp(A0, [be, al], R), R)
                    c2 = T[p - 2] if len(T) > p - 2 else 0
                    assert c2 == R.norm(lam * (p - 1) * pow(al, p - 2, p) * be)
                    if be == 0:
                        assert (T[1] if len(T) > 1 else 0) == 0
                    for c in range(p):
                        found += add(T, [c], R) == A
    print(f"p = {p}: representations x^(p-1) + x = lam D_(p-1)(al x + be, a) + c over F{p}:",
          found, "(a = 0 is the power x^(p-1));",
          "coefficient of x^(p-2) is lam (p-1) al^(p-2) be, and for be = 0 that of x is 0")
R3 = Ring(3)
print("p = 3: x^2 + x - ((x + 2)^2 + 2) over F3:",
      sub(add(X(2), X(), R3), add(comp(X(2), [2, 1], R3), [2], R3), R3))

# --- kozenLandau_eq_some_iff without `f.Monic`: for a non-monic f no normal decomposition exists
# (a composite of monic polynomials is monic), and the procedure answers none.
def kozen_landau(f, r, R):
    n = natdeg(f)
    s = n // r
    u = trim(list(reversed(f)), R)
    k = [1]
    try:
        rinv = R.inv(r)
    except (ValueError, ZeroDivisionError):
        rinv = 0
    for j in range(1, s):
        kr = pw(k, r, R)
        uj = u[j] if j < len(u) else 0
        krj = kr[j] if j < len(kr) else 0
        k = add(k, [0] * j + [R.norm(rinv * (uj - krj))], R)
    kk = k + [0] * (s + 1 - len(k))
    h = trim(list(reversed(kk[:s + 1])), R)
    if not h or h[-1] != 1 or natdeg(h) == 0:
        return None
    rem, digits = f, []
    for i in range(r + 1):
        rem, dgt = divmod_monic(rem, h, R)
        digits.append(dgt)
    g = trim([dgt[0] if dgt else 0 for dgt in digits], R)
    normal = (g and g[-1] == 1 and natdeg(g) == r and h[0] == 0 and comp(g, h, R) == trim(f, R))
    return (g, h) if normal else None


print("non-monic f = 2x^4 + 2x^2 over Q, r = 2:", kozen_landau([0, 0, 2, 0, 2], 2, Q))
g, h = [Fraction(1), Fraction(0), Fraction(1)], [Fraction(0), Fraction(2), Fraction(0), Fraction(1)]
f = comp(g, h, Q)
print("f = (x^2 + 1) o (x^3 + 2x) =", f, "; kozenLandau f 2 =", kozen_landau(f, 2, Q))
rh, rf = list(reversed(h)), list(reversed(f))
print("rev(h)^2 - rev(f) =", sub(pw(rh, 2, Q), rf, Q), "(divisible by x^3)")

# --- Concrete instances quoted in the Checks.
l = [[Fraction(1), Fraction(0), Fraction(1)], X(3), [Fraction(2), Fraction(1)]]
c = X()
for gg in reversed(l):
    c = comp(gg, c, Q)
print("compList [x^2 + 1, x^3, x + 2] =", c, "of degree", natdeg(c))
A, B = [0, 1, 1], [0, 3, 1]
print("A = x^2 + x, B = x^2 + 3x: A o B =", comp(A, B, Q))
print("A = 5, B = x^2 + 3x: A o B =", comp([5], B, Q))
f = [0, 1, 1, 0, 1]
for hh in ([0, 0, 1], [0, 1, 1]):
    q1, r1 = divmod_monic(f, hh, F2)
    print("F2: x^4 + x^2 + x modulo", hh, "has remainder", r1)
f = trim([0, 1, -1, -1, 1], F2)
for hh in ([0, 0, 1], [0, 1, 1]):
    q1, r1 = divmod_monic(f, hh, F2)
    print("F2: x^4 - x^3 - x^2 + x modulo", hh, "has remainder", r1)
P = [1, 1]
lhs = comp(mul(X(1), pw(P, 2, Q), Q), X(2), Q)
rhs = comp(X(2), mul(X(1), comp(P, X(2), Q), Q), Q)
print("(x (x+1)^2) o x^2 =", lhs, "; x^2 o (x (x^2 + 1)) =", rhs)
for k in (1, 2, 3):
    s = trim([-2, 0, 1], F5)
    print(f"F5: polynomials of degree {k} commuting with x^2 - 2:",
          [q for q in all_polys(F5, k) if comp(q, s, F5) == comp(s, q, F5)],
          "; D_k(x, 1) =", dickson(k, 1, F5))
# conjugacy: l = x + 1 conjugates (x^2 + 2x, x^3 + 3x^2 + 3x) to (x^2, x^3)
ll = [1, 1]
print("l o (x^2 + 2x) == x^2 o l:", comp(ll, [0, 2, 1], Q) == comp(X(2), ll, Q),
      "; l o (x^3 + 3x^2 + 3x) == x^3 o l:", comp(ll, [0, 3, 3, 1], Q) == comp(X(3), ll, Q))
# linear Ritt move: [x^2, x^2 + 1] -> [x^2 o (x + 1), x^2], with (x + 1) o x^2 = x^2 + 1
print("(x^2 o (x + 1)) o x^2 =", comp(comp(X(2), ll, Q), X(2), Q), "; x^2 o (x^2 + 1) =",
      comp(X(2), [1, 0, 1], Q))
