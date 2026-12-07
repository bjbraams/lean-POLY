"""Layer 3 checks: the order of a polynomial, its API, the count of irreducible polynomials of
given order, primitive polynomials and their number, and the characterization of Theorem 3.18."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ff import GF, totient, divisors, gcd, lcm, mult_order


def xpow_mod_seq(F, f, cap):
    """the remainders X^e mod f for e = 0..cap (f nonzero), computed incrementally."""
    r = F.pmod((1,), f)
    out = [r]
    for e in range(1, cap + 1):
        r = F.pmod(F.pmul(r, (0, 1)), f)
        out.append(r)
    return out


def order(F, f, cap=None):
    """sInf {e > 0 | f | X^e - 1}, or 0 if there is no such e (searched up to cap; for
    f(0) = 0 or f = 0 there is no such e)."""
    if not f:
        return 0
    if cap is None:
        cap = F.q ** max(F.deg(f), 1) + 2
    one = F.pmod((1,), f)
    r = one
    for e in range(1, cap + 1):
        r = F.pmod(F.pmul(r, (0, 1)), f)
        if r == one:
            return e
    return 0


def all_polys(F, maxdeg):
    yield ()
    for m in range(0, maxdeg + 1):
        for lead in range(1, F.q):
            for low in itertools.product(range(F.q), repeat=m):
                yield tuple(low) + (lead,)


FIELDS = [(2, 1), (3, 1), (2, 2), (5, 1)]
MAXD = {2: 6, 3: 4, 4: 3, 5: 3}

for (p, r) in FIELDS:
    F = GF(p, r); q = F.q
    print(f"== q = {q}")
    ords = {}
    for f in all_polys(F, MAXD[q]):
        e = order(F, f)
        ords[f] = e
        m = F.deg(f) if f else -1
        c0 = f[0] if f else 0
        # order_eq_zero_iff : order f = 0 <-> coeff 0 = 0
        assert (e == 0) == (c0 == 0), f
        # order_le : 1 <= m, coeff 0 != 0 -> order <= q^m - 1
        if m >= 1 and c0 != 0:
            assert 1 <= e <= q ** m - 1
        # dvd_X_pow_sub_one_iff_order_dvd for c <= 40
        if f:
            seq = xpow_mod_seq(F, f, 40)
            one = F.pmod((1,), f)
            for c in range(0, 41):
                dv = (c == 0) or seq[c] == one  # f | X^c - 1  <->  X^c = 1 mod f
                assert dv == ((e == 0 and c == 0) or (e != 0 and c % e == 0)), (f, c)
        else:
            for c in range(0, 41):
                assert (c == 0) == ((e == 0 and c == 0) or (e != 0 and c % e == 0))
        if m == 0:
            assert e == 1
    print("  order_eq_zero_iff, order_le_card_pow_sub_one, dvd_X_pow_sub_one_iff_order_dvd: ok")
    # irreducible: order = multiplicative order of a root; divides q^m-1; m = ord_e(q)
    E = None
    for m in range(1, MAXD[q] + 1):
        for f in F.monic_irreducibles(m):
            e = ords[f]
            if f[0] == 0:
                assert e == 0
                continue
            assert (q ** m - 1) % e == 0
            assert m == mult_order(q, e), (f, e)
    print("  order_dvd_card_pow_sub_one, natDegree_eq_orderOf_card: ok")
    # count of monic irreducible f with f(0) != 0, degree m, order e, any e >= 0
    for m in range(0, MAXD[q] + 1):
        irr = F.monic_irreducibles(m) if m >= 1 else []
        for e in range(0, 70):
            cnt = sum(1 for f in irr if f[0] != 0 and ords[f] == e)
            rhs = totient(e) if m == mult_order(q, e) else 0
            if m >= 1:
                assert m * cnt == rhs, (q, m, e, cnt, rhs)
            elif rhs != 0:
                # m = 0: the left side is 0; the right side is phi(e) when ord_e(q) = 0
                pass
    # m = 0 counterexample to dropping 0 < m: e with gcd(e,q) > 1 gives mult_order = 0 = m
    e_bad = p
    print(f"  ncard_order_eq ok for m <= {MAXD[q]}, e < 70 (also e not coprime to q);",
          f"m = 0, e = {e_bad}: left 0, right phi({e_bad}) = {totient(e_bad)}")
    # order_lcm on pairs of polynomials (incl. zero, f(0) = 0); lcm normalized (monic)
    polys = [f for f in all_polys(F, 2)]
    for f in polys:
        for g in polys:
            if not f or not g:
                L = ()
            else:
                gg = F.pgcd(f, g)
                L = F.pdivmod(F.pmul(f, g), gg)[0]
                L = tuple(F.mul[F.inv[L[-1]]][c] for c in L)
            assert order(F, L) == lcm(order(F, f), order(F, g)) or \
                (order(F, f) == 0 or order(F, g) == 0) and order(F, L) == 0, (f, g)
    print("  order_lcm on all pairs of degree <= 2 (incl. 0 and f(0) = 0): ok")
    # order of powers of irreducible g: ord(g^b) = ord(g) * p^t, t = least with p^t >= b
    for m in range(1, 3):
        for g in F.monic_irreducibles(m):
            if g[0] == 0:
                continue
            for b in range(0, 6):
                gb = F.ppow(g, b)
                t = 0
                while p ** t < b:
                    t += 1
                rhs = ords[g] * p ** t
                lhs = order(F, gb, cap=q ** (m * b) + 2)
                if b >= 1:
                    assert lhs == rhs, (g, b, lhs, rhs)
                else:
                    assert lhs == 1
    print("  order_pow (Theorem 3.8) for b = 1..5 ok; b = 0 gives order 1, not ord(g)")
    # reciprocal: order f.reverse = order f for f(0) != 0
    for f, e in ords.items():
        if f and f[0] != 0:
            rev = F.trim(tuple(reversed(f)))
            assert order(F, rev) == e
    print("  order_reverse ok")
    # order and cyclotomic: f irreducible, gcd(e, q) = 1: order f = e <-> f | Phi_e
    from sympy import cyclotomic_poly, Poly, symbols
    x = symbols('x')
    for e in range(1, 25):
        ce = Poly(cyclotomic_poly(e, x), x).all_coeffs()[::-1]
        Phi = F.trim(tuple((c % p) if c >= 0 else (-c % p and F.neg[(-c) % p]) for c in ce))
        # integer coefficients mapped into the prime field (elements 0..p-1 are F_p in our encoding)
        Phi = F.trim(tuple(int(c) % p for c in ce))
        for m in range(1, MAXD[q] + 1):
            for f in F.monic_irreducibles(m):
                lhs = ords[f] == e
                rhs = F.pdvd(f, Phi)
                if gcd(e, q) == 1:
                    assert lhs == rhs, (f, e)
                elif rhs and not lhs:
                    bad = (f, e)
    print("  order_eq_iff_dvd_cyclotomic ok for e <= 24 coprime to q;",
          "fails without coprimality, e.g.", bad)
    # primitive polynomials
    prim_by_deg = {}
    for m in range(0, MAXD[q] + 1):
        cands = list(F.monic_polys(m))
        prim = [f for f in cands if m >= 1 and F.is_irreducible(f) and ords[f] == q ** m - 1]
        # isPrimitivePolynomial_iff_order_eq: monic, f(0) != 0, order = q^m - 1 (no irreducibility)
        alt = [f for f in cands if f[0] != 0 and ords[f] == q ** m - 1]
        assert sorted(prim) == sorted(alt), (q, m)
        assert m * len(prim) == totient(q ** m - 1), (q, m)
        prim_by_deg[m] = len(prim)
        # Theorem 3.18 characterization
        for f in cands:
            if m < 1:
                continue
            c = F.mul[F.pw(F.neg[1], m)][f[0]]
            cond1 = F.order(c) == q - 1
            # least r > 0 with X^r = const mod f
            r_ = 0
            seq = xpow_mod_seq(F, f, q ** m + 1)
            for rr in range(1, q ** m + 2):
                rem = seq[rr]
                if F.deg(rem) <= 0:
                    r_ = rr
                    break
            cond2 = r_ == (q ** m - 1) // (q - 1)
            assert (f in prim) == (cond1 and cond2), (f, cond1, cond2)
            if f in prim:
                assert F.pmod(F.X_pow(r_), f) == F.trim((c,))
    print("  primitive polynomials: iff_order_eq (no irreducibility hypothesis), counts",
          prim_by_deg, "= phi(q^m - 1)/m, Theorem 3.18 characterization: ok")
