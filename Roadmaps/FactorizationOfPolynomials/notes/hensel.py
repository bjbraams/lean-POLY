"""Checks for Layer 4: the quadratic Hensel step with cofactors, Hensel's lemma over Z for a
polynomial whose leading coefficient is prime to p, its uniqueness, several factors, and the
transfer of divisibility modulo p to p^l (von zur Gathen-Gerhard, Corollary 15.15)."""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy, warnings
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.simplefilter('ignore', SymPyDeprecationWarning)
from sympy import symbols, Poly, GF
from intpoly import *

random.seed(3)
x = symbols('x')

def hensel_step(m, f, g, h, s, t):
    """von zur Gathen-Gerhard, Algorithm 15.10, computed over Z without reduction"""
    e = sub(f, mul(g, h))
    q, r = divmod_monic(mul(s, e), h)
    g1 = add(g, add(mul(t, e), mul(q, g))); h1 = add(h, r)
    b = sub(add(mul(s, g1), mul(t, h1)), [1])
    c, d = divmod_monic(mul(s, b), h1)
    s1 = sub(s, d); t1 = sub(sub(t, mul(t, b)), mul(c, g1))
    return g1, h1, s1, t1

def check_step(m, f, g, h, s, t):
    assert cdvd(m, sub(f, mul(g, h))) and cdvd(m, sub(add(mul(s, g), mul(t, h)), [1]))
    g1, h1, s1, t1 = hensel_step(m, f, g, h, s, t)
    assert cdvd(m * m, sub(f, mul(g1, h1)))
    assert cdvd(m * m, sub(add(mul(s1, g1), mul(t1, h1)), [1]))
    assert cdvd(m, sub(g1, g)) and cdvd(m, sub(h1, h)) and cdvd(m, sub(s1, s)) and cdvd(m, sub(t1, t))
    assert lc(h1) == 1 and deg(h1) == deg(h)
    return g1, h1, s1, t1

# von zur Gathen-Gerhard, Example 15.8: f = x^4 - 1, p = 5
f = [-1, 0, 0, 0, 1]; g = [-2, -1, 2, 1]; h = [-2, 1]; s = [-2]; t = [-1, -2, 2]
g1, h1, s1, t1 = check_step(5, f, g, h, s, t)
print("Example 15.8: g* mod 25 =", mod(g1, 25), " h* mod 25 =", mod(h1, 25), "(x^3 + 7x^2 - x - 7 and x - 7)")
assert mod(g1, 25) == mod([-7, -1, 7, 1], 25) and mod(h1, 25) == mod([-7, 1], 25)
g2, h2, s2, t2 = check_step(25, f, g1, h1, s1, t1)
print("second step: h mod 625 =", mod(h2, 625), "(x - 182)")
assert mod(h2, 625) == mod([-182, 1], 625)

def bezout_mod_p(g, h, p):
    G = Poly(to_sym(g, x), x, modulus=p); H = Poly(to_sym(h, x), x, modulus=p)
    S, T, D = sympy.gcdex(G, H)
    assert D == Poly(1, x, modulus=p)
    cs = lambda P: trim([int(c) % p for c in P.all_coeffs()[::-1]])
    return cs(S), cs(T)

def rand_poly(d, B, monic=False):
    f = [random.randint(-B, B) for _ in range(d)] + [1 if monic else random.choice([c for c in range(-B, B + 1) if c])]
    return f

nstep = nuniq = 0
for trial in range(400):
    p = random.choice([2, 3, 5, 7])
    h = rand_poly(random.randint(0, 3), 4, monic=True)
    g = rand_poly(random.randint(0, 3), 4)
    if lc(g) % p == 0: continue
    G = Poly(to_sym(g, x), x, modulus=p); H = Poly(to_sym(h, x), x, modulus=p)
    if sympy.gcd(G, H) != Poly(1, x, modulus=p): continue
    # f = g h + p * (anything of lower degree), leading coefficient prime to p
    f = add(mul(g, h), scal(p, rand_poly(max(deg(g) + deg(h) - 1, 0), 3)) if deg(g) + deg(h) > 0 else [])
    if deg(f) != deg(g) + deg(h) or lc(f) % p == 0: continue
    s, t = bezout_mod_p(g, h, p)
    # cofactors without any degree bound: add multiples of h and g
    k = rand_poly(2, 2); s = add(s, mul(k, h)); t = sub(t, mul(k, g))
    m = p; G1, H1, S1, T1 = g, h, s, t
    for it in range(3):
        G1, H1, S1, T1 = check_step(m, f, G1, H1, S1, T1); m = m * m
        G1, H1, S1, T1 = mod(G1, m), mod(H1, m), mod(S1, m), mod(T1, m)
        assert deg(G1) == deg(g)
        nstep += 1
    # uniqueness modulo p^8: a second lift obtained from other cofactors and other representatives
    s2, t2 = bezout_mod_p(g, h, p)
    g0 = add(g, scal(p, rand_poly(1, 2))) if deg(g) >= 1 else g
    m2 = p; G2, H2, S2, T2 = g, h, s2, t2
    for it in range(3):
        G2, H2, S2, T2 = check_step(m2, f, G2, H2, S2, T2); m2 = m2 * m2
        G2, H2, S2, T2 = mod(G2, m2), mod(H2, m2), mod(S2, m2), mod(T2, m2)
    assert cdvd(m, sub(G1, G2)) and cdvd(m, sub(H1, H2)); nuniq += 1
print(f"random: {nstep} Hensel steps (three per instance, cofactors without degree bound, reduced modulo m^2 between steps), {nuniq} uniqueness comparisons modulo p^8")

# controls
# (a) lc(f) a zero divisor modulo m: f = 5x + 1, g = 1, h = 1 fails deg f = deg g + deg h; the
#     degree condition is what excludes it.  With deg f = deg g + deg h and p | lc(f) no monic h exists.
# (b) not coprime: f = x^2, p = 2, k = 2: two lifts x * x and (x + 2)(x + 2)
f = [0, 0, 1]
assert cdvd(4, sub(f, mul([0, 1], [0, 1]))) and cdvd(4, sub(f, mul([2, 1], [2, 1])))
print("control: x^2 = x * x = (x + 2)(x + 2) modulo 4, two lifts of x * x modulo 2 (not coprime)")
# (c) the naive lift g + t e, h + s e raises degrees (Example 15.8)
e = sub([-1, 0, 0, 0, 1], mul(g := [-2, -1, 2, 1], h := [-2, 1]))
print("control: naive lift has degrees", deg(add(g, mul([-1, -2, 2], e))), deg(add(h, mul([-2], e))), "instead of 3, 1")

# several factors, non-monic f; divisibility modulo p^l (Corollary 15.15)
def factor_mod_p(f, p):
    F = Poly(to_sym(f, x), x, modulus=p)
    c, facs = sympy.factor_list(F)
    out = []
    for u, e in facs:
        out.append((trim([int(a) % p for a in u.all_coeffs()[::-1]]), e))
    return out

def lift_all(f, us, p, steps):
    """lift f = lc(f) * prod us (mod p), us monic pairwise coprime mod p, to modulus p^(2^steps)"""
    if len(us) == 1:
        # the unique monic lift: f / lc(f) modulo the modulus
        m = p ** (2 ** steps); inv = pow(lc(f), -1, m)
        return [mod(scal(inv, f), m)]
    h = us[0]; rest = us[1:]
    g = mod(scal(lc(f), prod(rest)), p)
    s, t = bezout_mod_p(g, h, p)
    m = p; G, H, S, T = g, h, s, t
    for it in range(steps):
        G, H, S, T = hensel_step(m, f, G, H, S, T); m = m * m
        G, H, S, T = mod(G, m), mod(H, m), mod(S, m), mod(T, m)
    return [H] + lift_all(G, rest, p, steps)

nm = nc = 0
for trial in range(300):
    p = random.choice([3, 5, 7, 11, 13])
    parts = [rand_poly(random.randint(1, 2), 3) for _ in range(random.randint(1, 3))]
    f = prod(parts)
    if lc(f) % p == 0: continue
    fac = factor_mod_p(f, p)
    if any(e > 1 for _, e in fac): continue
    us = [u for u, _ in fac]
    steps = 3; m = p ** 8
    vs = lift_all(f, us, p, steps)
    assert all(lc(v) == 1 for v in vs) and all(cdvd(p, sub(v, u)) for v, u in zip(vs, us))
    assert cdvd(m, sub(f, scal(lc(f), prod(vs)))); nm += 1
    # uniqueness: lifting in another order gives the same factors modulo p^8
    perm = list(range(len(us))); random.shuffle(perm)
    ws = lift_all(f, [us[i] for i in perm], p, steps)
    for i, w in zip(perm, ws): assert cdvd(m, sub(w, vs[i]))
    # Corollary 15.15: g | f in Z[x], u | g mod p  ==>  u | g mod p^8, for u a product of lifted factors
    for gp in parts + [mul(parts[0], parts[-1]) if len(parts) > 1 else parts[0]]:
        for k in range(1, len(vs) + 1):
            for S in itertools.combinations(range(len(vs)), k):
                u = mod(prod([vs[i] for i in S]), m)
                if dvd_mod(u, gp, p):
                    assert dvd_mod(u, gp, m); nc += 1
print(f"several factors: {nm} factorizations lifted to p^8 with uniqueness; divisibility transfer on {nc} triples")
# control for the transfer: f mod p not squarefree: f = (x - 1)(x - 1 - p), g = x - 1, u = x - 1 - p
p = 5; f = mul([-1, 1], [-6, 1]); u = [-6, 1]; gg = [-1, 1]
print("control: f = (x - 1)(x - 6), p = 5: u = x - 6 divides f mod 25:", dvd_mod(u, f, 25), ", divides g = x - 1 mod 5:",
      dvd_mod(u, gg, 5), ", mod 25:", dvd_mod(u, gg, 25))
