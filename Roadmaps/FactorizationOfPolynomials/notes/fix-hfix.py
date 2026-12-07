"""Layer 4 (python3 -I): hypotheses dropped after the pre-review.

(a) 4.2 existence without `p does not divide lc(f)` and without `deg f = deg g + deg h`:
    f = g h mod p, h monic, g and h coprime modulo p  ==>  for every k there are g_k, h_k with
    f = g_k h_k mod p^k, g_k = g, h_k = h mod p, h_k monic of the degree of h.
    Brute force over all h_k = h + p b (deg b < deg h, coefficients modulo p^(k-1)); g_k is then
    forced modulo p^k as the quotient of f by the monic h_k, and must have remainder 0 mod p^k
    and reduce to g modulo p.
(b) 4.4 transfer of divisibility without `p does not divide lc(f)`.
(c) 4.3: `p does not divide lc(f)` is needed there (negative control).
"""
import itertools


def trim(f):
    f = list(f)
    while f and f[-1] == 0:
        f.pop()
    return tuple(f)


def mul(f, g):
    if not f or not g:
        return ()
    r = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            r[i + j] += a * b
    return trim(r)


def sub(f, g):
    n = max(len(f), len(g))
    return trim([(f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0) for i in range(n)])


def divmod_monic(f, u):
    """f = u q + r with deg r < deg u, u monic (integers)"""
    f = list(f)
    d = len(u) - 1
    if len(f) - 1 < d:
        return (), trim(f)
    q = [0] * (len(f) - d)
    for k in range(len(f) - d - 1, -1, -1):
        c = f[k + d]
        q[k] = c
        for j, b in enumerate(u):
            f[k + j] -= c * b
    return trim(q), trim(f[:d])


def modp(f, m):
    return trim([c % m for c in f])


def gcd_modp(f, g, p):
    f, g = modp(f, p), modp(g, p)
    while g:
        inv = pow(g[-1], -1, p)
        r = list(f)
        while len(r) >= len(g) and r:
            c = r[-1] * inv % p
            k = len(r) - len(g)
            for j, b in enumerate(g):
                r[k + j] = (r[k + j] - c * b) % p
            r = list(trim(r))
        f, g = g, tuple(r)
    return f


def coprime_modp(f, g, p):
    d = gcd_modp(f, g, p)
    return len(d) == 1          # a nonzero constant; gcd(0, 0) = () is not coprime


def polys(coefs, maxdeg, monic=False):
    for d in range(0, maxdeg + 1):
        if monic:
            for cs in itertools.product(coefs, repeat=d):
                yield tuple(cs) + (1,)
        else:
            for cs in itertools.product(coefs, repeat=d + 1):
                yield trim(cs)


def test_a():
    for p, k, maxdeg in [(2, 2, 2), (2, 3, 2), (3, 2, 2), (3, 3, 1), (2, 4, 1)]:
        n = n_lc = n_deg = 0
        frange = range(-p, p + 1) if maxdeg <= 1 else range(-2, 3)
        seen_f = list(set(polys(frange, maxdeg + 1)))
        for h in polys(range(p), maxdeg, monic=True):
            for g in set(polys(range(-1, p + 1), 1)):
                if not coprime_modp(g, h, p):
                    continue
                gh = mul(g, h)
                for f in seen_f:
                    if modp(sub(f, gh), p) != ():
                        continue
                    deg = lambda a: max(len(a) - 1, 0)
                    hlc = f != () and f[-1] % p != 0
                    hdeg = deg(f) == deg(g) + deg(h)
                    # search the lifts
                    dh = len(h) - 1
                    found = False
                    for bs in itertools.product(range(p ** (k - 1)), repeat=dh):
                        hk = tuple(h[i] + p * bs[i] for i in range(dh)) + (1,)
                        q, r = divmod_monic(f, hk)
                        if modp(r, p ** k) == () and modp(sub(q, g), p) == ():
                            found = True
                            break
                    assert found, (p, k, f, g, h)
                    n += 1
                    n_lc += not hlc
                    n_deg += not hdeg
        print(f'  (a) p={p}, k={k}: {n} instances (h monic of degree <= {maxdeg}), a lift exists '
              f'in all; {n_lc} with p | lc(f) or f = 0, {n_deg} with deg f != deg g + deg h')


def test_b():
    for p, l in [(2, 2), (2, 3), (3, 2)]:
        n = n_lc = 0
        m = p ** l
        small = range(-2, 3) if p == 2 else range(-3, 4)
        for g in polys(small, 2):
            for g1 in polys(small, 1):
                f = mul(g, g1)
                if not f:
                    continue
                fb = modp(f, p)
                if not fb:
                    continue
                # f squarefree modulo p: gcd(f, f') = 1 over F_p (F_p is perfect)
                # (a nonzero constant is a unit, hence squarefree)
                der = modp([i * c for i, c in enumerate(fb)][1:], p)
                if len(fb) > 1 and not coprime_modp(fb, der, p):
                    continue
                for u in polys(range(m), 2, monic=True):
                    if modp(divmod_monic(f, u)[1], m) != ():
                        continue
                    if modp(divmod_monic(g, u)[1], p) != ():
                        continue
                    assert modp(divmod_monic(g, u)[1], m) == (), (p, l, f, g, u)
                    n += 1
                    n_lc += f[-1] % p == 0
        print(f'  (b) p={p}, l={l}: {n} instances (g of degree <= 2, cofactor of degree <= 1, u '
              f'monic of degree <= 2), {n_lc} with p | lc(f): u divides g modulo p^l in all')
    # negative control: f not squarefree modulo p
    f, g, u = mul((-1, 1), (-6, 1)), (-1, 1), (-6, 1)
    print('  (b) control f=(X-1)(X-6), p=5, g=X-1, u=X-6: u|f mod 25:',
          modp(divmod_monic(f, u)[1], 25) == (), ' u|g mod 5:', modp(divmod_monic(g, u)[1], 5) == (),
          ' u|g mod 25:', modp(divmod_monic(g, u)[1], 25) == ())


def test_c():
    # f = 2X + 2, p = 2, u = (X): f = lc(f) u modulo 2, but no monic v = X + 2b has f = 2 v mod 4
    f = (2, 2)
    ok = [b for b in range(2) if modp(sub(f, mul((2,), (2 * b, 1))), 4) == ()]
    print('  (c) f=2X+2, p=2, u=X: f - 2u = 0 mod 2:', modp(sub(f, mul((2,), (0, 1))), 2) == (),
          '; monic lifts v with f = 2v mod 4:', ok)


if __name__ == '__main__':
    test_a()
    test_b()
    test_c()
