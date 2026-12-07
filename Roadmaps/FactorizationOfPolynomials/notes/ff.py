"""Small exact finite-field and polynomial library for the numerical checks.

GF(q) for q = p^r is represented by integers 0..q-1 (base-p digit vectors of polynomials in a
fixed root t of a fixed irreducible modulus). Polynomials over GF(q) are tuples of coefficients,
lowest degree first, without trailing zeros (the zero polynomial is ()).
"""
import itertools
from functools import reduce
from math import gcd

# Conway-style moduli (monic, irreducible over F_p), coefficients low->high, excluding leading 1.
MODULI = {(2, 1): [0], (3, 1): [0], (5, 1): [0], (7, 1): [0], (11, 1): [0], (13, 1): [0],
          (2, 2): [1, 1], (2, 3): [1, 1, 0], (2, 4): [1, 1, 0, 0], (3, 2): [2, 2, 0][:2],
          (2, 5): [1, 0, 1, 0, 0], (2, 6): [1, 1, 0, 0, 0, 0], (5, 2): [2, 1], (3, 3): [1, 2, 0],
          (7, 2): [3, 1], (2, 8): [1, 0, 1, 1, 1, 0, 0, 0], (3, 4): [2, 0, 0, 1]}


class GF:
    def __init__(self, p, r=1):
        self.p, self.r, self.q = p, r, p ** r
        q = self.q
        if r == 1:
            self.add = [[(a + b) % p for b in range(q)] for a in range(q)]
            self.mul = [[(a * b) % p for b in range(q)] for a in range(q)]
        else:
            mod = MODULI[(p, r)]  # t^r = -(mod[0] + mod[1] t + ...)
            def vec(a):
                return [(a // p ** i) % p for i in range(r)]
            def num(v):
                return sum(c * p ** i for i, c in enumerate(v))
            self.add = [[num([(x + y) % p for x, y in zip(vec(a), vec(b))]) for b in range(q)]
                        for a in range(q)]
            def mulv(u, v):
                prod = [0] * (2 * r - 1)
                for i, x in enumerate(u):
                    for j, y in enumerate(v):
                        prod[i + j] = (prod[i + j] + x * y) % p
                for k in range(2 * r - 2, r - 1, -1):
                    c = prod[k]
                    if c:
                        prod[k] = 0
                        for i in range(r):
                            prod[k - r + i] = (prod[k - r + i] - c * mod[i]) % p
                return prod[:r]
            self.mul = [[num(mulv(vec(a), vec(b))) for b in range(q)] for a in range(q)]
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        self.inv = [None] + [next(b for b in range(q) if self.mul[a][b] == 1) for a in range(1, q)]
        # sanity: field axioms on a sample
        for a in range(q):
            assert self.mul[a][1] == a and self.add[a][0] == a
            if a:
                assert self.mul[a][self.inv[a]] == 1
        # all nonzero elements must be invertible -> it is a field
        self.elems = list(range(q))

    def pw(self, a, e):
        res = 1
        for _ in range(e):
            res = self.mul[res][a]
        return res

    def order(self, a):
        if a == 0:
            return 0
        e, x = 1, a
        while x != 1:
            x = self.mul[x][a]
            e += 1
        return e

    # ---------- polynomials ----------
    def trim(self, f):
        f = list(f)
        while f and f[-1] == 0:
            f.pop()
        return tuple(f)

    def padd(self, f, g):
        n = max(len(f), len(g))
        return self.trim([self.add[f[i] if i < len(f) else 0][g[i] if i < len(g) else 0]
                          for i in range(n)])

    def pneg(self, f):
        return tuple(self.neg[c] for c in f)

    def psub(self, f, g):
        return self.padd(f, self.pneg(g))

    def pmul(self, f, g):
        if not f or not g:
            return ()
        res = [0] * (len(f) + len(g) - 1)
        for i, a in enumerate(f):
            if a:
                for j, b in enumerate(g):
                    if b:
                        res[i + j] = self.add[res[i + j]][self.mul[a][b]]
        return self.trim(res)

    def pdivmod(self, f, g):
        assert g
        f = list(f)
        lc_inv = self.inv[g[-1]]
        dq = len(f) - len(g)
        if dq < 0:
            return (), self.trim(f)
        quo = [0] * (dq + 1)
        for k in range(dq, -1, -1):
            c = self.mul[f[k + len(g) - 1]][lc_inv]
            quo[k] = c
            if c:
                for j, b in enumerate(g):
                    f[k + j] = self.add[f[k + j]][self.neg[self.mul[c][b]]]
        return self.trim(quo), self.trim(f[:len(g) - 1])

    def pmod(self, f, g):
        return self.pdivmod(f, g)[1]

    def pdvd(self, g, f):
        """g divides f"""
        if not g:
            return not f
        return self.pmod(f, g) == ()

    def ppow(self, f, e, mod=None):
        res, base = (1,), f
        while e:
            if e & 1:
                res = self.pmul(res, base)
                if mod:
                    res = self.pmod(res, mod)
            base = self.pmul(base, base)
            if mod:
                base = self.pmod(base, mod)
            e >>= 1
        return res

    def peval(self, f, x):
        acc = 0
        for c in reversed(f):
            acc = self.add[self.mul[acc][x]][c]
        return acc

    def pgcd(self, f, g):
        while g:
            f, g = g, self.pmod(f, g)
        if f:
            lc = self.inv[f[-1]]
            f = tuple(self.mul[lc][c] for c in f)
        return f

    def monic_polys(self, m):
        for coeffs in itertools.product(range(self.q), repeat=m):
            yield tuple(coeffs) + (1,)

    def deg(self, f):
        return len(f) - 1

    def X_pow(self, e):
        return tuple([0] * e + [1])

    def is_irreducible(self, f):
        m = self.deg(f)
        if m < 1:
            return False
        # Rabin/Ben-Or style: no common factor with X^{q^i} - X for i <= m/2
        X = (0, 1)
        xp = X
        for i in range(1, m // 2 + 1):
            xp = self.ppow(xp, self.q, f)
            if self.pgcd(f, self.psub(xp, X)) != (1,):
                return False
        return True

    def monic_irreducibles(self, m):
        return [f for f in self.monic_polys(m) if self.is_irreducible(f)]

    def factor(self, f):
        """normalized factorization of a nonzero polynomial: dict monic irreducible -> multiplicity
        (brute force trial division by monic irreducibles of increasing degree)."""
        assert f
        res = {}
        lc = self.inv[f[-1]]
        f = tuple(self.mul[lc][c] for c in f)
        d = 1
        while self.deg(f) >= 1:
            if 2 * d > self.deg(f):
                res[f] = res.get(f, 0) + 1
                break
            for g in self.monic_irreducibles(d):
                while self.deg(f) >= d and self.pdvd(g, f):
                    f = self.pdivmod(f, g)[0]
                    res[g] = res.get(g, 0) + 1
            d += 1
        return res


def lcm(a, b):
    return a * b // gcd(a, b) if a and b else 0


def totient(n):
    if n == 0:
        return 0
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


def mobius(n):
    res, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            res = -res
        p += 1
    if m > 1:
        res = -res
    return res


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mult_order(a, e):
    """orderOf (a : ZMod e) as Mathlib defines it: 0 if a is not a unit (or e = 0 and a != +-1)."""
    if e == 0:
        return 1 if a == 1 else (2 if a == -1 else 0)
    if e == 1:
        return 1
    if gcd(a, e) != 1:
        return 0
    k, x = 1, a % e
    while x != 1:
        x = x * a % e
        k += 1
    return k
