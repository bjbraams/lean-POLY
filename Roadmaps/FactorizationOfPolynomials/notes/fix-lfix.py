"""Layers 6-7 (python3 -I), exact rational arithmetic.

(1) 6.2: the product of the two Gram-Schmidt norms under an adjacent exchange, for every family
    (dependent families and zero vectors included): the hypothesis of independence is not needed.
(2) 6.1: adding c * b_j to b_i (j < i) does not change the Gram-Schmidt vectors, any family.
(3) 7.1 Checks: resultants in Mathlib's convention and Hadamard's bound.
(4) 6.2 / 7.2 / 7.3 Checks.
"""
import itertools
import random
from fractions import Fraction as Fr


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def gs(b):
    """Mathlib's gramSchmidt: b*_i = b_i - sum_{j<i} <b*_j, b_i>/<b*_j, b*_j> b*_j (0 if b*_j = 0)"""
    out = []
    for v in b:
        w = list(v)
        for u in out:
            nu = dot(u, u)
            if nu != 0:
                c = Fr(dot(u, v)) / nu
                w = [a - c * x for a, x in zip(w, u)]
        out.append(tuple(w))
    return out


def mu(b, bs, i, j):
    n = dot(bs[j], bs[j])
    return Fr(dot(b[i], bs[j])) / n if n != 0 else Fr(0)


def potential(b):
    n = len(b)
    bs = gs(b)
    res = Fr(1)
    for i in range(n):
        res *= Fr(dot(bs[i], bs[i])) ** (n - 1 - i)
    return res


def is_reduced(b):
    n = len(b)
    bs = gs(b)
    if any(dot(v, v) == 0 for v in bs):
        return False
    for i in range(n):
        for j in range(i):
            if abs(mu(b, bs, i, j)) > Fr(1, 2):
                return False
    for i in range(1, n):
        if (Fr(3, 4) - mu(b, bs, i, i - 1) ** 2) * dot(bs[i - 1], bs[i - 1]) > dot(bs[i], bs[i]):
            return False
    return True


def lll(b):
    """textbook LLL (parameter 3/4) on a linearly independent integer family; counts exchanges"""
    b = [tuple(Fr(x) for x in v) for v in b]
    n = len(b)
    swaps = 0
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            bs = gs(b)
            m = mu(b, bs, k, j)
            r = (m + Fr(1, 2)).__floor__()
            if r:
                b[k] = tuple(a - r * x for a, x in zip(b[k], b[j]))
        bs = gs(b)
        if (Fr(3, 4) - mu(b, bs, k, k - 1) ** 2) * dot(bs[k - 1], bs[k - 1]) > dot(bs[k], bs[k]):
            b[k - 1], b[k] = b[k], b[k - 1]
            swaps += 1
            k = max(k - 1, 1)
        else:
            k += 1
    return b, swaps


def test1():
    random.seed(11)
    n_tot = n_dep = 0
    for _ in range(6000):
        n = random.randint(2, 4)
        d = random.randint(1, 4)
        b = [tuple(random.randint(-2, 2) for _ in range(d)) for _ in range(n)]
        if random.random() < 0.2:
            b[random.randrange(n)] = tuple([0] * d)
        bs = gs(b)
        dep = any(dot(v, v) == 0 for v in bs)
        for j in range(n - 1):
            k = j + 1
            c = list(b)
            c[j], c[k] = c[k], c[j]
            cs = gs(c)
            assert dot(cs[j], cs[j]) * dot(cs[k], cs[k]) == dot(bs[j], bs[j]) * dot(bs[k], bs[k])
            for i in range(n):
                if i not in (j, k):
                    assert cs[i] == bs[i]
            m = mu(b, bs, k, j)
            assert cs[j] == tuple(a + m * x for a, x in zip(bs[k], bs[j]))
            n_tot += 1
            n_dep += dep
    print(f'  (1) {n_tot} adjacent exchanges ({n_dep} in dependent families): the product of the '
          'two squared norms is unchanged, the other vectors are unchanged, new b*_j = '
          'b*_k + mu b*_j')
    # a dependent family explicitly: c = ((1,0),(2,0),(0,1)), exchange 0,1
    b = [(1, 0), (2, 0), (0, 1)]
    c = [(2, 0), (1, 0), (0, 1)]
    print('      c = ((1,0),(2,0),(0,1)): squared norms', [dot(v, v) for v in gs(b)],
          'after the exchange', [dot(v, v) for v in gs(c)])


def test2():
    random.seed(12)
    n_tot = 0
    for _ in range(4000):
        n = random.randint(2, 4)
        d = random.randint(1, 4)
        b = [tuple(Fr(random.randint(-2, 2)) for _ in range(d)) for _ in range(n)]
        i = random.randrange(1, n)
        j = random.randrange(0, i)
        c = Fr(random.randint(-5, 5), random.randint(1, 3))
        b2 = list(b)
        b2[i] = tuple(a + c * x for a, x in zip(b[i], b[j]))
        assert gs(b2) == gs(b)
        n_tot += 1
    print(f'  (2) {n_tot} updates b_i += c b_j (j < i): Gram-Schmidt vectors unchanged')


def sylvester_det(f, g):
    """Mathlib: resultant f g = det (sylvester f g (natDegree f) (natDegree g))"""
    m, n = max(len(f) - 1, 0), max(len(g) - 1, 0)
    co = lambda c, i: c[i] if 0 <= i < len(c) else 0
    M = [[0] * (m + n) for _ in range(m + n)]
    for i in range(m + n):
        for j in range(m + n):
            if j < m:
                M[i][j] = co(g, i - j) if j <= i <= j + n else 0
            else:
                j1 = j - m
                M[i][j] = co(f, i - j1) if j1 <= i <= j1 + m else 0
    return det(M)


def det(M):
    n = len(M)
    if n == 0:
        return 1
    total = 0
    for perm in itertools.permutations(range(n)):
        sign = 1
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    sign = -sign
        prod = 1
        for i in range(n):
            prod *= M[i][perm[i]]
        total += sign * prod
    return total


def nsq(f):
    return sum(c * c for c in f)


def test3():
    for name, f, g in [('Res(2, 3X)', (2,), (0, 3)), ('Res(X^2+1, X)', (1, 0, 1), (0, 1)),
                       ('Res(X, 1)', (0, 1), (1,)), ('Res(0, 5)', (), (5,)),
                       ('Res(0, 0)', (), ()), ('Res(0, X)', (), (0, 1)),
                       ('Res(X^2+1, X-2)', (1, 0, 1), (-2, 1)), ('Res(X-1, X+1)', (-1, 1), (1, 1)),
                       ('Res(2X+1, X)', (1, 2), (0, 1))]:
        r = sylvester_det(f, g)
        df, dg = max(len(f) - 1, 0), max(len(g) - 1, 0)
        bound = nsq(f) ** dg * nsq(g) ** df
        print(f'  (3) {name} = {r}; Res^2 = {r * r}, bound ||f||^(2 deg g) ||g||^(2 deg f) = '
              f'{bound}', '(equality)' if r * r == bound else '(strict)')
        assert r * r <= bound
    # exhaustive small
    cnt = eq = 0
    rng = range(-2, 3)
    ps = [()] + [tuple(cs) for d in range(0, 3) for cs in itertools.product(rng, repeat=d + 1)
                 if cs[-1] != 0]
    for f in ps:
        for g in ps:
            r = sylvester_det(f, g)
            df, dg = max(len(f) - 1, 0), max(len(g) - 1, 0)
            b = nsq(f) ** dg * nsq(g) ** df
            assert r * r <= b, (f, g)
            cnt += 1
            eq += r * r == b
    print(f'  (3) Hadamard bound for the resultant: {cnt} pairs of degree <= 2, coefficients in '
          f'[-2, 2] (0 and constants included), {eq} equalities, no failure')


def test4():
    # 6.2
    for b in [[(2, 0), (1, 1)], [(1, 1), (2, 0)], [(2, 0, 0), (1, 1, 0), (0, 0, 1)],
              [(1, 1, 0), (2, 0, 0), (0, 0, 1)], [(Fr(1, 2), 0), (0, 1)]]:
        bs = gs(b)
        print(f'  (4) b = {[tuple(str(x) for x in v) for v in b]}: ||b*_i||^2 = '
              f'{[str(dot(v, v)) for v in bs]}, potential {potential(b)}, mu_10 = '
              f'{mu(b, bs, 1, 0)}, reduced: {is_reduced(b)}')
    # 7.2: u = X - 34967, m = 7^6
    m = 7 ** 6
    print('  (4) 34967^2 + 34967 + 1 mod 7^6 =', (34967 ** 2 + 34967 + 1) % m)
    basis = [(-34967, 1, 0), (0, -34967, 1), (m, 0, 0)]
    red, swaps = lll(basis)
    print('  (4) LLL on (u, X u, 7^6):', [tuple(int(x) for x in v) for v in red], 'exchanges',
          swaps, 'reduced:', is_reduced(red), 'potential of the input: %.3e' %
          float(potential(basis)))
    print('  (4) 2^4 * 3^4 =', 2 ** 4 * 3 ** 4, '< 7^12 =', 7 ** 12)
    # u = X - 2, m = 5, j = 3: X^2 + 1 in the lattice, X^2 + 2 not
    print('  (4) u = X - 2, m = 5: (X^2+1)(2) =', 2 * 2 + 1, ' (X^2+2)(2) =', 2 * 2 + 2)
    # 7.3 negative control: m = 2, u = X, g = X^2 - 3X - 2, j = 3
    fam = [(0, 1, 0), (0, 0, 1), (2, 0, 0)]      # X, X^2, 2 as coefficient vectors
    print('  (4) m = 2, u = X, j = 3: family (X, X^2, 2) reduced:', is_reduced(fam),
          '; it spans {b : b(0) even}; bound 2^((j-1) deg g) ||g||^(2(j-1+deg g)) =',
          2 ** (2 * 2) * 14 ** 4, '>= m^2 =', 4, '; disc(g) =', 9 + 8)
    red, swaps = lll([(0, 1, 0), (0, 0, 1), (2, 0, 0)])
    # 6.3 Checks
    for b in [[(1, 0), (0, 1)], [(2, 0), (1, 1)], [(1, 1), (1, -1)]]:
        print(f'  (4) {b} reduced: {is_reduced(b)}')
    # 6.1 Check
    b = [(Fr(1), Fr(0)), (Fr(3, 2), Fr(1))]
    bs = gs(b)
    b2 = [b[0], tuple(x - 2 * y for x, y in zip(b[1], b[0]))]
    print('  (4) b = ((1,0),(3/2,1)): mu_10 =', mu(b, bs, 1, 0), '; b_1 - 2 b_0 =',
          tuple(str(x) for x in b2[1]), 'mu =', mu(b2, gs(b2), 1, 0))


if __name__ == '__main__':
    test1()
    test2()
    test3()
    test4()
