# Gauss-Wantzel numerics and Frobenius densities of factorization patterns.
import sympy as sp
from itertools import combinations
from collections import Counter
x = sp.symbols('x')
print('--- totient a power of 2  <=>  n = 2^k * product of distinct Fermat primes (n <= 100000)')
fermat = [3, 5, 17, 257, 65537]
N = 100000
good = set()
for r in range(len(fermat) + 1):
    for s in combinations(fermat, r):
        m = 1
        for t in s: m *= t
        k = 0
        while (2**k)*m <= N:
            good.add((2**k)*m); k += 1
ispow2 = lambda t: t > 0 and (t & (t - 1)) == 0
tot = set(n for n in range(1, N + 1) if ispow2(int(sp.totient(n))))
print('sets agree:', tot == good, ' count', len(tot))
print('n in [3, 40] with constructible n-gon:', sorted(n for n in tot if 3 <= n <= 40))
print('phi(7) =', sp.totient(7), ' phi(9) =', sp.totient(9), ' phi(17) =', sp.totient(17), ' phi(0) convention: no n=0')
print('primes 2^j + 1 for j <= 64:', [2**j + 1 for j in range(1, 65) if sp.isprime(2**j + 1)])
print('degree of 2^(1/3):', sp.degree(sp.minimal_polynomial(sp.root(2, 3), x)), ' degree of cos(2 pi/9):',
      sp.degree(sp.minimal_polynomial(sp.cos(2*sp.pi/9), x)))

print('--- factorization patterns mod p versus cycle-type proportions')
def pattern(f, p):
    g = sp.Poly(f, x, modulus=p)
    if sp.degree(sp.gcd(g, g.diff(x))) > 0: return None   # not separable mod p
    fl = g.factor_list()[1]
    return tuple(sorted(sp.degree(h) for h, e in fl for _ in range(e)))
for f, expected in [(x**2 + 1, {(1, 1): '1/2', (2,): '1/2'}),
                    (x**3 - 2, {(1, 1, 1): '1/6', (1, 2): '1/2', (3,): '1/3'}),
                    (x**3 - 3*x + 1, {(1, 1, 1): '1/3', (3,): '2/3'}),
                    (x**4 - 10*x**2 + 1, {(1, 1, 1, 1): '1/4', (2, 2): '3/4'})]:
    ps = list(sp.primerange(2, 20000))
    c = Counter(pattern(f, p) for p in ps)
    tot_ = len(ps)
    print(f, ' primes <= 20000:', tot_, {k: round(v/tot_, 4) for k, v in c.items()}, ' expected', expected)
