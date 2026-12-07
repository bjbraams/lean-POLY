# Numbers for the corrections after the pre-review (F01, C01, C03, C04).
import sympy as sp
from collections import Counter
x = sp.symbols('x')

print('--- F01: splitting fields of X^2 - sqrt2 and X^2 + sqrt2 over Q(sqrt2)')
r1 = sp.root(2, 4)            # root of X^2 - sqrt2
r2 = sp.I * sp.root(2, 4)     # root of X^2 + sqrt2
for name, r in [('Q(2^(1/4))', r1), ('Q(i 2^(1/4))', r2)]:
    m = sp.minimal_polynomial(r, x)
    print(name, 'minimal polynomial over Q:', m, ' degree', sp.degree(m, x),
          ' contains sqrt2:', sp.simplify(r**2 + 0) in (sp.sqrt(2), -sp.sqrt(2)))
# each field is Q(sqrt2)(r), of degree 4/2 = 2 over Q(sqrt2); i in Q(r)?  X^2+1 over Q(r):
for name, r in [('Q(2^(1/4))', r1), ('Q(i 2^(1/4))', r2)]:
    print(name, ': X^2 + 1 factors over it as', sp.factor_list(x**2 + 1, extension=r)[1])
print('the two fields are distinct: 2^(1/4) in Q(i 2^(1/4))?',
      len(sp.factor_list(x**4 - 2, extension=r2)[1]), 'factors of X^4-2 there (4 would mean split)')
print('X^4 - 2 over Q(2^(1/4)):', sp.factor_list(x**4 - 2, extension=r1)[1])
print('X^4 - 2 over Q(i 2^(1/4)):', sp.factor_list(x**4 - 2, extension=r2)[1])

print('--- C01: X^5 - 3X - 3 (Eisenstein at 3, integer b = -3 < a = 3)')
f = sp.Poly(x**5 - 3*x - 3, x)
print('real roots', len(sp.real_roots(f)), ' irreducible', f.is_irreducible)

print('--- C03: pairs and triples in the quintic sweep, a <= 60')
pairs = set(); triples = 0
for a in range(1, 61):
    for b in range(1, a):
        for p in sp.primerange(2, 61):
            if a % p == 0 and b % p == 0 and b % (p*p) != 0:
                pairs.add((a, b)); triples += 1
print('pairs', len(pairs), ' triples', triples)
g = x**5 + 15*x + 12
G = sp.Poly(g, x)
print('X^5 + 15X + 12: irreducible', G.is_irreducible, ' real roots', len(sp.real_roots(G)),
      ' disc', sp.factorint(sp.discriminant(g, x)))
from sympy.polys.numberfields.galoisgroups import galois_group
for h in [g, x**5 - 2*x + 2]:
    print(h, ': order of the Galois group', galois_group(sp.Poly(h, x))[0].order(),
          ' real roots', len(sp.real_roots(sp.Poly(h, x))))
disc = sp.discriminant(g, x)
pat = Counter(); tot = 0
for p in sp.primerange(7, 3000):
    if disc % p == 0: continue
    fl = sp.factor_list(g, modulus=p)[1]
    key = tuple(sorted(sp.degree(h, x) for h, e in fl for _ in range(e)))
    pat[key] += 1; tot += 1
for k, v in sorted(pat.items()):
    print('pattern', k, v, round(v / tot, 3))
print('primes counted', tot)

print('--- C04: Q(B^(1/3)) for B = <2> Q^(x3) inside an algebraic closure')
w = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2
th = sp.root(2, 3) + w   # primitive element of Q(2^(1/3), omega)
print('[Q(2^(1/3), omega) : Q] =', sp.degree(sp.minimal_polynomial(th, x), x))
print('|B/Q^(x3)| = 3, |mu_3(Q)| = 1, |Hom(B/Q^(x3), mu_3(Q))| = 1')
