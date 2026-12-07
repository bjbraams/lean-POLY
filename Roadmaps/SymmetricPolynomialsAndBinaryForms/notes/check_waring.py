# Layer 2 checks: Waring's formula for p_k in the e's and in the h's, and the integrality of
# waringCoeff k r = k (|r| - 1)! / prod_j r_j!  (natural-number division, |r| = sum_j r_j).
# Run: python3 -I check_waring.py
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod
import sympy as sp

def esym(xs, k):
    return sp.Add(*[sp.Mul(*c) for c in combinations(xs, k)])
def hsym(xs, k):
    return sp.Add(*[sp.Mul(*c) for c in combinations_with_replacement(xs, k)])

def index(k):
    # r : Fin k -> N with sum_j (j + 1) r_j = k, enumerated through the partitions of k
    out = []
    for part in sp.utilities.iterables.partitions(k):
        out.append(tuple(part.get(j + 1, 0) for j in range(k)))
    return out if k > 0 else [()]

def waring(k, r):
    s = sum(r)
    num = k * factorial(s - 1 if s >= 1 else 0)
    den = prod(factorial(t) for t in r)
    return num // den, num % den

print("integrality: prod r_j! divides k (|r|-1)! for every r in the index, k = 1..12")
print(" ", all(waring(k, r)[1] == 0 for k in range(1, 13) for r in index(k)))
print("junk value at k = 0: the index is {()} and waringCoeff 0 () =", waring(0, ())[0])

for n in (2, 3, 5):
    x = sp.symbols('x0:%d' % n)
    okE = okH = True
    for k in range(1, 7):
        pk = sum(t**k for t in x)
        E = sp.Add(*[(-1)**(k + sum(r)) * waring(k, r)[0] *
                     sp.Mul(*[esym(x, j + 1)**r[j] for j in range(k)]) for r in index(k)])
        H = sp.Add(*[(-1)**(sum(r) + 1) * waring(k, r)[0] *
                     sp.Mul(*[hsym(x, j + 1)**r[j] for j in range(k)]) for r in index(k)])
        okE &= sp.expand(pk - E) == 0
        okH &= sp.expand(pk - H) == 0
    print("n = %d variables, k = 1..6: e-form %s, h-form %s" % (n, okE, okH))

print("explicit coefficients (r listed as multiplicities of parts 1, 2, ...):")
for k in (2, 3, 4):
    print("  k = %d:" % k, [(r, (-1)**(k + sum(r)) * waring(k, r)[0]) for r in index(k)])
print("negative control: dropping the sign (-1)^(k+|r|) breaks k = 2 in 2 variables:")
x = sp.symbols('x0:2')
bad = sp.Add(*[waring(2, r)[0] * sp.Mul(*[esym(x, j + 1)**r[j] for j in range(2)]) for r in index(2)])
print("  p2 - unsigned sum =", sp.expand(sum(t**2 for t in x) - bad))

print("Newton recursion for the universal W_k in Z[E_1..E_k], k = 1..9:")
E = sp.symbols('E1:11')
def W(k):
    return sp.Add(*[(-1)**(k + sum(r)) * waring(k, r)[0] * sp.Mul(*[E[j]**r[j] for j in range(k)])
                    for r in index(k)])
Ws = {k: sp.expand(W(k)) for k in range(1, 10)}
print(" ", all(sp.expand(Ws[k] - (sum((-1)**(i - 1) * E[i - 1] * Ws[k - i] for i in range(1, k))
                                   + (-1)**(k - 1) * k * E[k - 1])) == 0 for k in range(1, 10)))
