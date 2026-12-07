"""Checks for Layer 1: divided differences over a field, Neville-Aitken, Newton's form."""
import sys, random
sys.path.insert(0, '.')
from common import *
random.seed(2)
R = sp.Rational

def dd(a, b, i, k):
    if k == 0:
        return b(i)
    den = a(i + k) - a(i)   # Lean: level k + 1 divides by a (i + k + 1) - a i
    return 0 if den == 0 else (dd(a, b, i + 1, k - 1) - dd(a, b, i, k - 1)) / den

def interp(nodes, a, b):
    return sp.expand(sp.interpolate([(a(j), b(j)) for j in nodes], x)) if nodes else sp.Integer(0)

def nodal(nodes, a):
    return sp.expand(sp.prod([x - a(j) for j in nodes]))

def nodal_weight(nodes, a, j):
    return sp.Integer(1) / sp.prod([a(j) - a(l) for l in nodes if l != j], start=sp.Integer(1))

def rand_nodes(m):
    out = []
    while len(out) < m:
        v = R(random.randint(-9, 9), random.choice([1, 2, 3]))
        if v not in out:
            out.append(v)
    return out

out = []
bad = {k: 0 for k in ['sum', 'coeff', 'neville', 'addnode', 'newton', 'lin']}
for _ in range(40):
    m = random.randint(1, 6)
    av = rand_nodes(m + 3); bv = [R(random.randint(-9, 9)) for _ in range(m + 3)]
    bw = [R(random.randint(-9, 9)) for _ in range(m + 3)]
    a = lambda t: av[t]; b = lambda t: bv[t]
    i = random.randint(0, 1); k = m - 1
    nodes = list(range(i, i + k + 1))
    if dd(a, b, i, k) != sum(nodal_weight(nodes, a, j) * b(j) for j in nodes): bad['sum'] += 1
    if coeff(interp(nodes, a, b), k) != dd(a, b, i, k): bad['coeff'] += 1
    c = R(random.randint(-5, 5))
    if dd(a, lambda t: bv[t] + bw[t], i, k) != dd(a, b, i, k) + dd(a, lambda t: bw[t], i, k): bad['lin'] += 1
    if dd(a, lambda t: c * bv[t], i, k) != c * dd(a, b, i, k): bad['lin'] += 1
    # Neville on nodes i..i+k+1
    big = list(range(i, i + k + 2))
    nev = sp.expand((x - a(i)) * interp(big[1:], a, b) - (x - a(i + k + 1)) * interp(big[:-1], a, b)) / (a(i + k + 1) - a(i))
    if sp.expand(interp(big, a, b) - nev) != 0: bad['neville'] += 1
    n = m
    if sp.expand(interp(range(n + 2), a, b) - dd(a, b, 0, n + 1) * nodal(range(n + 1), a) - interp(range(n + 1), a, b)) != 0: bad['addnode'] += 1
    if sp.expand(interp(range(n + 1), a, b) - sum(dd(a, b, 0, kk) * nodal(range(kk), a) for kk in range(n + 1))) != 0: bad['newton'] += 1
out.append(f"40 random distinct-node configurations, mismatches by identity: {bad}")
# small cases
a = lambda t: sp.Integer([0, 1, 2, 3][t]); b = lambda t: sp.Integer([1, 3, 7, 13][t])   # values of x^2 + x + 1
out.append(f"nodes 0,1,2,3, values of X^2+X+1: [a0..ak] for k = 0..3: {[dd(a, b, 0, k) for k in range(4)]} (third is the leading coefficient 1, fourth is 0)")
out.append(f"Newton form: {sp.expand(sum(dd(a,b,0,k)*nodal(range(k),a) for k in range(4)))}")
a1 = lambda t: sp.Integer([2, 5][t]); b1 = lambda t: sp.Integer([4, 10][t])
out.append(f"k = 1: [2,5] with values 4,10 = {dd(a1, b1, 0, 1)} = (10-4)/(5-2)")
out.append(f"k = 0: [a_i] = b_i: {dd(a, b, 2, 0)} = 7")
# junk value: coinciding end nodes
a2 = lambda t: sp.Integer([1, 1][t]); b2 = lambda t: sp.Integer([3, 5][t])
out.append(f"negative control, coinciding nodes a0 = a1 = 1, values 3, 5: dd = {dd(a2, b2, 0, 1)} (junk x/0 = 0; the interpolation statements assume injective nodes)")
# negative control: non-injective interior node breaks coeff_interpolate (sympy refuses / mismatch)
av = [sp.Integer(v) for v in (0, 1, 0)]; bv = [sp.Integer(v) for v in (1, 2, 5)]
out.append(f"negative control, nodes 0, 1, 0 with values 1, 2, 5 (not injective): dd = {dd(lambda t: av[t], lambda t: bv[t], 0, 2)}, while no polynomial of degree <= 2 takes the values 1 and 5 at 0")
print("\n".join(out))
