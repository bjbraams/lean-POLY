"""Checks for Layer 1 (Newton polytopes): C(fg) = C(f) + C(g) and its companions.

Run: python3 -I check_newton_polytope.py > check_newton_polytope.out
"""
import itertools
import random
from fractions import Fraction

import sympy as sp
from scipy.spatial import ConvexHull
import numpy as np

x, y, z = sp.symbols('x y z')
random.seed(1)


def support(f, gens):
    p = sp.Poly(sp.expand(f), *gens)
    return {m for m, c in p.terms() if c != 0}


def support_mod(f, gens, n):
    p = sp.Poly(sp.expand(f), *gens)
    return {m for m, c in p.terms() if c % n != 0}


def vertices(points):
    """Vertices of the convex hull of a finite set of integer points (exact for dim <= 3)."""
    pts = sorted(set(points))
    if len(pts) <= 1:
        return set(pts)
    arr = np.array(pts, dtype=float)
    # affine dimension
    d = np.linalg.matrix_rank(arr - arr[0])
    if d == 0:
        return {pts[0]}
    if d == 1:
        # points on a line: extremes along the direction
        v = arr[-1] - arr[0]
        k = max(range(len(pts)), key=lambda i: np.dot(arr[i] - arr[0], v))
        j = min(range(len(pts)), key=lambda i: np.dot(arr[i] - arr[0], v))
        return {pts[j], pts[k]}
    # project onto affine span for full-dimensional hull
    u, s, vt = np.linalg.svd(arr - arr.mean(axis=0))
    proj = (arr - arr.mean(axis=0)) @ vt[:d].T
    hull = ConvexHull(proj)
    return {pts[i] for i in hull.vertices}


def minkowski_vertices(A, B):
    return vertices([tuple(a + b for a, b in zip(p, q)) for p in A for q in B])


def affine_dim(points):
    pts = list(points)
    if len(pts) <= 1:
        return 0
    arr = np.array(pts, dtype=float)
    return int(np.linalg.matrix_rank(arr - arr[0]))


def rand_poly(gens, deg, terms, lo=-3, hi=3):
    f = 0
    for _ in range(terms):
        e = [random.randint(0, deg) for _ in gens]
        c = random.randint(lo, hi)
        f += c * sp.prod([g ** k for g, k in zip(gens, e)])
    return sp.expand(f)


print("== Ostrowski: vertices of C(fg) equal vertices of C(f)+C(g) over Z (random trials)")
ok = 0
for trial in range(300):
    gens = (x, y) if trial % 2 == 0 else (x, y, z)
    f = rand_poly(gens, 3, 4)
    g = rand_poly(gens, 3, 4)
    if f == 0 or g == 0:
        continue
    Vfg = vertices(support(f * g, gens))
    Vsum = minkowski_vertices(vertices(support(f, gens)), vertices(support(g, gens)))
    assert Vfg == Vsum, (f, g)
    # coefficient at a vertex of the sum is the product of the vertex coefficients
    pf = sp.Poly(f, *gens); pg = sp.Poly(g, *gens); pfg = sp.Poly(sp.expand(f * g), *gens)
    for v in Vsum:
        pairs = [(a, b) for a in support(f, gens) for b in support(g, gens)
                 if tuple(i + j for i, j in zip(a, b)) == v]
        assert len(pairs) == 1, (f, g, v, pairs)
        a, b = pairs[0]
        assert pfg.coeff_monomial(v) == pf.coeff_monomial(a) * pg.coeff_monomial(b)
    # dimension additivity (vectorSpan of sum = sum of vectorSpans)
    Sf, Sg = support(f, gens), support(g, gens)
    dim_sum = affine_dim(support(f * g, gens))
    stacked = [tuple(p[i] - list(Sf)[0][i] for i in range(len(gens))) for p in Sf] + \
              [tuple(q[i] - list(Sg)[0][i] for i in range(len(gens))) for q in Sg]
    assert dim_sum == int(np.linalg.matrix_rank(np.array(stacked, dtype=float))), (f, g)
    ok += 1
print("trials passed:", ok)

print("== zero divisors: over Z/4, (2x+1)^2 = 4x^2+4x+1 = 1")
f = 2 * x + 1
print("support of f mod 4:", sorted(support_mod(f, (x,), 4)))
print("support of f^2 mod 4:", sorted(support_mod(f * f, (x,), 4)))
print("C(f)+C(f) = [0,2], C(f^2) = {0}: equality fails, inclusion C(f^2) in C(f)+C(f) holds")

print("== cancellation inside: (x+y)(x-y) = x^2 - y^2 drops the interior point (1,1)")
print(sorted(support((x + y) * (x - y), (x, y))), "vertices", sorted(vertices(support((x + y) * (x - y), (x, y)))))

print("== C(f^n) = n C(f): f = 1 + x + y, n = 3")
f = 1 + x + y
print(sorted(vertices(support(f ** 3, (x, y)))))

print("== C(f+g) in conv(C(f) u C(g)); strict: f = x + 1, g = -x + y")
print(sorted(support((x + 1) + (-x + y), (x, y))))

print("== segment criterion")
for F, note in [(x ** 2 + y ** 3, "segment (2,0)-(0,3), gcd 1"),
                (x ** 2 - y ** 2, "segment (2,0)-(0,2) contains (1,1)"),
                (x ** 2 + y ** 2, "segment (2,0)-(0,2), irreducible over Q although (1,1) lies on it"),
                (x * y + x, "segment (1,1)-(1,0) primitive, but X0 divides f"),
                (x ** 3 * y + y ** 4 + 0, "segment (3,1)-(0,4): lattice points (2,2),(1,3) inside"),
                (x ** 5 + y ** 3 + 2 * x * 0, "segment (5,0)-(0,3), gcd 1"),
                (2 * x + 2 * y, "over Z: constant factor 2; over Q a unit"),
                (x ** 4 * y ** 2 + z ** 3, "segment (4,2,0)-(0,0,3): gcd(4,2,3)=1")]:
    fl = sp.factor_list(F)
    print(F, "|", note, "| factor_list over Q:", fl)

print("== one variable: C(f) = [natTrailingDegree, natDegree]")
f = x ** 2 * (3 + x - x ** 4)
S = support(f, (x,))
print("support", sorted(S), "min", min(S), "max", max(S))
print("== Laurent: (x^-1 + y)(x - y^-1) = 1 - x^-1 y^-1 + x y - 1 : constant terms cancel")
L = sp.expand((1 / x + y) * (x - 1 / y))
print(L)
print("C(F1)+C(F2) vertices: (-1,0)+(1,0)=(0,0)? no; extreme points of sum computed below")
A = [(-1, 0), (0, 1)]; B = [(1, 0), (0, -1)]
print("sum vertices", sorted(minkowski_vertices(A, B)))
print("support of product", sorted([(m[0], m[1]) for m in [(0, 0), (-1, -1), (1, 1)]]), "after cancellation:",
      "terms", L)
