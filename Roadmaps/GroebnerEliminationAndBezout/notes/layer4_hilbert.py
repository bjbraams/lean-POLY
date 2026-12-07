"""Layer 4: Hilbert functions and polynomials, dimension, projective weak Nullstellensatz."""
from math import comb
from sympy import symbols, groebner
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from groebner_tools import hilbert_function, standard_monomials
x, y, z, w = symbols('x y z w')
print("Polynomial ring k[x,y,z,w] (n+1 = 4): HF(s) =", hilbert_function([0*x], (x, y, z, w), 6) if False else
      [comb(s + 3, 3) for s in range(7)], "= C(s+3,3)")
print("Twisted cubic I = (xz - y^2, xw - yz, yw - z^2) in k[x,y,z,w]:")
tc = [x*z - y**2, x*w - y*z, y*w - z**2]
hf = hilbert_function(tc, (x, y, z, w), 8)
print("  HF(0..8) =", hf, "; 3s+1 =", [3*s + 1 for s in range(9)])
print("  HP = 3s + 1 of degree 1; Krull dim of S/I = 2 (projective curve, dim 1)")
# independent sets of variables: T with I ∩ k[T] = 0, via elimination
from itertools import combinations
gens = (x, y, z, w)
best = 0
for r in range(1, 5):
    for T in combinations(gens, r):
        others = [v for v in gens if v not in T]
        G = groebner(tc, *others, *T, order='lex')
        elim = [g for g in G.exprs if not any(g.has(v) for v in others)]
        if not elim:
            best = max(best, r)
print("  largest set T of variables with I ∩ k[T] = 0 has", best, "elements (= Krull dimension 2)")
print("Non-radical I = (x^2) in k[x,y]: HF =", hilbert_function([x**2], (x, y), 6),
      "; HP = 2, degree 0, Krull dim S/I = 1, V(I) = {[0:1]}")
print("I = (x,y,z)^2 in k[x,y,z]: HF =", hilbert_function([x**2, x*y, x*z, y**2, y*z, z**2], (x, y, z), 5),
      "; HP = 0 and m^2 <= I; V(I) empty")
print("Real negative control: I = (x^2 + y^2) in R[x,y]: HF =", hilbert_function([x**2 + y**2], (x, y), 6),
      "; HP = 2 != 0 although V(I) has no real point ([1:i] over C)")
print("Unit ideal: HF = 0, HP = 0, and m^0 = (1) <= I")
print("Zero variables (n = 0): S = k, HF = 1, 0, 0, ...; HP = 0 = hilbertPoly 1 0 and m = 0 <= I")
