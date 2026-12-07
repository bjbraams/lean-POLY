# Layer 4 checks: degrees of basic invariants against |G| and the number of pseudoreflections,
# by brute force over small finite fields.  A pseudoreflection is g with dim(V / V^g) = 1.
# Run: python3 -I check_cst.py
from itertools import product, permutations
from math import prod

def rank_mod(M, p):
    M = [row[:] for row in M]; r = 0
    rows, cols = len(M), len(M[0]) if M else 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] % p), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [v * inv % p for v in M[r]]
        for i in range(rows):
            if i != r and M[i][c] % p:
                t = M[i][c]; M[i] = [(a - t * b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return r

def codim_fixed(g, p):
    n = len(g)
    return rank_mod([[(g[i][j] - (i == j)) % p for j in range(n)] for i in range(n)], p)

def report(name, G, p, degrees, expect_sum):
    N = sum(1 for g in G if codim_fixed(g, p) == 1)
    n = len(degrees)
    print("%s: |G| = %d, prod d = %d, sum d = %d, n + #pseudoreflections = %d (%s)" %
          (name, len(G), prod(degrees), sum(degrees), n + N, expect_sum))

def gl(n, p):
    out = []
    for e in product(range(p), repeat=n * n):
        g = [list(e[i * n:(i + 1) * n]) for i in range(n)]
        if rank_mod(g, p) == n: out.append(g)
    return out

# S_3 permuting coordinates of F_5^3, |G| = 6 invertible; basic invariants e1, e2, e3
S3 = [[[1 if p[i] == j else 0 for j in range(3)] for i in range(3)] for p in permutations(range(3))]
report("S_3 on F_5^3 (nonmodular)", S3, 5, [1, 2, 3], "expect equal")
# mu_3 in F_7 acting on F_7 by multiplication: invariant x^3
report("mu_3 = <2> on F_7 (nonmodular)", [[[1]], [[2]], [[4]]], 7, [3], "expect equal")
# GL_2(F_2) and GL_2(F_3): Dickson invariants of degrees q^2 - q and q^2 - 1 (modular)
report("GL_2(F_2) on F_2^2 (modular)", gl(2, 2), 2, [2, 3], "equal here by accident")
report("GL_2(F_3) on F_3^2 (modular)", gl(2, 3), 3, [6, 8], "negative control: product holds,"
       " sum fails")
# {±1} on F_5^2: no pseudoreflections, invariants x^2, xy, y^2 are not polynomial
G = [[[1, 0], [0, 1]], [[4, 0], [0, 4]]]
print("{±1} on F_5^2: pseudoreflections =", sum(1 for g in G if codim_fixed(g, 5) == 1),
      "(negative control: pseudoreflection subgroup is trivial, invariants x^2, xy, y^2 satisfy"
      " (xy)^2 = x^2 y^2, so not polynomial)")
# Degree comparison: H = 1 (degrees 1,1,1) inside S_3 (degrees 1,2,3): #{d_G <= k} <= #{d_H <= k}
dH, dG = [1, 1, 1], [1, 2, 3]
print("degree comparison H = 1 <= S_3:", all(sum(d <= k for d in dG) <= sum(d <= k for d in dH)
                                             for k in range(0, 5)))
# Hilbert series of F[x0,x1,x2]^{S_3} versus prod (1 - t^d)^{-1}: count monomial orbits
def dim_sym(k):  # partitions of k into at most 3 parts
    return sum(1 for a in range(k + 1) for b in range(a + 1) for c in range(b + 1) if a + b + c == k)
def coeff_prod(k, ds):
    c = [1] + [0] * k
    for d in ds:
        for i in range(d, k + 1): c[i] += c[i - d]
    return c[k]
print("S_3 Hilbert series = 1/((1-t)(1-t^2)(1-t^3)) up to degree 12:",
      all(dim_sym(k) == coeff_prod(k, [1, 2, 3]) for k in range(13)))
