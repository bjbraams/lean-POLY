"""Layer 5: a reduced Groebner basis of degree above the generators (grevlex x > y > z > w)."""
from sympy import symbols, groebner, Poly, total_degree
x, y, z, w = symbols('x y z w')
F = [x**3 - y*z*w, x*y - z**2, x**2*z - y**2*w]
G = groebner(F, x, y, z, w, order='grevlex')
print("generators of degree <= 3:", F)
print("reduced basis:", G.exprs)
print("degrees:", [total_degree(g) for g in G.exprs], "; contains z^5 - y^4 w:",
      any((g - (z**5 - y**4*w)).expand() == 0 or (g + (z**5 - y**4*w)).expand() == 0 for g in G.exprs))
print("Dube bound (d+2)^(3^N) with d = 3, N = 4:", 5**81 > 5)
print("Cofactor example: x^k - 1 = (x^(k-1) + ... + 1)(x - 1) for k = 5:",
      ((x**4 + x**3 + x**2 + x + 1)*(x - 1)).expand())
