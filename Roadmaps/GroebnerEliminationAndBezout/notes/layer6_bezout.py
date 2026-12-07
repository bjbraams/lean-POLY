"""Layer 6: Bézout's theorem; dimensions of quotients, local multiplicities, Hilbert series."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sympy import symbols, Rational, solve, expand, series, prod
from groebner_tools import quotient_dim, local_multiplicity, hilbert_function
x, y, z, t = symbols('x y z t')
print("Circle and ellipse: f = x^2 + y^2 - 1, g = x^2/4 + y^2 - 1; leading forms x^2+y^2, x^2/4+y^2")
F = [x**2 + y**2 - 1, Rational(1, 4)*x**2 + y**2 - 1]
print("  dim k[x,y]/(leading forms) =", quotient_dim([x**2 + y**2, Rational(1, 4)*x**2 + y**2], (x, y)))
print("  dim k[x,y]/(f,g) =", quotient_dim(F, (x, y)), "= 2*2")
pts = solve(F, [x, y], dict=True); print("  points", pts)
print("  multiplicities", [local_multiplicity(F, (x, y), (p[x], p[y])) for p in pts], "sum 4")
print("Negative control: f = xy - 1, g = xy + y - 2: leading forms xy, xy (not finite codimension)")
G2 = [x*y - 1, x*y + y - 2]
print("  points", solve(G2, [x, y], dict=True), "; dim k[x,y]/(f,g) =", quotient_dim(G2, (x, y)), "!= 4")
print("Degree-0 members: f = (1, y^2): leading forms (1, y^2) span the unit ideal; quotient 0 = 0*2")
print("f = (x + x^2, y): dim =", quotient_dim([x + x**2, y], (x, y)), "= 2*1")
print("f = (x^2 + 1, y) over R: dim =", quotient_dim([x**2 + 1, y], (x, y)), "= 2*1, no real point")

print("\nCLO IVA §8.7, Example 9, pp.458-459: f = x^3 + y^3 - 2xyz, g = 2x^3 - 4x^2y + 3xy^2 + y^3 - 2y^2z")
f = x**3 + y**3 - 2*x*y*z; g = 2*x**3 - 4*x**2*y + 3*x*y**2 + y**3 - 2*y**2*z
fa, ga = f.subs(z, 1), g.subs(z, 1)
print("  at infinity z = 0: common zeros of x^3+y^3 and 2x^3-4x^2y+3xy^2+y^3:",
      solve([f.subs(z, 0).subs(y, 1), g.subs(z, 0).subs(y, 1)], x), "(none with y = 1; x = y = 0 excluded)")
print("  dim k[x,y]/(f*, g*) in the chart z = 1:", quotient_dim([fa, ga], (x, y)), "= 3*3")
pts = solve([fa, ga], [x, y], dict=True)
print("  points", pts)
print("  multiplicities", [local_multiplicity([fa, ga], (x, y), (p[x], p[y])) for p in pts], "(CLO: 5, 3, 1)")
fx, gx = f.subs(x, 1), g.subs(x, 1)
print("  chart x = 1 at (1:1:1): multiplicity", local_multiplicity([fx, gx], (y, z), (1, 1)), "(chart z = 1 gives 3)")
print("Negative control: f = g = x (not relatively prime): the projective zero set x = 0 is a line.")

print("\nHilbert series of k[x,y]/(x^2, y^3): HF =", hilbert_function([x**2, y**3], (x, y), 7))
num = expand(sum(c * t**s for s, c in enumerate(hilbert_function([x**2, y**3], (x, y), 7))) * (1 - t)**2)
print("  HS*(1-t)^2 truncated at degree 7:", series(num, t, 0, 8).removeO(), "; (1-t^2)(1-t^3) =", expand((1 - t**2)*(1 - t**3)))
hf = hilbert_function([x**2, x*y], (x, y), 6)
num = expand(sum(c * t**s for s, c in enumerate(hf)) * (1 - t)**2)
print("Negative control (x^2, xy), not regular: HF =", hf, "; HS*(1-t)^2 =", series(num, t, 0, 6).removeO(),
      "!= (1-t^2)^2 =", expand((1 - t**2)**2))
print("Regularity needs positive degrees: g = (0, 1) in k[x,y] has quotient 0 (finite) but 0 is not regular on k[x,y]")
