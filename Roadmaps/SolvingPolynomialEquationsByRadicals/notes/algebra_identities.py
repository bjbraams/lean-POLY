# Symbolic checks of the polynomial identities of Layers 2 and 4 (Cardano, Ferrari, resolvents).
import sympy as sp
X, w, u, v, p, q, b, c, d, y, m = sp.symbols('X w u v p q b c d y m')
a0, a1, a2, a3 = sp.symbols('a0 a1 a2 a3')
rel = w**2 + w + 1   # a primitive cube root of unity

def red(e):
    e = sp.expand(e)
    return sp.rem(sp.Poly(e, w), sp.Poly(rel, w)).as_expr().expand()

# cardano: with q = -(u^3+v^3), p = -3uv
P = -3*u*v; Q = -(u**3 + v**3)
prod = (X - (u + v))*(X - (w*u + w**2*v))*(X - (w**2*u + w*v))
print('cardano identity residue:', sp.simplify(red(prod - (X**3 + P*X + Q))))

# exists_cardano_of_roots: roots a0,a1,a2 with a0+a1+a2 = 0
A2 = -a0 - a1
pp = a0*a1 + a0*A2 + a1*A2          # e2
qq = -a0*a1*A2                      # -e3
U = (a0 + w*a1 + w**2*A2)/3
V = (a0 + w**2*a1 + w*A2)/3
print('u^3+v^3+q:', sp.simplify(red(U**3 + V**3 + qq)))
print('u v + p/3:', sp.simplify(red(U*V + pp/3)))
print('a0 - (u+v):', sp.simplify(red(a0 - (U + V))))
print('a1 - (w^2 u + w v):', sp.simplify(red(a1 - (w**2*U + w*V))))
print('a2 - (w u + w^2 v):', sp.simplify(red(A2 - (w*U + w**2*V))))
# negative control: the other assignment a1 = w u + w^2 v fails
print('control a1 - (w u + w^2 v) (nonzero expected):', sp.factor(red(a1 - (w*U + w**2*V))))

# Ferrari, a3 = -(a0+a1+a2)
A3 = -(a0 + a1 + a2)
al = [a0, a1, a2, A3]
fq = sp.expand(sp.prod([X - t for t in al]))
B = fq.coeff(X, 2); Cc = fq.coeff(X, 1); D = fq.coeff(X, 0)
print('cubic coefficient of the depressed quartic:', fq.coeff(X, 3))
for i in range(4):
    lhs = sp.expand(sp.prod([X - (al[i] + al[j])**2 for j in range(4) if j != i]))
    rhs = sp.expand(X**3 + 2*B*X**2 + (B**2 - 4*D)*X - Cc**2)
    pr = sp.expand(sp.prod([al[i] + al[j] for j in range(4) if j != i]))
    sm = sp.expand(sum([al[i] + al[j] for j in range(4) if j != i]))
    print('i =', i, 'ferrari_prod_X_sub_C_sq:', sp.expand(lhs - rhs), ' ferrari_prod + c:', sp.expand(pr + Cc),
          ' ferrari_sum - 2 a_i:', sp.expand(sm - 2*al[i]))

# Ferrari cubic = resolventCubic(p,q,r) composed with X + p  (Tau Ceti: X^3 - pX^2 - 4rX + 4pr - q^2)
r = sp.symbols('r')
R = lambda t: t**3 - p*t**2 - 4*r*t + 4*p*r - q**2
print('ferrari cubic - R(X+p):', sp.expand(R(X + p) - (X**3 + 2*p*X**2 + (p**2 - 4*r)*X - q**2)))

# ferrari_factorization (Stewart (1.11)-(1.12)): w0^2 = 2u, 8u^3 + 8pu^2 + (2p^2 - 8r)u - q^2 = 0
w0, uu = sp.symbols('w0 uu')
f1 = X**2 + p/2 + uu - w0*X + q/(2*w0)
f2 = X**2 + p/2 + uu + w0*X - q/(2*w0)
diff = sp.expand(f1*f2 - (X**4 + p*X**2 + q*X + r))
diff = sp.expand(diff.subs(w0**2, 2*uu))
num = sp.together(diff)
print('ferrari_factorization residue numerator:', sp.factor(sp.numer(num)))
# residue vanishes exactly when the resolvent equation holds:
print("   diff - (8u^3+8pu^2+(2p^2-8r)u-q^2)/(8u) (zero expected):", sp.simplify(diff - (8*uu**3 + 8*p*uu**2 + (2*p**2 - 8*r)*uu - q**2)/(8*uu)))
