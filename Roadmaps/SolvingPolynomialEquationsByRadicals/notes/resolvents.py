# Lagrange resolvents in E = Q(i)(beta), beta^4 = 2, over F = Q(i): sigma(beta) = i beta generates
# Gal(E/F), cyclic of order n = 4. Elements of E are coefficient vectors in the basis 1, beta, beta^2, beta^3.
import sympy as sp
I = sp.I
n = 4
def mul(x, y):
    z = [0]*7
    for a in range(4):
        for b in range(4):
            z[a+b] += x[a]*y[b]
    # beta^4 = 2
    return [sp.expand(z[k] + 2*(z[k+4] if k+4 < 7 else 0)) for k in range(4)]
def sigma(x, k=1):
    return [sp.expand(x[j]*I**(j*k)) for j in range(4)]
def add(x, y): return [sp.expand(a+b) for a, b in zip(x, y)]
def smul(c, x): return [sp.expand(c*a) for a in x]
def res(eta, y):
    r = [0]*4
    for k in range(n):
        r = add(r, smul(eta**k, sigma(y, k)))
    return r
def power(x, e):
    r = [1, 0, 0, 0]
    for _ in range(e): r = mul(r, x)
    return r
y = [sp.Rational(3), sp.Rational(-1), 2 + I, sp.Rational(5, 7)]
mu = [1, I, -1, -I]
for eta in mu:
    r = res(eta, y)
    lhs = smul(eta, sigma(r))
    print('eta =', eta, ' eta*sigma(r) - r =', add(lhs, smul(-1, r)),
          ' r^4 in F (higher coords zero):', power(r, 4)[1:] == [0, 0, 0],
          ' (1,y) in F:', res(1, y)[1:] == [0, 0, 0] if eta == 1 else '')
    print('   r * res(eta^-1) in F:', mul(r, res(1/eta, y))[1:] == [0, 0, 0])
for rr in range(4):
    s = [0]*4
    for eta in mu:
        s = add(s, smul(sp.expand(eta**(-rr)), res(eta, y)))
    print('r =', rr, ' sum eta^-r (eta,y) - 4 sigma^r y =', add(s, smul(-4, sigma(y, rr))))
# negative control: y = 1 has vanishing resolvent for eta != 1 (so not every y gives a generator)
print('control (i, 1) =', res(I, [1, 0, 0, 0]))
# the resolvent (i, beta) is nonzero and generates: (i,beta) = 4 beta? compute
print('(i, beta) =', res(I, [0, 1, 0, 0]), ' (-i, beta) =', res(-I, [0, 1, 0, 0]), ' (i, beta^3) =', res(I, [0, 0, 0, 1]))
