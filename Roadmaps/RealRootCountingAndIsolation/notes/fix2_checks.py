# checks for the second fix round: det of the Horner matrix, entries of Hermite's matrix,
# Proposition 9.20 for general r (Bez(f, r) = H S H), Bernstein examples
import random
from sympy import symbols, Poly, Rational, Matrix, series, div, rem, roots, expand, binomial, simplify, cancel, QQ, zeros, O
x,y=symbols('x y')
random.seed(7)
def rpoly(d,lead=True):
    c=[random.randint(-3,3) for _ in range(d)]+[random.choice([-3,-2,-1,1,2,3])]
    return Poly(sum(ci*x**i for i,ci in enumerate(c)),x,domain=QQ)
def horner(f):
    n=f.degree(); c=f.all_coeffs()[::-1]
    co=lambda k: c[k] if k<len(c) else 0
    return Matrix(n,n,lambda i,a: co(i+a+1))
def bez(f,g,n):
    X,Y=symbols('X Y')
    e=cancel((f.as_expr().subs(x,X)*g.as_expr().subs(x,Y)-f.as_expr().subs(x,Y)*g.as_expr().subs(x,X))/(X-Y))
    P=Poly(e,X,Y)
    return Matrix(n,n,lambda i,j: P.coeff_monomial(X**i*Y**j))
def tracemat(f,g):
    # Her(f,g) by traces on Q[x]/(f) in the monomial basis
    n=f.degree()
    def tr(h):
        t=0
        for i in range(n):
            r=rem(Poly(h.as_expr()*x**i,x,domain=QQ),f)
            t+=r.coeff_monomial(x**i)
        return t
    return Matrix(n,n,lambda j,k: tr(Poly(g.as_expr()*x**(j+k),x,domain=QQ)))
def laurent(r,f,m):
    # s_0..s_{m-1}: r/f = sum s_k x^{-k-1}, deg r < deg f
    n=f.degree(); s=[]; num=r
    for k in range(m):
        num=Poly(num.as_expr()*x,x,domain=QQ)
        q,num=div(num,f)
        s.append(q.as_expr())
    return s
bad=0
for t in range(60):
    n=random.randint(1,5); f=rpoly(n)
    H=horner(f)
    assert H.det()==(-1)**(n*(n-1)//2)*f.LC()**n
    r=Poly(sum(random.randint(-3,3)*x**i for i in range(n)),x,domain=QQ)
    s=laurent(r,f,2*n)
    S=Matrix(n,n,lambda i,j: s[i+j])
    assert bez(f,r,n)==H*S*H, (f,r)
    g=rpoly(random.randint(0,4))
    Her=tracemat(f,g)
    r2=rem(Poly(f.diff(x).as_expr()*g.as_expr(),x,domain=QQ),f)
    s2=laurent(r2,f,2*n)
    assert Matrix(n,n,lambda i,j: s2[i+j])==Her
    assert bez(f,r2,n)==H*Her*H
print('det H, Bez(f,r)=HSH, S=Her for r=f\'g%f: 60 random cases ok')
# entries as power sums, with multiple roots and nonmonic f
for f,g in [(Poly(2*(x-1)**2*(x+3),x,domain=QQ),Poly(x**2+1,x,domain=QQ)),
            (Poly(3*x**3*(x-2),x,domain=QQ),Poly(x-5,x,domain=QQ)),
            (Poly(2*x**2-3*x+1,x,domain=QQ),Poly(x**2+1,x,domain=QQ))]:
    Her=tracemat(f,g); n=f.degree(); rt=roots(f)
    P=Matrix(n,n,lambda j,k: sum(m*g.eval(a)*a**(j+k) for a,m in rt.items()))
    assert Her==P,(f,g)
print('entries as power sums: ok;', tracemat(Poly(2*x**2-3*x+1,x,domain=QQ),Poly(x**2+1,x,domain=QQ)).tolist())
# Horner matrix of x^4
print('det hornerMatrix(x^4) =',horner(Poly(x**4,x,domain=QQ)).det())
# Bernstein examples
B=lambda n,a,b,i: Rational(binomial(n,i))/(b-a)**n*(x-a)**i*(b-x)**(n-i)
assert expand(B(1,1,3,0)-(3-x)/2)==0
assert expand(0*B(2,0,1,0)+Rational(1,2)*B(2,0,1,1)+B(2,0,1,2)-x)==0
print('Bernstein examples ok')
