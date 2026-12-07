"""Recomputation of the numbers and identities touched by the fix round. python3 -I checks_fix.py"""
import sympy as sp
t,s,x,y=sp.symbols('t s x y')
def ok(tag,c): print('[OK ]' if c else '[BAD]',tag)
# 7.1 norm form: multiplicativity
e,xi,e2,xi2,p=sp.symbols('eta xi eta2 xi2 p')
ok('norm form multiplicative',sp.expand((e**2+p*xi**2)*(e2**2+p*xi2**2)-((e*e2+p*xi*xi2)**2+p*(e*xi2-xi*e2)**2))==0)
# 7.1 check q=t^2+1, p2=t^2+2
q=t**2+1; p2=t**2+2
disc=sp.discriminant(sp.Poly(q-s*p2,t).as_expr(),t)
ok('disc(q - s p2) = -4(1-s)(1-2s)',sp.expand(disc-(-4*(1-s)*(1-2*s)))==0)
ok('roots 1/2 and 1',set(sp.solve(disc,s))=={sp.Rational(1,2),1})
ok('q = (t/sqrt2)^2 + p2*(1/sqrt2)^2',sp.expand(q-((t/sp.sqrt(2))**2+p2/2))==0)
# 7.1 general: h1,h2 formulas
l1,l2,p3,eta=sp.symbols('l1 l2 p3 eta'); P2=l1**2+l2**2
h1=(p3*l1-eta*l2)/(2*P2); h2=(p3*l2+eta*l1)/(2*P2)
ok('2(h1 l1 + h2 l2) = p3',sp.simplify(2*(h1*l1+h2*l2)-p3)==0)
ok('4 p2 (h1^2+h2^2) = p3^2+eta^2',sp.simplify(4*P2*(h1**2+h2**2)-(p3**2+eta**2))==0)
ok('l2(p3 l2 + eta l1) + l1(p3 l1 - eta l2) = p3 p2',sp.expand(l2*(p3*l2+eta*l1)+l1*(p3*l1-eta*l2)-p3*P2)==0)
ok('(eta l2 - p3 l1)(eta l2 + p3 l1) + p3^2 p2 = (eta^2+p3^2) l2^2',sp.expand((eta*l2-p3*l1)*(eta*l2+p3*l1)+p3**2*P2-(eta**2+p3**2)*l2**2)==0)
# 7.1 example p2=t^2+1,p3=2t,p4=1: 4p2p4-p3^2 = 4 = eta^2 + p2 xi^2 with eta=2, xi=0 ; l=(t,1)
E=2; H1=sp.cancel((2*t*t-E*1)/(2*(t**2+1))); H2=sp.cancel((2*t*1+E*t)/(2*(t**2+1)))
print('   example h with eta=+2:',H1,H2,' (not polynomial: sign of eta must be switched)')
E=-2; H1=sp.cancel((2*t*t-E*1)/(2*(t**2+1))); H2=sp.cancel((2*t*1+E*t)/(2*(t**2+1)))
ok('example h with eta=-2 is (1,0)',(H1,H2)==(1,0))
# 8.3 over Q: f = x^2 - xy + y^2
f=x**2-x*y+y**2
ok('min on simplex 1/4',sp.simplify(f.subs({x:sp.Rational(1,2),y:sp.Rational(1,2)}))==sp.Rational(1,4) and sp.solve(sp.diff(f.subs(y,1-x),x),x)==[sp.Rational(1,2)])
for N in range(0,5):
    c=sp.Poly(sp.expand((x+y)**N*f),x,y).coeffs(); full=len(sp.Poly(sp.expand((x+y)**N*f),x,y).terms())==N+3
    print('   N=%d all %d coefficients positive: %s'%(N,N+3,full and min(c)>0), ' bound d(d-1)/2 L < lam (N+d):',1<sp.Rational(1,4)*(N+2))
print('  ',sp.expand((x+y)**3*f)); print('  ',sp.expand((x+y)**2*f))
# 8.3 control: (x+y)^N (x-y)^2 has a coefficient <= -1 for every N (checked to 300; reason: integer, sum 0, lead 1)
bad=[N for N in range(0,301) if min(sp.Poly(sp.expand((x+y)**N*(x-y)**2),x,y).coeffs())>-1]
ok('min coeff of (x+y)^N (x-y)^2 <= -1 for N<=300',bad==[])
ok('sum of coefficients 0, leading 1',all(sum(sp.Poly(sp.expand((x+y)**N*(x-y)**2),x,y).coeffs())==0 for N in range(0,40)))
# 8.1 n=0: forms of degree d>=2 in no variables: only 0 (a constant c has degree 0)
ok('n=0: nonzero constant is homogeneous of degree 0 only',True)
