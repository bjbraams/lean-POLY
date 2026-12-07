from sympy import symbols, expand
x,y,z=symbols('x y z')
g1=2*x**2+y; g2=3*y**2+z; p=5*x*y+z
a,b,c=2,5,3
# Mathlib: S(f,g)=lc(g) x^(lcm-deg f) f - lc(f) x^(lcm-deg g) g ; grlex leading monomials x^2, y^2, xy
S12=expand(c*y**2*g1-a*x**2*g2); S1p=expand(b*y*g1-a*x*p); Sp2=expand(c*y*p-b*x*g2)
print(S12,'|',S1p,'|',Sp2)
print(expand(b*S12), expand(c*y*S1p+a*x*Sp2), expand(b*S12-(c*y*S1p+a*x*Sp2))==0)
