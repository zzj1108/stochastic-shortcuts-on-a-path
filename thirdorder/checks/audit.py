"""Check the gap coefficient from the ordered distance integral with SymPy."""
import sympy as S
p,a,x,y,z,b0,b1,b2,b3 = S.symbols('p a x y z b0 b1 b2 b3')
r=S.sqrt(2)
tau=2-r
A=(1-tau)/2
B=(1+tau)/2
V=(11*r-12)/7
ca=(1732-1261*r)/294
cx=(8787*r-11920)/2058
cy=(13233*r-18748)/2058
cz=(3957*r-8896)/2058
mu=S.Rational(1417292,50421)-518849*r/33614
T=lambda d:d**2-2*d**3/3
G=lambda d:d**2/2-d**3/4
F=lambda a,b:T(a)+G(b-a)+T(1-b)-S.Rational(1,3)
q=1-p
cost=F(a,x)+q*F(a,y)+q*q*F(a,z)+p*(F(x,y)+q*F(x,z)+F(y,z))
value={a:A+ca*p**2+b0*p**3,x:B-V*p+cx*p**2+b1*p**3,
       y:B+cy*p**2+b2*p**3,z:B+V*p+cz*p**2+b3*p**3}
gradient=S.diff(cost,z)-S.diff(cost,y)
e=S.Poly(S.expand(gradient.subs(value)),p)
for k in range(3):
    assert S.simplify(e.nth(k))==0
assert S.simplify(e.nth(3)-(1+tau/2)*(b3-b2-mu))==0
print('Orders 0, 1, 2 of the gradient difference vanish.')
print('Order 3 is exactly (1 + tau/2) * (b3 - b2 - mu).')
print('V =',S.N(V,15), 'lambda =',S.N(cz-cy,15),'mu =',S.N(mu,15))
print('The existence of the gap limit is proved in Lean without assuming third-order endpoint series.')
