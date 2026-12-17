"""Check both attaining families from the eight exact distance integrals.
Requires SymPy. This computation does not call Lean or fit numerical data.
"""
from itertools import product
import sympy as S

p, t = S.symbols('p t', real=True)
tau = 2-S.sqrt(2)
a = (1-tau)/2
b = (1+tau)/2
V = (11*S.sqrt(2)-12)/7
C = (148-103*S.sqrt(2))/28
L = lambda x:x**2-2*x**3/3
G = lambda x:x**2/2-x**3/4

def state(leaves):
    # In increasing order, with zero inner gaps allowed.
    if not leaves:
        return S.Rational(1,3)
    sites = [a]+leaves
    return L(a)+L(1-sites[-1])+sum(G(y-x) for x,y in zip(sites,sites[1:]))

def energy(offsets):
    ans = 0
    for mask in product((0,1),repeat=3):
        k = sum(mask)
        ans += p**k*(1-p)**(3-k)*state([b+p*V*x for x,on in zip(offsets,mask) if on])
    return S.Poly(S.expand(ans),p)

base = energy([0,0,0])
h = S.Rational(1,2)
short = energy([-h,-h,1])-base
long = energy([-1,h,h])-base
Cs = V**2*(111-23*S.sqrt(2))/28
Cl = V**2*(15+23*S.sqrt(2))/28
for name,poly,expect in [('short',short,Cs),('long',long,Cl)]:
    assert all(S.simplify(poly.nth(k)) == 0 for k in range(3))
    assert S.simplify(poly.nth(3)+3*C)==0
    assert S.simplify(poly.nth(4)-expect)==0
    print(name, 'cubic =', S.factor(poly.nth(3)), 'quartic =', S.factor(poly.nth(4)), S.N(expect,15))
print('threshold =',S.factor(Cs-Cl),S.N(Cs-Cl,15))
print('p, exact trial difference (short - long) / p^4')
for n in range(1,7):
    prob=S.Rational(1,10**n)
    print(prob,S.N((short-long).eval(prob)/prob**4,14))
print('Trial coefficients agree. Optimality and robustness are proved in Lean.')
