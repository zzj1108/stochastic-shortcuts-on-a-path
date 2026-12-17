"""Independent coefficient audit for Paper XXVIII. Requires SymPy 1.14.
Uses the distance objective directly. No Lean output is read here.
"""
import sympy as s

r = s.sqrt(2)
tau = 2-r
d, m = 1+tau/2, 1-3*tau/2
H = s.Matrix([[3*d,-m,-m,-m], [-m,d,0,0], [-m,0,d,0], [-m,0,0,d]])
assert s.simplify(H.det()) != 0
inv = H.inv().applyfunc(s.radsimp)
A, B = (1-tau)/2, (1+tau)/2
a, x, y, z = ([t] for t in (A,B,B,B))
V = (11*r-12)/7
lam = (9852-9276*r)/2058
mu = s.Rational(1417292,50421)-518849*r/33614
nu = (-238712377+125267168*r)/2470629
C = [(1732-1261*r)/294,(8787*r-11920)/2058,(13233*r-18748)/2058,(3957*r-8896)/2058]
D = [s.Rational(1496,1029)-1387*r/2058,-s.Rational(1358128,50421)+304935*r/16807,
     s.Rational(6610,7203)-6435*r/4802,s.Rational(487854,16807)-281947*r/16807]

def square(u, n):
    """Coefficient of degree n in u(p)^2."""
    return sum(u[k]*u[n-k] for k in range(n+1))

def partial(l, v, n, left):
    """Differentiate T(l)+G(v-l)+T(1-v)-1/3 and extract one coefficient."""
    if n < 0:
        return 0
    gap = [t-b for b,t in zip(l,v)]
    g = gap[n]-3*square(gap,n)/4
    if left:
        return 2*l[n]-2*square(l,n)-g
    return g-2*v[n]+2*square(v,n)

def gradient(n):
    def term(l, v, left=True, k=0, q=0):
        # Multiply by p^k (1-p)^q before extracting the coefficient.
        return sum((-1)**j*s.binomial(q,j)*partial(l,v,n-k-j,left) for j in range(q+1))
    return s.Matrix([
        term(a,x)+term(a,y,q=1)+term(a,z,q=2),
        term(a,x,False)+term(x,y,k=1)+term(x,z,k=1,q=1),
        term(a,y,False,q=1)+term(x,y,False,1)+term(y,z,k=1),
        term(a,z,False,q=2)+term(x,z,False,1,1)+term(y,z,False,1)
    ]).applyfunc(s.expand)

assert gradient(0).is_zero_matrix
expected = [V,lam,mu,nu]
print("Exact coefficient audit from the ordered cost")
for n in range(1,5):
    for pos in (a,x,y,z):
        pos.append(s.S.Zero)
    sol = (-inv*gradient(n)).applyfunc(s.expand)
    for pos,val in zip((a,x,y,z),sol):
        pos[n] = val
    assert gradient(n).is_zero_matrix
    if n <= 3:
        coords = [[0,-V,0,V],C,D][n-1]
        assert all(s.expand(i-j)==0 for i,j in zip(sol,coords))
    gap = s.expand(z[n]-y[n])
    assert s.expand(gap-expected[n-1])==0
    print("order",n,"gap =",gap,"~",s.N(gap,15))
assert s.simplify(nu+25)>0 and s.simplify(nu+24)<0
print("All coefficients agree. The all-orders theorem and optimizer limits are proved in Lean.")
