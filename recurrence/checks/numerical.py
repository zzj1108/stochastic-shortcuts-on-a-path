"""Numerical illustration only. Requires mpmath 1.3.
This calculation tests the ordered critical branch. Global optimality is a separate theorem.
"""
import mpmath as M
M.mp.dps=105
R=M.sqrt(2)
v=(11*R-12)/7
l=(9852-9276*R)/2058
mu=M.mpf(1417292)/50421-518849*R/33614
nu=(-238712377+125267168*R)/2470629
T=lambda d: d*d-2*d**3/3
G=lambda d: d*d/2-d**3/4
F=lambda l,r:T(l)+G(r-l)+T(1-r)-M.mpf(1)/3
A=(R-1)/2
B=1-A
print("n, scaled gap residual at p = 10^(-n), difference from nu")
for n in [2,3,4,5,6,7,8,10,12,14]:
 p=M.mpf(10)**(-n)
 q=1-p
 def f(a,x,y,z):return F(a,x)+q*F(a,y)+q*q*F(a,z)+p*(F(x,y)+q*F(x,z)+F(y,z))
 def gr(a,x,y,z):return tuple(M.diff(f,(a,x,y,z),tuple(int(i==j) for j in range(4))) for i in range(4))
 ab=M.findroot(gr,(A,B-p*v,B,B+p*v),tol=M.mpf('1e-90'))
 a,x,y,z=ab
 assert 0<a<x<y<z<1 and z-y<y-x<x-a
 g=z-y
 est=(g-v*p-l*p**2-mu*p**3)/p**4
 print(n,M.nstr(est,20),M.nstr(est-nu,8),flush=True)
assert abs(est-nu)<M.mpf('2e-12')

# Fixed-Hessian steps for the final probability in the loop would be
# dominated by rounding after only a few iterations. Use p = 10^(-3).
p=M.mpf('0.001')
q=1-p
D=1+(2-R)/2
m=1-3*(2-R)/2
H=M.matrix([[3*D,-m,-m,-m],[-m,D,0,0],[-m,0,D,0],[-m,0,0,D]])
pos=M.matrix([A,B-p*v,B,B+p*v])
sol=M.findroot(gr,tuple(pos),tol=M.mpf('1e-90'))
print("n, maximum endpoint error, spacing error at p = 0.001")
for j in range(9):
    error=max(abs(u-w) for u,w in zip(pos,sol))
    delta=abs(pos[3]-pos[2]-sol[3]+sol[2])
    print(j,M.nstr(error,10),M.nstr(delta,10))
    pos=pos-M.lu_solve(H,M.matrix(gr(*pos)))
assert error<M.mpf('1e-21')
