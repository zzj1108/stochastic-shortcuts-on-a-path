"""Exact finite envelope check over Z[sqrt(2)]. Run with Python 3.9+.
x2 represents twice the folded phase. Each row is tested at both ends
and at both probability parameters (0 and the proposed first crossing).
The analytic reduction to the box is in the accompanying research note.
"""
from itertools import combinations

def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def mul(x,y):return (x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def scale(n,x):return (n*x[0],n*x[1])
def sign(x):
    a,b=x
    if a==0:return (b>0)-(b<0)
    if b==0 or a*b>0:return (a>0)-(a<0)
    return (1 if a>0 else -1)*(1 if a*a>2*b*b else -1)
def check(q):
    if not q:raise ArithmeticError('certificate rejected')

# (size parity, left and right endpoints of 2x, initial pair, rival,
#  intercept and slope of the proposed F as a function of x)
q=(0,0); e=(1,1); f=(1,-1); r=(2,0); m=(-1,-1); t=(0,-2); u=(2,2)
QE=(q,e); EE=(e,f); ME=(m,e); TE=(t,e); QR=(q,r); TU=(t,u)
zero=(0,0); two=(2,0)
g=(2,-1); c=(-2,2); v=(7,-4); h=(4,-2); j=(-4,4)
rows=[
 (0,zero,g,QE,ME,(0,1),(2,1)),
 (0,g,c,QE,EE,(4,3),(-10,-7)),
 (0,c,v,EE,ME,zero,(4,3)),
 (0,v,two,EE,(m,u),(6,-1),(0,1)),
 (1,zero,h,QE,TE,(2,2),zero),
 (1,h,j,QR,QE,(-6,-4),(10,7)),
 (1,j,two,QR,TU,(2,2),zero)]
points=[(a,b) for a in range(-9,10) for b in range(-9,10) if (a-b)%2==0]
pairs=list(combinations(points,2))
def U(pair,parity,x2):
    # Common term 2*x^2 omitted.
    (a,b),(k,l)=pair
    cost=(a*a+k*k+(a%2==parity)+(k%2==parity),0)
    return sub(add(cost,scale(b*b+l*l,(-2,2))),scale(a+k,x2))
def G(pair):
    (a,b),(k,l)=pair
    return (abs(a-k),abs(b-l)+max(0,min(abs(a-k),abs(b-l))-2))
def canon(p):
    return min(tuple(sorted(p)),tuple(sorted((a,-b) for a,b in p)))
def main():
    comparisons=0
    for parity,xl,xr,A,B,I,S in rows:
        check(A[0]!=A[1] and B[0]!=B[1] and all(z in points for z in A+B))
        check(sign(sub(G(B),G(A)))>0 and sign(sub(xr,xl))>0)
        common=set(pairs)
        for x2 in (xl,xr):
            # 2*lambda = (3*sqrt(2)-4) * (2*F)
            lam2=mul((-4,3),add(scale(2,I),mul(S,x2)))
            check(sign(lam2)>=0 and sign(sub((4,0),lam2))>0)
            ua=U(A,parity,x2)
            def margin(P):
                return sub(scale(2,sub(U(P,parity,x2),ua)),mul(lam2,sub(G(P),G(A))))
            check(margin(B)==zero)
            ties=[]
            for P in pairs:
                d=sign(sub(U(P,parity,x2),ua))
                check(d>=0 and sign(margin(P))>=0)
                if not d: ties.append(P)
                comparisons+=2
            common.intersection_update(ties)
            if (parity,x2)==(0,c): allowed={canon(QE),canon(EE)}
            elif (parity,x2)==(1,h): allowed={canon(QE),canon(QR)}
            else: allowed={canon(A)}
            if x2==zero:
                allowed.add(canon((q,m)))
            check({canon(P) for P in ties}==allowed)
        check({canon(P) for P in common}=={canon(A)})
        print('PASS', 'odd n' if parity else 'even n', xl, xr, 'F =', I, '+', S, '* x')
    print(len(points),'points,',len(pairs),'pairs,',comparisons,'exact weak inequalities')
if __name__=='__main__':main()
