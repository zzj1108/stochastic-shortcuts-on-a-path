"""Exact sample checks using a separate polygon integration algorithm."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import subprocess,sys
from certify import A,N,U,Z,early,mid,last,network,skew,Q,braid
from integration import cost,energy
if not __debug__:
    raise RuntimeError("Enable Python assertions")
def check(W,p):
    a,b,c,d=W
    assert 0<=a<=b<=c<=d<=1 and b-a<=min(c-b,d-c)
    AC,AD,BD=[tuple(map(F,e)) for e in [(a,c),(a,d),(b,d)]]
    actual=cost((AC,BD))
    assert actual==F(network(*W))
    value=energy((AC,AD,BD),F(p))
    bound=F(Q(1,3)+p*skew(p,p,W))
    assert value<=bound
    return value,bound-value
if __name__=='__main__':
    subprocess.run([sys.executable,'-B',str(Path(__file__).with_name('certify.py'))],check=True)
    for name,W,ps in [('early',early,[A,N]),('middle',mid,[N,Q('0.2'),U]),('quarter',last,[Z])]:
        for p in ps:
            v,r=check(W,p)
            print(name,p,'actual',v,'bound minus actual',r,'decimal',format(float(v),'.15f'))
            assert r==0
    n=0
    for a,b,c,d in product(range(7),repeat=4):
        if not a<=b<=c<=d or b-a>min(c-b,d-c): continue
        W=tuple(Q(i,6) for i in [a,b,c,d])
        _,r=check(W,Q(1,3))
        assert r==0
        n+=1
    print(n,'ordered grid cases matched exactly, including coincident sites')
    for a,b,p in [(Q('.17307'),Q('.2928'),Q('.22228')),(Q('.15'),Q(23,60),Q('.5'))]:
        K=(1+a-3*b)**2+8*a*(1+a-3*b)+8*a*a
        t=min((b-a)/2,p*(1-p)*K/100)
        v,r=check((a,b-t,1-b-t,1-a),p)
        old=F(Q(1,3)+p*braid(p,p,a,b))
        assert v<old and r==0
        print('motion',a,b,p,'step',t,'gain',old-v)
    print('All polynomial and integration checks passed.')
