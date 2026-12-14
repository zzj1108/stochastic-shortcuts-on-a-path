"""Regenerate polynomial certificates in memory, then audit costs by exact integration."""
from fractions import Fraction as Fr
from pathlib import Path
import subprocess,sys
from integration import cost,energy
from certify import Q,braid,hub,H0,B0,B1,B2,L,U

if sys.flags.optimize:
    raise RuntimeError('Run with assertions enabled')
for name in ['certify','small','convex','boundary']:
    print('Checking',name,flush=True)
    subprocess.run([sys.executable,'-B',str(Path(__file__).with_name(name+'.py'))],check=True)

def verify(name,layout,p,form):
    layout=tuple((Fr(l),Fr(r)) for l,r in layout)
    actual=energy(layout,Fr(p))
    assert actual==Fr(Q(1,3)+p*form), (actual,p,form)
    print(name,'p =',p,'energy =',actual,'approx.',format(float(actual),'.14f'))
    return actual

for p in [L,U]:
    A,X,Y,Z=H0
    verify('H0',[(A,X),(A,Y),(A,Z)],p,hub(p,p,H0))
for name,(A,B),ps in [
    ('B0',B0,[L,U]),('B1',B1,[Q(27,100),Q(19,50)]),('B2',B2,[Q(1,4)]),
    ('vertex',(Q(0),Q(0)),[Q(1,3)]),('collapsed',(Q(1,2),Q(1,2)),[Q(1,2)]),
    ('boundary',(Q(3,20),Q(23,60)),[Q(1,2)]),('strict',(Q(1,8),Q(1,4)),[Q(1,5),Q(1)])]:
    C,D=1-B,1-A
    for p in ps:
        verify(name,[(A,C),(A,D),(B,D)],p,braid(p,p,A,B))
    m=(A+C)/2
    l=(C-A)/2
    cap=(m-l)*(2*m*l-l*l)+m*l*l-l**3/3
    direct=cost(((Fr(A),Fr(C)),(Fr(B),Fr(D))))
    old=cost(((Fr(A),Fr(C)),))+cost(((Fr(B),Fr(D)),))-Fr(1,3)+Fr(2*cap)
    assert old-direct==Fr((1+A-3*B)**3/12)
print('All rational comparisons, folded corrections and independent integrations agree.')
