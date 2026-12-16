"""Rational generation and audit for Paper XV. Pass --write to regenerate Lean modules."""
from basis import *
def network(a,b,c,d):
    L,M,R=b-a,c-b,d-c
    gaps=[L,M,R]
    w=1-d
    return (a**3+w**3)/3+a*w*(a+w+2*L)+sum(x**3/3-(x-L)**3/12+
        (a*a+w*w)*x+(a+w)*(x*x/2+x*L-L*L/2) for x in gaps)+sum(
        x*y*(x+y)/2+x*y*L-(x+y)*L*L/2+L**3/3 for x,y in combinations(gaps,2))
def skew(u,v,W):
    a,b,c,d=W
    S=part(a,c)+part(a,d)+part(b,d)
    T=network(*W)-Q(1,3)+part(a,c)+part(c,d)+part(a,b)+part(b,d)
    V=part(a,b)+part(b,c)+part(c,d)
    return (1-u)*(1-v)*S+((u+v)/2-u*v)*T+u*v*V
A=Q('.163550351077')
N=Q('.18')
Z=Q('0.25')
early=tuple(Q(i,10**11) for i in (18637731904,25151382108,71519154090,82293328009))
mid=short(182757,260376,704134,826207)
last=short(174771,281289,681191,832689)
names={A:'edge15',N:'(9/50)',U:'highCut',Z:'(1/4)'}
ref={early:'early15',mid:'mid15',last:'last15'}
specs=[
 ('StartHub',A,A,early,tuple(Q(i,10**11) for i in (20361268074,71295885059,78991621273,84749069443)),Q(0)),
 ('BridgeHub',A,N,early,short(203283,708979,789526,849235),Q(0)),
 ('TurnHub',N,N,early,short(202942,705034,789110,850900),Q(0)),
 ('LeftHub',N,N,mid,short(202942,705034,789110,850900),Q(1,20000)),
 ('InsideHub',N,U,mid,short(201991,694731,787900,854957),Q(1,20000)),
 ('RightHub',U,U,mid,short(200975,684668,786523,858561),Q(1,20000)),
 ('NewQuarterHub',Z,Z,last,short(199495,671316,784413,862836),Q(153,250000)),
 ('LeftWide',N,N,mid,short(178446,276767),Q(1,20000)),
 ('InsideWide',N,U,mid,short(175672,284958),Q(1,20000)),
 ('RightWide',U,U,mid,short(173073,292804),Q(1,20000)),
 ('NewQuarterWide',Z,Z,last,short(169827,302852),Q(17,50000))]
def make(spec):
    name,u,v,W,C,E=spec
    isH=name.endswith('Hub')
    P,S=names[u],names[v]
    T=ref[W]
    cut=skew(u,v,W)+E
    assert cut.is_Rational and cut<0
    assert W[0]<W[1]<W[2]<W[3]
    assert W[1]-W[0]<min(W[2]-W[1],W[3]-W[2])
    if isH: assert cut<braid(u,v,Q(3,20),Q(23,60))
    E=f'({E})'
    h=f'{T} {P} {S} {E}'
    unfold=','.join([T]+[n for n in dict.fromkeys((P,S)) if n[0]!='('])
    code=f"""import Trials
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section

private theorem amount{name} : {T}.cost {P} {S}+{E} = {cut} := by
  norm_num [{unfold},Trial15.cost,skewC,shortT,thetaCost,selfCost,crossCost,flange,outerPair,
    tent,lineS,lineU,part,gain]

theorem check{name} : {'outer15' if isH else 'wide15'} {h} := by
"""
    if isH:
        code+=f'''  rintro a x y z ⟨ha,hx,hy,hz,ht⟩
  rw [amount{name}]
  rcases le_total x (1/2) with side|side
'''
    else: code+=f'''  rintro a b ⟨ha,hb,hc⟩
  rw [amount{name}]
'''
    for side in range(2 if isH else 1):
        res,terms=hub_cert(u,v,C,side,cut) if isH else braid_cert(u,v,C,cut)
        print(name,side,len(terms),f'{float(res):.9e}',flush=True)
        prefix='    ' if isH else '  '
        for i,(w,h1,t) in enumerate(terms):
            assert w>0
            proof=f'sq_nonneg ({t})'
            if h1!=1:
                proof=f'mul_nonneg (show 0≤{h1} by linarith) ({proof})'
            code+=('  · ' if isH and i==0 else prefix)+f'have s{i}:={proof}\n'
        code+=prefix+'simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,\n'+prefix+'  lineS,lineU,pairSum,charge,part,gain]\n'
        code+=prefix+'linarith only ['+','.join('s'+str(i) for i in range(len(terms)))+']\n'
    if isH:
        code+=f'''
theorem companion{name} : inner15 {h} := by
  unfold inner15
  rw [amount{name}]
  norm_num [edge15,highCut,treeC,lineS,lineT,lineU,part,gain,charge,gap3]
#print axioms companion{name}
'''
    code+=f'#print axioms check{name}\nend\nend LimitPath\n'
    return code
if __name__=='__main__':
    for spec in specs:
        src=make(spec)
        path=root/(spec[0]+'.lean')
        if '--write' in sys.argv: path.write_text(src,encoding='utf-8')
        else: assert path.read_text(encoding='utf-8')==src
