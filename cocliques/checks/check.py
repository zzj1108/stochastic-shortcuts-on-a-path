"""Exact arithmetic and frequency enumeration for degree 57 at sizes 399 and 401.

The program checks necessary constraints. It does not construct a graph.
"""
from collections import Counter

N=3250
K=57
S=399
OUT=N-S
D1=65
D2=121

def profiles():
    # b is in [0,57], so d=8-b is in [-49,8]. A value with d(d-1)>56
    # cannot occur. Once all d except 0 and 1 are chosen, the first
    # moment and number of outside vertices force their multiplicities.
    values=[d for d in range(8,-50,-1) if 0<d*(d-1)<=D2-D1]
    def rec(i,R,total,count,bag):
        if i==len(values):
            if R:
                return
            ones=D1-total
            zeros=OUT-count-ones
            if ones<0 or zeros<0:
                return
            yield {0:zeros,1:ones,**bag}
            return
        d=values[i]
        for j in range(R//(d*(d-1))+1):
            yield from rec(i+1,R-j*d*(d-1),total+j*d,count+j,
                           bag if not j else {**bag,d:j})
    yield from rec(0,D2-D1,0,0,{})

def check():
    for s in range(N+1):
        d1=8*(N-s)-K*s
        d2=64*(N-s)-16*K*s+s*(s+K-1)
        assert d1==65*(400-s)
        assert d2==(400-s)*(520-s)
        assert (50*K*s<=s*(N-s))==(s<=400)
    # Every integer negative mass at a vertex in the available range.
    for a in range(1,50):
        for m in range(29):
            if m<7*a-1 or m+a>28:
                continue
            assert 1<=a<=4
            assert a+(7-a)*m>28
    print('Degree-57 arithmetic checked at all 3251 sizes and all negative-mass cases.')
    stages=Counter()
    survivor=None
    for f in profiles():
        assert sum(f.values())==OUT
        assert sum(j*d for d,j in f.items())==D1
        assert sum(j*d*d for d,j in f.items())==D2
        W=sum(-d*j for d,j in f.items() if d<0)
        assert W<=28
        stages['moments']+=1
        if W:
            a=max(-d for d in f if d<0)
            # At the largest negative weight, M is the sum on its neighbors.
            assert all(a+(7-a)*M>W for M in range(7*a-1,W-a+1))
            continue
        stages['nonnegative']+=1
        if any(d>=2 and 49+d>1+7*d for d in f):
            continue
        stages['neighbor']+=1
        survivor=f
    assert stages['neighbor']==1
    assert survivor=={0:2793,1:57,8:1}
    print('Profiles satisfying the two raw moments:',stages['moments'])
    print('Profiles left after excluding negatives:',stages['nonnegative'])
    print('Profiles left after local neighbor test:',stages['neighbor'])
    print('Forced outside counts by d=8-b:',survivor)
def check401():
    # All second moments possible when 401 vertices induce at most eight edges.
    feasible=[]
    for e in range(9):
        moment2=30*e-119
        assert moment2==401*(401+56+64)+15*2*e-16*401*65+64*3250
        if moment2<65:
            continue
        assert moment2!=65
        for a in range(2,58):
            if 57>1+7*a or a*(a-1)>moment2-65:
                continue
            feasible.append((e,a))
    assert feasible==[(8,8)]
    assert 8+57==65 and 8**2+57==121
    print("Size 401, feasible (edges <= 8, deviation >= 2):", feasible)

if __name__=='__main__':
    check()
    check401()
