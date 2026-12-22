"""Necessary conditions for a five-column linear far array, Studies 550 and 560.
Usage: python3 verify560.py 0 1 2 8 49  (five integers in named column order)
No acceptance by this script certifies graph existence.
"""
from collections import Counter
from itertools import permutations,combinations
from math import gcd
import json, argparse

def normalize(u):
    if len(u)!=5 or any(gcd(x-y,55)!=1 for x,y in combinations(u,2)):
        raise ValueError('need five directions distinct modulo both 5 and 11')
    return tuple((x-u[0])*pow(u[1]-u[0],-1,55)%55 for x in u)

def admissible(u, cycle):
    # Test span{1,u} directly in the ring, without using the mod-5 ordering.
    v=[u[i] for i in cycle]
    z=[v[i-1]+v[(i+1)%5] for i in range(5)]
    lam=(z[1]-z[0])*pow(v[1]-v[0],-1,55)%55
    mu=(z[0]-lam*v[0])%55
    return all((z[i]-lam*v[i]-mu)%55==0 for i in range(5))

def result(u):
    u=normalize(u)
    options=[]
    for tail in permutations((1,2,3,4)):
        if tail[0]>tail[-1]:continue
        cycle=(0,)+tail
        if not admissible(u,cycle):continue
        v=[u[i] for i in cycle]
        orders=[]
        for i in range(5):
            r=(v[i]-v[i-2])*pow(v[(i+2)%5]-v[i],-1,55)%55
            assert r%5==1
            orders.append(next(j for j in range(1,11) if pow(r,j,11)==1))
        assert set(orders)<={1,5,10}
        a=5-orders.count(1)
        assert a in (4,5)
        D=[0 if e==1 else 2750 for e in orders]
        singles=sum(abs(D[i-2]-D[(i+2)%5]) for i in range(5))//2
        rhs=34*sum(D)+20*singles-44550
        lower=55+sum((55*54-d)//2 for d in D)
        upper=266266000-(rhs+23)//24
        options.append(dict(outer_order=cycle,core_order=cycle[::2]+cycle[1::2],
            r_orders_in_outer_order=orders,active=a,min_single_flags=singles,
            exact_copies_meeting_at_least_three=lower,
            conditional_interval=[lower,upper]))
    return dict(normalized=u,verdict='undecided' if options else 'excluded',options=options)

def test():
    counts=Counter()
    for x in permutations(range(2,5)):
        for y in permutations(range(2,11),3):
            u=(0,1)+tuple((11*a+45*b)%55 for a,b in zip(x,y))
            w=result(u)
            assert result([13-2*i for i in u])==w
            options=w['options']
            if not options:
                counts['excluded']+=1
                continue
            assert len(options)==2
            assert options[0]['active']==options[1]['active']
            a=options[0]['active']
            counts[a]+=1
            for item in options:
                assert item['min_single_flags']==2750*(5-a)
                assert item['conditional_interval']=={4:[1980,266249981],5:[605,266248377]}[a]
                z=item['outer_order']
                assert len({(u[z[i]]-u[z[i-1]])%5 for i in range(5)})==1
    assert counts=={'excluded':2940,4:60,5:24}
    assert result(range(5))['verdict']=='excluded'
    for bad in [(0,1,2,3),(0,1,2,3,5),(0,1,2,3,11)]:
        try: result(bad)
        except ValueError:continue
        raise AssertionError(bad)
    print('3024 named tuples x 12 undirected orders; affine relabelling checked')
    print('excluded',counts['excluded'],'unresolved with a=4',counts[4],'with a=5',counts[5])
    print('invalid inputs and the Study 540 synthetic fixture rejected')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--test',action='store_true')
    parser.add_argument('directions',nargs='*',type=int)
    args=parser.parse_args()
    if args.test:test()
    else:
        try:print(json.dumps(result(args.directions),indent=2))
        except ValueError as exc:parser.error(str(exc))
