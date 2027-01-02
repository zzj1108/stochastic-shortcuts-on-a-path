"""Prime-field spot checks of Jungnickel's transposition. Python 3.10+, no packages.
The search is exhaustive over the *original* hyperplanes. See the affine
argument in Section 7 for why these suffice for this particular construction.
"""
from itertools import product, combinations
from math import comb


def test(n,q):
    assert q in (2,3,5,7) and n>=3
    pts = [(0,)*i+(1,)+a for i in range(n+1)
           for a in product(range(q), repeat=n-i)]
    v = sum(q**i for i in range(n+1))
    assert len(pts) == v
    lab = {x:i for i,x in enumerate(pts)}

    def norm(x):
        a = pow(next(b for b in x if b), -1, q)
        return tuple((b*a)%q for b in x)

    def line(i,j):
        a,b = pts[i],pts[j]
        return frozenset([j]+[lab[norm(tuple((x+t*y)%q for x,y in zip(a,b)))]
                              for t in range(q)])

    lines = set()
    seen = set()
    for i,j in combinations(range(v),2):
        if (i,j) not in seen:
            l = line(i,j)
            assert len(l)==q+1
            pairs = set(combinations(sorted(l),2))
            assert seen.isdisjoint(pairs)
            seen.update(pairs)
            lines.add(l)
    assert len(seen)==comb(v,2)
    # The switched plane lies in the hyperplane at infinity.
    plane = {i for i,x in enumerate(pts) if not any(x[:-3])}
    a,b = sorted(plane)[:2]
    swap = {a:b,b:a}
    changed = {frozenset(swap.get(i,i) for i in l) if l<=plane else l
               for l in lines}
    assert len(changed)==len(lines) and len(lines-changed)==2*q
    seen.clear()
    for l in changed:
        pairs = set(combinations(sorted(l),2))
        assert len(l)==q+1 and seen.isdisjoint(pairs)
        seen.update(pairs)
    assert len(seen)==comb(v,2)

    def mask(s):
        return sum(1<<i for i in s)

    masks = [mask(l) for l in changed]
    good = set()
    for z in pts:
        h = mask(i for i,x in enumerate(pts) if sum(a*b for a,b in zip(z,x))%q==0)
        assert h.bit_count()==(v-1)//q
        if all((h & l).bit_count() in (1,q+1) for l in masks):
            good.add(h)
    assert len(good)==v-2*q**(n-1)
    extra = '-'
    if n>=4 and q>2:
        inf = mask(i for i,x in enumerate(pts) if x[0]==0)
        assert inf in good
        sections = {inf & h for h in good if h!=inf}
        assert len(sections)==(v-1)//q-2*q**(n-2)
        assert all(sum(1 for h in good if h & inf==b)==q for b in sections)
        extra = str(len(sections))
    print(f'{n:2} {q:2} {v:5} {len(lines):6} {len(seen):8} {len(good):5} {extra:>7}')


if __name__ == '__main__':
    print(' n  q     v  lines    pairs     N  traces')
    for nq in ((3,2),(3,3),(3,7),(4,2),(4,3),(5,2),(5,3),(6,2),(7,2)):
        test(*nq)
