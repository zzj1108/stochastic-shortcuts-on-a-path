"""Study 540. Exact checks on adjacency lists, with an independent final graph test."""
import json, sys

def require(ok, why):
    if not ok:
        raise ValueError(why)

def mask(S):
    a=0
    for x in S:
        a |= 1<<x
    return a

def bits(a):
    while a:
        t=a&-a
        yield t.bit_length()-1
        a^=t

def graph(rows,n,k):
    require(type(rows) is list and len(rows)==n,'order')
    for row in rows:
        require(type(row) is list and len(row)==k,'degree')
        require(all(type(v) is int and 0<=v<n for v in row) and len(set(row))==k,'neighbors')
    G=list(map(mask,rows))
    for i,r in enumerate(G):
        require(not (r>>i)&1 and all((G[j]>>i)&1 for j in bits(r)),'loop or asymmetry')
    return G

def gaps(G):
    full=(1<<len(G))-1
    for i,r in enumerate(G):
        seen=r|(1<<i)
        for j in bits(r):
            add=G[j]^(1<<i)
            require(not seen&add,'triangle or quadrangle')
            seen|=add
        yield full^seen

def geometry(D):
    require(len(D)==2970 and all(s.bit_count()==265 for s in D),'gap degrees')
    free=D.copy()
    lines=[]
    for x in range(len(D)):
        while free[x]:
            y=next(bits(free[x]))
            W=D[x]&D[y]
            require(52<=W.bit_count()<=68,'common neighborhood')
            L=mask([x,y])|mask(i for i in bits(W) if (W&D[i]).bit_count()>=42)
            require(L.bit_count()==54,'line size')
            for i in bits(L):
                used=L^(1<<i)
                require(free[i]&used==used,'uncovered pair or repeated edge')
                free[i]^=used
            lines.append(L)
    require(len(lines)==275 and not any(free),'partition')
    F=[mask(j for j,M in enumerate(lines) if not L&M) for L in lines]
    same=[mask(j for j,t in enumerate(F) if (s&t).bit_count()>=6) for s in F]
    groups=sorted(set(same))
    require(len(groups)==5,'group count')
    for s in groups:
        require(s.bit_count()==55,'group size')
        covered=0
        for i in bits(s):
            require(same[i]==s and not (covered&lines[i]),'invalid group')
            covered|=lines[i]
        require(covered==(1<<2970)-1,'incomplete group')
    O=[s&~g for s,g in zip(F,same)]
    require(all(s.bit_count()==4 for s in O),'other groups')
    sizes=[]
    unseen=set(range(275))
    while unseen:
        comp=set()
        todo={next(iter(unseen))}
        while todo:
            i=todo.pop()
            comp.add(i)
            todo.update(set(bits(O[i]))-comp)
        unseen-=comp
        sizes.append(len(comp))
    return lines,groups,sorted(sizes)

def moore(rows,k):
    G=graph(rows,k*k+1,k)
    require(not any(gaps(G)),'incomplete two-step coverage')

def complete(rows):
    A=graph(rows,2970,52)
    lines,groups,sizes=geometry(list(gaps(A)))
    # Keep the original points first, then add line vertices and the core.
    V=[set(r) for r in rows]+[set() for _ in range(280)]
    def edge(i,j):
        V[i].add(j)
        V[j].add(i)
    T=[]
    full=(1<<2970)-1
    for i,L in enumerate(lines):
        covered=L
        for x in bits(L):
            edge(x,2970+i)
            covered|=A[x]
        missing=full^covered
        sel=[j for j,M in enumerate(lines) if not M&covered]
        require(len(sel)==2 and (lines[sel[0]]|lines[sel[1]])==missing,'missed lines')
        T.append(mask(sel))
        for j in sel:
            edge(2970+i,2970+j)
    for i,s in enumerate(groups):
        x=next(bits(s))
        for l in bits(s):
            edge(3245+i,2970+l)
        for j,t in enumerate(groups):
            if i!=j and not T[x]&t:
                edge(3245+i,3245+j)
    out=list(map(sorted,V))
    moore(out,57)
    require(all(s%5==0 for s in sizes),'cycle lengths')
    return dict(adjacency=out,marked_cycle_vertices=list(range(3245,3250)),
                petersen_through_cycle=sizes.count(5),cycle_lengths=[s//5 for s in sizes])

def test():
    # A synthetic incidence system only. No 52-regular candidate is asserted.
    # Differences 1 through 4 are units modulo 55.
    lines=[0]*275
    for a in range(1,55):
        for b in range(55):
            for i in range(5):
                lines[55*i+(a*i+b)%55]|=1<<((a-1)*55+b)
    D=[0]*2970
    for L in lines:
        for i in bits(L):
            D[i]|=L^(1<<i)
    L,P,sizes=geometry(D)
    require(set(L)==set(lines) and sizes==[5]*55,'synthetic recovery')
    print('Synthetic incidence only: 2970 points, 275 lines, 5 classes, 55 components of order 5')
    from itertools import combinations
    pairs=list(map(set,combinations(range(5),2)))
    moore([[j for j,v in enumerate(pairs) if not u&v] for u in pairs],3)
    G=[set() for _ in range(50)]
    def link(x,y):
        G[x].add(y)
        G[y].add(x)
    for i in range(5):
        for j in range(5):
            x=5*i+j
            link(x,5*i+(j+1)%5)
            link(x+25,25+5*i+(j+2)%5)
            for a in range(5):
                link(x,25+5*a+(j+i*a)%5)
    moore(list(map(sorted,G)),7)
    print('Final graph test: degrees 3 and 7 passed')
    bad=[[(i+j)%2970 for j in range(-26,27) if j] for i in range(2970)]
    try:
        complete(bad)
    except ValueError as e:
        require(str(e)=='triangle or quadrangle','unexpected failure')
        print('Rejected 52-regular circulant with triangles')
    else:
        raise AssertionError('failed to reject bad input')

if __name__=='__main__':
    if sys.argv[1:]==['--test']:
        test()
    elif len(sys.argv)==2:
        try:
            with open(sys.argv[1],encoding='utf-8') as f:
                rows=json.load(f)
            json.dump(complete(rows),sys.stdout)
            print()
        except ValueError as e:
            sys.exit('Rejected: '+str(e))
    else:
        sys.exit('python3 verify540.py --test | adjacency.json')
