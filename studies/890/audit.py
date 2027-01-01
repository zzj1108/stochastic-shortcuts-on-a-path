"""Saturated incidence trees. All filters are necessary only. Python 3.11+."""
from parts import *
rejected=set()

def reduce(P,Bs):
    k=len(P);t=len(Bs)
    Q=decompose(P)+[p for j in Bs for p in B[j][1]]
    rem,pool=info(P,Bs,Q)
    E=edge4(rem,Q)
    return Q,rem,pool,E

def lines(Q):
    D=dict(Q)
    for f in [0,1]:
        for r in range(6):
            d={i:D[x]^(8*f) for i in range(6) if (x:=6*i+r if f else 6*r+i)in D}
            if len(d)<5:continue
            out={(c,(c+j)%6)for c,i in d.items()for j in opts(i)[0]}
            rev={((c+j)%6,c)for c,i in d.items()for j in opts(i)[1]}
            if any(x in d and y in d for x,y in out^rev):return False
            if not possible(code(out|rev)):
                rejected.add(code(canon(out|rev)))
                return False
    return True
def near(a,b):return a//6==b//6 or a%6==b%6
def fourpack(R,pool):
    A=[p for p in pool if p[1]<16]
    out=set();tri=defaultdict(list)
    # any 4-sets with all full records, including a single-axis quartet
    d=defaultdict(list)
    for p in pool:d[p[0]].append(p)
    for x,i in A:tri[dest(x,i)].append((x,i))
    pts=sorted(d)
    def same(s):return len({x%6 for x in s})*len({x//6 for x in s})==len(s)
    def add(s,rec):
        if len(set(s))==4 and all(W[pt(p)]>>pt(q)&1 for p,q in combinations(rec,2)):out.add((tuple(sorted(s)),tuple(sorted(rec))))
    for s in combinations(pts,4):
        if same(s):
            for rec in product(*[[p for p in d[x] if set(links(*p))<=set(s)]for x in s]):add(s,rec)
    for y,Y in tri.items():
        for src in combinations(Y,3):add([p[0]for p in src]+[y],src)
        for a,b in combinations(pts,2):
            S0={a,b,y}
            if len(S0)==3 and same(S0):
                for p,q in product(d[a],d[b]):
                    if set(links(*p))<=S0 and set(links(*q))<=S0:
                        for t in Y:add([a,b,y,t[0]],(t,p,q))
    for u,v in combinations(tri,2):
        if near(u,v):
            for a,b in product(tri[u],tri[v]):add([a[0],b[0],u,v],(a,b))
    return sorted(out)
def ok4(t,j):
    return set(t[0]).isdisjoint(j[0]) and all(W[pt(p)]>>pt(q)&1 for p in t[1]for q in j[1])
def clique(U,m):
    if m<=0:return True
    while len(U)>=m:
        t=U.pop()
        if clique([j for j in U if ok4(t,j)],m-1):return True
    return False

def sub(p):
 x,i=p
 return (x,frozenset(S[p][0]),tuple(sorted(links(*p))))
lookup={sub(p):i for p in L for i in [p[1]]}
def tr(x,s,f,r,c):
 u,v=divmod(x,6)
 if f:u,v=v,u
 return (s*u+r)%6*6+(s*v+c)%6
@lru_cache(None)
def sign(i):
 P=0,i
 x,D,T=sub(P)
 return lookup[0,frozenset(edges.index(edge(tr(a,-1,0,0,0),tr(b,-1,0,0,0)))for j in D for a,b in [edges[j]]),tuple(sorted(tr(q,-1,0,0,0)for q in T))]
def canon1(a):
 k=len(a[0]);Q,r,pool,E=reduce(*a)
 Q=Q+[(x,32)for x in set(V)-r-set(x for x,i in Q)]
 def forms():
    for s,f in product([1,-1],range(2)):
        temp=[(tr(x,s,f,0,0),((sign(i) if s<0 else i)^8*f) if i<32 else 32)for x,i in Q]
        for z,j in temp:
            if j!=min(t[1]for t in temp):continue
            yield tuple(sorted((shift(x,-(z//6),-z%6),i)for x,i in temp))
 return k,min(forms())

def stream():
 seen={};counts=Counter()
 for a in paths(4):
    k,t=map(len,a)
    if k+t>10:continue
    counts['all']+=1
    Q=decompose(a[0])+[p for j in a[1]for p in B[j][1]]
    if not valid(union(Q)):continue
    counts['valid']+=1
    if not lines(Q):continue
    counts['line']+=1
    key=canon1(a)
    if key not in seen:seen[key]=a
 print('prefilter',counts,len(seen),flush=True)
 return list(seen.values())

def chk(Q,P):
    return all(W[pt(a)]>>pt(b)&1 for a,b in combinations(P,2)) and valid(union(Q+list(P))) and lines(Q+list(P))
def clean(a):
    Q,r,pool,E=reduce(*a)
    pool=[p for p in pool if lines(Q+[p])and valid(union(Q+[p]))]
    E=[e for e in E if valid(union(Q)|{e})]
    F=[(s,p)for s,p in fourpack(r,pool) if chk(Q,p)]
    return Q,r,pool,E,F

def rectangular(a):return len({x//6 for x in a})*len({x%6 for x in a})==len(a)
def five(Q,R,pool,E,F):
    # Tuples: site support, requirements on records of known full leaves.
    arrows=[p for p in pool if p[1]<16]
    at=defaultdict(list)
    for p in pool:at[p[0]].append(p)
    z=set()
    def put(U,ps):
        if len(set(U))==5 and chk(Q,ps):
            z.add((tuple(sorted(U)),tuple(sorted(ps))))
    # size five, all full on this one edge
    for X in combinations(sorted(at),5):
        if rectangular(X):
            for ps in product(*[[p for p in at[x]if set(links(*p))<=set(X)]for x in X]):put(X,ps)
    # an outer edge incident with one internal vertex
    end=defaultdict(list)
    for p in arrows:
        y=dest(*p)
        end[y].append(({p[0]},(p,)))
    for y in R:
        for a,b in combinations(sorted(set(at)-{y}),2):
            H={y,a,b}
            if not rectangular(H):continue
            for p,q in product(at[a],at[b]):
                if set(links(*p))<=H and set(links(*q))<=H and relaxed(p,q):
                    end[y].append(({a,b},(p,q)))
        for p in arrows:
            if dest(*p)!=y:continue
            x=p[0]
            for a,b,c in combinations(sorted(set(at)-{x,y}),3):
                H={a,b,c,y}
                if not rectangular(H):continue
                for ps in product(*[[q for q in at[h]if set(links(*q))<=H]for h in [a,b,c]]):
                    put(H|{x},ps+(p,))
            for e in E:
                H=set(e+cross(e))
                if y in H and x not in H:put(H|{x},(p,))
        for m in range(2,5):
            for sel in combinations(end[y],m):
                if sum(len(t)for t,p in sel)==4:put({y}.union(*(t for t,p in sel)),sum((p for t,p in sel),()))
    # two internal cells, either joined by a triple with one leaf, or a double
    for u,v in combinations(sorted(end),2):
        if not near(u,v):continue
        for s,P in end[u]:
            for t,T in end[v]:
                V={u,v}|s|t
                if len(V)<4:continue
                n=len(s)+len(t)
                if n==3:put(V,P+T)
                if n!=2 or len(V)!=4:continue
                for p in arrows:
                    if dest(*p)in [u,v]:put(V|{p[0]},P+T+(p,))
                for x in set(at)-V:
                    if rectangular({u,v,x}):
                        for p in at[x]:
                            if set(links(*p))<={u,v,x}:put(V|{x},P+T+(p,))
    # three internal cells form a path with one leaf on each end
    for p,q in combinations(arrows,2):
        a,b=dest(*p),dest(*q)
        if a==b:continue
        for y in R:
            if near(y,a)and near(y,b):put([a,b,p[0],q[0],y],(p,q))
    return sorted(z)

def pick(U,Q,m,w,sel=(),idx=0):
    if 2*m<=w:yield sel
    if m<=0:return
    for j in range(idx,len(U)):
        r=U[j]
        if 2*(len(U)-j)<2*m-w or w<len(r[0])-4:return
        if all(ok4(r,b)for b in sel):
            Z=Q+list(r[1])
            if valid(union(Z))and lines(Z):
                yield from pick(U,Z,m-1,w+4-len(r[0]),sel+(r,),j+1)

def tokens(I,J):
 token=set()
 for u,v in combinations([p for p in I if p[1]<16],2):
    if u[0]!=v[0]: token.add(frozenset((u[0],v[0],dest(*u),dest(*v))))
 for ps in combinations(I,3):
    if len(set(x for x,i in ps))==3:token.add(frozenset({x for x,i in ps}.union(*(links(*p) for p in ps))))
 for e in J:token.add(frozenset(e+cross(e)))
 return sorted([t for t in token if not any(s<t for s in token)])

def mixed(U,I,J,Z):
    E=[e for e in J if set(e+cross(e))<=U]
    Q=union(Z)
    B=set().union(*(S[p][1] for p in Z))
    if not rectangular(U) or len(E)<2:return
    for size in (2,3):
        for F in combinations(E,size):
            if len({x for e in F for x in e+cross(e)})!=6 or not valid(Q|set(F)):continue
            X=Counter(x for e in F for x in e+cross(e))
            def cornercheck(x):
                e=next(e for e in F if x in e+cross(e))
                for incs,other in corner(x,e):
                    if incs&B:continue
                    if any(edges.index(ee)in other for ee in Q|set(F)):continue
                    if valid(Q|set(F)|{edges[i]for i in incs}):return True
            if any(t==1 and not cornercheck(x)for x,t in X.items()):continue
            yield F

def pair(t):
    return any(not (x&y) for x,y in combinations(t,2))

def last(Z,R,I,J,m):
    assert len(R)>=6*m and m>=2
    ts=sorted(cells(t) for t in tokens(I,J) if len(t)<=len(R)-6*(m-1))
    rigid=not any(i<16 or i%8 in [3,4] for x,i in I)
    six=[]
    if pair(ts):
        assert rigid and m==2 and len(R)==12
        masks={}
        for u in combinations(sorted(R),6):
            choices=list(mixed(set(u),I,J,Z))
            if choices:masks[u]=choices
        six=sorted(map(cells,masks))
        if pair(six):
            assert sorted(Z)==[(6*r+c,19+r%2) for r in range(6) for c in [0,2,4,5]]
            assert not I
            assert masks=={(1,3,13,15,25,27):[((1,27),(3,13),(15,25))],
                           (7,9,19,21,31,33):[((7,33),(9,19),(21,31))]}
            print('two gaps',sorted(R),masks)
    return len(R),m,ts,sorted(i for x,i in I),six,sorted(x for x,i in Z if i==19)

def closure():
    out={(c,(c+j)%6)for c in (0,2,4,5)for j in opts(19)[0]}
    rev={((c+j)%6,c)for c in (0,2,4,5)for j in opts(19)[1]}
    a=out|rev
    assert [(sum(x==c for x,y in a),sum(y==c for x,y in a))for c in [1,3]]==[(2,1),(1,2)]
    assert not ({(1,3),(3,1)}&a)
    m=code(a|{(3,1)})
    assert not possible(m)
    print('forced arcs',sorted(a),'closing arc',(3,1),'masks',code(a),m)
    return m

def run():
    print('edges, conflicts, double placements, triple placements',len(edges),
          sum(map(len,conf))//2,len(nodes),len(B))
    print('triple classes',sorted(Counter(map(classB,B)).items()),'roots',len(roots),len(R))
    four()
    Y=stream()
    small=[];boards=[]
    for a in Y:
        k,t=map(len,a);m=10-k-t;w=2*k+t-4
        Q,r,pool,E=reduce(*a)
        if clique(fourpack(r,pool),m-w):small.append(a)
    print('four-site packing',len(small),flush=True)
    for a in small:
        k,t=map(len,a);m=10-k-t;w=2*k+t-4
        Q,r,pool,E,F=clean(a)
        if not clique(F.copy(),m-w):continue
        T=five(Q,r,pool,E,F)
        for f in pick(F+T,Q,m,w):
            rem=r-{x for s,ps in f for x in s}
            Z=Q+[p for s,ps in f for p in ps]
            I=[p for p in pool if p[0]in rem and set(links(*p))<=rem and chk(Z,[p])]
            J=[e for e in E if set(e+cross(e))<=rem and all(edges.index(e)not in S[p][1] for p in Z) and valid(union(Z)|{e})]
            boards.append(last(Z,rem,I,J,m-len(f)))
    print('suffixes',len(boards),sorted(Counter((n,m) for n,m,*_ in boards).items()))
    print('token count, disjoint pair',sorted(Counter((len(t),pair(t))for n,m,t,h,s,z in boards).items()))
    print('token pairs, support pairs',sum(pair(t) for n,m,t,h,s,z in boards),sum(pair(s) for n,m,t,h,s,z in boards))
    print('line obstructions',len(rejected))
    assert len(boards)==156 and sum(pair(s)for n,m,t,h,s,z in boards)==1
    return sorted(boards),sorted(rejected|{closure()})

def tables(boards,bad):
    rows=['  ⟨%d, %d, %s, %s, %s, %s⟩'%(n,m,t,h,s,z) for n,m,t,h,s,z in boards]
    return ('def cycles : List Nat := '+str(cycles)+'\n'
            'def forbidden : List Nat := '+str(bad)+'\n'
            'def boards : List Board := [\n'+',\n'.join(rows)+']\n')

if __name__=='__main__':
    assert tables(*run()) in Path('P890.lean').read_text()
    print('Lean tables agree')
