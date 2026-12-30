"""Reproduce Study 865 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P865.lean").read_text()
log=Path("build.log").read_text().splitlines()
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b',src)
names=re.findall(r'^#print axioms (\S+)',src,re.M)
assert len(log)==len(names)==len(set(names))==src.count('theorem ')
for line,name in zip(log,names):
    assert line.startswith("'"+name+"' ")
    if not line.endswith('does not depend on any axioms'):
        ax=line.split("depends on axioms: [")[1].removesuffix("]").split(", ")
        assert set(ax)<={'Classical.choice','propext','Quot.sound'}
print('Lean axiom reports audited',len(log))
def build(q):
    N=[set()for _ in range(q*q+1)]
    def add(i,j):
        N[i].add(j);N[j].add(i)
    if q==3:
        pairs=list(combinations(range(5),2))
        for i,j in combinations(range(10),2):
            if not set(pairs[i])&set(pairs[j]):add(i,j)
    else:
        for i,j in product(range(5),repeat=2):
            add(5*i+j,5*i+(j+1)%5)
            add(25+5*i+j,25+5*i+(j+2)%5)
            for k in range(5):add(5*i+j,25+5*k+(i*k+j)%5)
    assert all(len(a)==q for a in N)
    assert all(len(N[i]&N[j])==int(j not in N[i])for i,j in combinations(range(len(N)),2))
    return N
A = [44, 45, 21, 1, 25, 18, 34, 22, 10, 13, 17, 20, 15, 47, 35, 28, 40, 33, 38, 16, 42, 27, 30, 54, 37, 8, 39, 11]
B = [23, 52, 31, 2, 29, 12, 49, 0, 19, 55, 36, 6, 4, 5, 41, 7, 14, 26, 53, 46, 24, 43, 51, 9, 50, 3, 48, 32]
starter = [(21, 48), (45, 15), (18, 43), (38, 6), (29, 52), (11, 33), (39, 4), (49, 13), (44, 7), (16, 34), (30, 47), (8, 24), (17, 32), (36, 50), (46, 3), (10, 22), (20, 31), (55, 9), (26, 35), (53, 5), (51, 2), (19, 25), (37, 42), (23, 27), (54, 1), (12, 14), (40, 41)]

from itertools import permutations
def edge(a,b):
    return (min(a,b),max(a,b))
def cycles(s):
    rem=set(s);ans=[]
    while rem:
        a=min(rem);v=a;l=[]
        while v in rem:
            rem.remove(v);l.append(v);v=s[v]
        assert v==a;ans.append(l)
    return ans
def account(s,p):
    R=set(s);n=len(R)
    assert n%2==0 and set(s.values())==R and all(s[r]!=r for r in R)
    assert set(p)==R
    pooled={};pairs={};non=set()
    for r,d in p.items():
        assert set(d)==set(d.values())==R-{r,s[r]}
        for z,t in d.items():
            assert z!=t and (z,t) not in pooled
            pooled[z,t]=r
            if d[t]==z:
                assert pairs.setdefault(edge(z,t),r)==r
            else:non.add((z,t))
        assert sum(d[d[z]]!=z for z in d)%2==0
    assert set(pooled)=={(z,t) for z in R for t in R if z!=t and s[t]!=z}
    for z in R: assert ((z,s[z]) in non)==(s[s[z]]!=z)
    c=sum(s[s[z]]==z for z in R)//2
    m=sum((b,a) in non for a,b in non)//2
    assert len(pairs)+m==n*(n-3)//2+c
    return pairs,c,m

def screen(s,p,obs,bit):
    R=set(s);n=len(R)
    E=set(combinations(sorted(R),2))-set(obs)
    survived=set()
    for r in R:
        free=R-{r}-{a for e,k in obs.items() if r==k for a in e}
        F={(a,b) for a,b in E if a in free and b in free}
        mono={(a,b) for a,b in F if bit[a]==bit[b]}
        if len(mono)==1:F-=mono
        while True:
            deg=Counter(a for e in F for a in e)
            N={(a,b) for a,b in F if min(deg[a],deg[b])>=2}
            if F==N:break
            F=N
        for z,t in p[r].items():
            if p[r][t]!=z:assert edge(z,t) in F
        survived.update(F)
    deg=Counter(a for e in survived for a in e)
    for z in R:
        if deg[z]<2:assert s[s[z]]==z
    return len(survived)

# Return the unique zero-swap completion at the critical size, or None.
def reconstruct(n,obs):
    R=set(range(n))
    if n%2 or len(obs)!=n*(n-3)//2:return
    N={z:R-{z} for z in R}
    p={r:{} for r in R}
    for (a,b),r in obs.items():
        if not (a in R and b in R and a<b and r in R-{a,b}):return
        if a in p[r] or b in p[r]:return
        p[r][a]=b;p[r][b]=a
        N[a].remove(b);N[b].remove(a)
    if any(len(v)!=2 for v in N.values()):return
    s={};T={}
    for r in R:
        C={r}
        while True:
            Y=C.union(*(N[z] for z in C))
            if C==Y:break
            C=Y
        free=R-{r}-p[r].keys()
        if len(C&free)!=1:return
        s[r],=C&free
        if s[r] not in N[r]:return
        T[r]=free-{s[r]}
        if any(N[z]-T[r] for z in T[r]):return
    if set(s.values())!=R or any(s[s[z]]==z for z in R):return
    for z in R:
        if sum(z in T[r] for r in R)!=1:return
    for r in R:p[r].update({z:s[z] for z in T[r]})
    assert account(s,p)==(obs,0,0)
    return s,p

def path_model():
    R=set(range(56))
    def col(x,y):return ((y if x==55 else x)+(x if y==55 else y))%55
    M=[{}for j in range(55)]
    for x,y in combinations(range(56),2):
        q=M[col(x,y)]
        assert x not in q and y not in q
        q[x]=y;q[y]=x
    assert all(set(q)==R for q in M)
    assert set(A+B)==R and len(A)==len(B)==28
    assert {col(x,y) for l in [A,B] for x,y in zip(l,l[1:])}==set(range(1,55))
    assert all(col(l[0],l[-1])==0 and set(l)=={M[0][a] for a in l} for l in [A,B])
    s={x:y for l in [A,B] for x,y in zip(l,l[1:]+l[:1])}
    p={}
    for r in R:
        k=col(r,s[r]);l=A if r in A else B
        p[r]={a:(M[k][a] if k or a in l else s[a]) for a in R-{r,s[r]}}
    pairs,c,m=account(s,p)
    assert (len(pairs),c,m)==(1484,0,0)
    assert {e for e in combinations(range(56),2) if e not in pairs}=={edge(x,y)for x,y in s.items()}
    assert Counter(Counter(pairs.values()).values())=={27:54,13:2}
    assert all(sum(z in e for e in pairs)==53 for z in R)
    assert screen(s,p,pairs,{a:i%2 for i,a in enumerate(A+B)})==56
    assert reconstruct(56,pairs)==(s,p)
    print("two rings",len(pairs),c,m,"cycle lengths",list(map(len,cycles(s))),"dense",54)

def translate_model():
    R=set(range(56));s={r:(r+28)%56 for r in R}
    assert {z for e in starter for z in e}==R-{0,28}
    assert sorted((b-a)%56 for a,b in starter)==list(range(1,28))
    p={r:{(a+r)%56:(b+r)%56 for x,y in starter for a,b in [(x,y),(y,x)]}for r in R}
    pairs,c,m=account(s,p)
    assert (len(pairs),c,m)==(1512,28,0)
    order=[0, 28, 18, 46, 42, 14, 12, 40, 41, 13, 49, 21, 48, 20, 31, 3, 4, 32, 17, 45, 15, 43, 27, 55, 9, 37, 6, 34, 8, 36, 51, 23, 2, 30, 47, 19, 25, 53, 35, 7, 26, 54, 1, 29, 52, 24, 16, 44, 38, 10, 22, 50, 39, 11, 33, 5]
    ring={edge(a,b) for a,b in zip(order,order[1:]+order[:1])}
    bit={a:i%2 for i,a in enumerate(order)}
    obs={e:r for e,r in pairs.items() if e not in ring}
    assert len(obs)==1484 and all(sum(z in e for e in obs)==53 for z in R)
    assert screen(s,p,obs,bit)==0
    assert Counter(pairs[e] for e in ring if e in pairs)=={0:14,19:14}
    assert Counter(Counter(obs.values()).values())=={27:54,13:2}
    assert reconstruct(56,obs) is None
    print("one ring",len(obs),c,m,"dense",sum(v>=26 for v in Counter(obs.values()).values()))
    chords=[e for e in obs if bit[e[0]]==bit[e[1]]]
    for e in chords:
        obs2=obs.copy();del obs2[e]
        assert screen(s,p,obs2,bit)==0
    assert len(chords)==756
    print("one ring plus a same-parity chord",len(chords),"tests")
path_model()
translate_model()

def host(q):
    N=build(q)
    def mu(a,b):
        c=N[a]&N[b]
        assert a!=b and len(c)==1
        return next(iter(c))
    flags=records=0;copies=Counter();claws={}
    for i in range(len(N)):
        row={u:x for x in N[i] for u in N[x]-{i}}
        for x in N[i]:
            R=N[i]-{x}
            for u in N[x]-{i}:
                U={z:mu(z,u) for z in R}
                split={}
                for v in N[x]-{i,u}:
                    flags+=1
                    V={z:mu(z,v) for z in R}
                    s={z:row[mu(u,V[z])] for z in R}
                    p={r:{z:row[mu(V[r],U[z])] for z in R-{r,s[r]}}for r in R}
                    pairs,c,m=account(s,p)
                    assert m>=0
                    records+=len(pairs)
                    key=(x,tuple(sorted([i,u,v])))
                    assert claws.setdefault(key,c)==c
                    for r,d in p.items():
                        for z,t in d.items():
                            assert mu(t,V[r]) in N[U[z]]
                            assert (d[t]==z)==(mu(z,V[r]) in N[U[t]])
                    for e in pairs:
                        assert e not in split
                        split[e]=(v,pairs[e])
                    for z,t in s.items():
                        if z<t and s[t]==z:
                            assert (z,t) not in split
                            split[z,t]=(v,None)
                            a=[i,x,z,t,u,v,U[z],V[z],U[t],V[t]]
                            assert len(set(a))==10
                            E={(j,k) for j,k in combinations(range(10),2) if a[k] in N[a[j]]}
                            assert E=={(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),
                                      (4,6),(6,9),(5,9),(5,7),(7,8),(4,8)}
                            copies[tuple(sorted(a))]+=1
                assert len(split)==len(R)*(len(R)-1)//2
                for (z,t),(v,r) in split.items():
                    d=mu(t,U[z]);b=mu(z,U[t]);a=mu(b,d)
                    assert a==(v if r is None else mu(v,r))
    assert all(k==60 for k in copies.values()) and sum(claws.values())==10*len(copies)
    print("host degree",q,"ordered flags",flags,"full records",records,"copies",len(copies))

# Exhaust only the explicitly defined six-row permutation model.
def small():
    R=set(range(6));sigmas=0;family=Counter();sample=0
    for perm in permutations(range(6)):
        if any(a==b for a,b in enumerate(perm)):continue
        sigmas+=1
        s=dict(enumerate(perm));choices=[]
        for r in range(6):
            D=sorted(R-{r,s[r]})
            choices.append([dict(zip(D,v)) for v in permutations(D)
                            if all(t!=z and s[t]!=z for z,t in zip(D,v))])
        def solve(p,used):
            nonlocal sample
            r=len(p)
            if r==6:
                pairs,c,m=account(s,p)
                family[c,len(pairs),m]+=1
                assert all(len(d)==4 for d in p.values())
                if sample<40:
                    for mask in range(32):
                        bit={a:(mask>>a)&1 for a in R}
                        screen(s,p,pairs,bit)
                        screen(s,p,dict(list(pairs.items())[::2]),bit)
                    sample+=1
                return
            for d in choices[r]:
                if used.isdisjoint(d.items()):
                    p[r]=d
                    solve(p,used|set(d.items()))
                    del p[r]
        solve({},set())
    assert sigmas==265
    assert sum(family.values())==1680 and all(c>0 for c,_,_ in family)
    print("six rows, derangements",sigmas,"families",sum(family.values()),"peeling and cut tests",64*sample)
    print("histogram (swaps, full records, opposed long pairs)",sorted(family.items()))
host(3)
host(7)
small()
