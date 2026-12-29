"""Independent direct searches. Run without -O in the unzipped study."""
from itertools import combinations, product
from pathlib import Path
import sys, re
if not __debug__: raise RuntimeError("Assertions must be enabled")

def rows(M,T,allow_zero=False):
    # Test the unfactored inequalities, without the Lean inverse.
    for k in range(2,78,2):
        for a in range(0 if allow_zero else 2,min(k,56)+1,2):
            q=min(112,58+k-a)
            y=min(114,58+2*k)
            K=k+a
            for z in range(58-a):
                price=(2*k+a)*z+(57-z)*q
                if price>2700+56*k:continue
                if price+(58-q)*a+M*a-2*k>2700+56*k:continue
                if 2*K*z+(57-z)*y+2*a>2700+T+56*K:continue
                yield k,a,z

print('01  Feedback. Columns are input, minimum, k, a, z.')
for M,floor in [(0,14),(14,16),(16,18)]:
    r=min((k+2*(z+1-z%2),k,a,z)for k,a,z in rows(M,2700))
    print(M,*r)
    assert r[0]>=floor

print('02  High class. Columns are input T, slope, minimum, k, a, z.')
for t,b,m in [(2700,0,160),(2700,40,700),(2700,29,568),(666,20,640),(666,10,480),(540,10,600),(540,5,450)]:
    choice=min((10*(k+a*z)+b*a,k,a,z) for k,a,z in rows(18,t) if z<=9)
    print(t,b,*choice)
    assert choice[0]>=m
print('03  Integer maximization over h and l using the spectral bound.')
for cap,x,y,c,b,m in [(2700,70,4,568,29,666),(666,64,2,480,10,540),(540,60,1,450,5,514)]:
    options=[]
    for w in range(169):
        for l in range(2700//11+1):
            h=min(cap-l,l+7*w+w*w//65)
            if h<0 or 11*l+x*w>2700+y*h or 110*l+c*w>27000+b*h: continue
            options.append((h+l,w,h,l))
    print(cap,'maximum and witness',max(options),'max w',max(t[1]for t in options))
    assert max(options)[0]<=m

print('04  Small endpoints. Entries use actual z, not its inverse bound.')
entries=set()
for k,a,z in rows(18,514,True):
    K=k+a
    if K>=60:continue
    for r in range(z,58-a):
        if min(114,2*K)*r+114*(57-r)+2*a<=3214+56*K:
            entries.add((k,a,z,r))
            break
# The smallest admissible r is the weakest endpoint test.
A=sorted(entries)
H={(k,a,z)for k,a,z,r in A if any(s<k and r<l for l,b,t,s in A)}
D={(k,a,z)for k,a,z,r in A if a and any(b and t+a<=k+1 and z+b<=l+1 for l,b,t,s in A)}
assert all(k>=32 for k,a,z in H|D)
assert all(z>=31 and k<62 for k,a,z in D)
print('H endpoints',len(H),'min k',min(k for k,a,z in H))
print('D endpoints',len(D),'min k',min(k for k,a,z in D),'min z',min(z for k,a,z in D))
cases=[(w,u)for w in range(54)for u in range(w,110)if w*(121-w)<=3214 and 32*u<=2700+2*w and 32*u+28*w<=3214]
assert max(w for w,u in cases)<=39 and max(u for w,u in cases)<=85
print('bounds',max(w for w,u in cases),max(u for w,u in cases))

print('05  Kernel supports, private row pricing, and gaps.')
assert min(t*(59-t) for t in range(2,58))>85
assert 3*58>2*85 and 56>2*(85-58)
price=min((k+38*e,k,e,v) for e in range(58) for v in range(20,39+e,2)
          for k in [max(0,e,(19*v*(58-v)-2700+17)//18)])
print('private cost and optimizing k,e,v',price)
assert price[0]>=653 and 653*20>2700+38*257
assert min(B for B in range(0,2000,2) if 2*B>2700)==1352
assert min(f for f in range(0,1000,2) if 3*f>=1352)==452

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
def mul(U,V):
    ans=[]
    for u in U:
        row=set()
        for i in u:row^=V[i]
        ans.append(row)
    return ans
def xor(*args):return [xor_sets(t)for t in zip(*args)]
def xor_sets(t):
    q=set()
    for s in t:q^=s
    return q

print('06  Graph sanity tests. These do not build a degree-57 instance.')
for q in [3,7]:
    N=build(q);n=len(N);I=[{i}for i in range(n)];F=xor(I,N)
    # Fundamental cycles support symmetric even S on host edges.
    parent={0:None};order=[0]
    for x in order:
        for y in sorted(N[x]):
            if y not in parent:order.append(y);parent[y]=x
    cnt=0
    for x in range(n):
        for y in sorted(N[x]):
            if x>=y or parent[x]==y or parent[y]==x:continue
            S=[set()for _ in N]
            def toggle(i,j):
                S[i]^={j};S[j]^={i}
            toggle(x,y)
            for t in (x,y):
                while parent[t]!=None:
                    toggle(t,parent[t]);t=parent[t]
            assert all(len(v)%2==0 for v in S)
            AS=mul(N,S);SA=mul(S,N)
            assert not any(s&a for s,a in zip(AS,N))
            J=xor(AS,SA)
            read=[a&r for a,r in zip(N,mul(N,J))]
            assert read==S
            assert not any(mul(N,mul(J,N)))
            cnt+=1
    print('valency',q,'cycle basis size',cnt)
    assert cnt==q*n//2-n+1
    # A singleton in the kernel and an independent pair of unit probes.
    for i in range(n):
        Y=F[i]
        assert all(not (N[j]&{i})for j in range(n)if j not in Y)
        for j in Y-{i}:assert len(N[j]-Y)==q-1

print('07  Exterior tests on all matchings and alternating blocks up to size five.')
for n in [3,4,5]:
    V=list(range(n));edges=list(combinations(V,2))
    checked=0
    for mask in range(1<<len(edges)):
        G=[set()for _ in V]
        for i,(x,y) in enumerate(edges):
            if mask>>i&1:G[x].add(y);G[y].add(x)
        for b in range(1<<n):
            P=[v for v in V if b>>v&1]
            if len(P)<3:continue
            probes=[{i}^({P[0]} if i in P else set()) for i in V]
            images=mul(probes,G)
            if mask:assert any(images)
            if mask and max(map(len,G))<=1:
                assert any(len(A&t)%2 for A in images for t in probes)
            checked+=1
    print('size',n,'cases',checked)
src=Path('P851.lean').read_text()
log=Path('build.log').read_text()
decls=re.findall(r'^theorem (\w+)',src,re.M)
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',src)
assert not any(w in log for w in ('sorryAx','warning:','error:','ofReduceBool'))
assert len(decls)==len(log.splitlines())
for t in decls:
    line=next(i for i in log.splitlines()if i.startswith("'S851."+t+"' "))
    if 'depends on axioms:' in line:
        assert set(line.split('[')[1].strip(']').split(', '))<={'propext','Classical.choice','Quot.sound'}
    else:assert 'does not depend on any axioms' in line
print('PASS',len(decls),'theorems with axiom reports')
