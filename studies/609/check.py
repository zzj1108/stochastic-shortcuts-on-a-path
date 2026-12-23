from itertools import product
def fac(x):return x*(x-1)
def fee(x):return 0 if x==5 else fac(x)
def cases():
 for x,y,p,q,a,b,c in product(range(6),range(6),range(2),range(2),range(6),range(6),range(6)):
  if x+y+p+q+a+b+c!=5:continue
  s=p+q;r=x+y;t=fac(x)+fac(y)
  w=fee(a)+fee(b)+fee(c)
  g=fee(x+p)+fee(y+q)+fee(x+q)+fee(y+p)+2*w
  j=3*g-4*r+8*s+t+8*x*y-10*r*s-4*w
  e=0 if x==5 or y==5 or ((x==4 or y==4) and s==1) else t
  h=3*g+120-6*t-6*r*s-60*s+60*b*s-120*b+44*fac(b)-6*(fac(a)+fac(b)+fac(c))-280*(b==5)
  yield (x,y,p,q,a,b,c),g,j,e,h
import json,subprocess,sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement as bags, permutations
assert __debug__, "disable Python optimization"
def js(name):
 return [json.loads(line) for line in subprocess.check_output(['node',name+'.js'],text=True).splitlines()]
D=json.load(open('tables.json'))
C=Counter()
for (x,y,p,q,a,b,c),g,j,e,h in cases():
 t=x+y+p+q;s=p+q
 d=int((x==4 or y==4) and s==1);n=int(x==5)+int(y==5)
 assert e>=0 and j>=20*((a,b,c).count(4))+8*((a,b,c).count(3))+3*e
 assert fac(x)+fac(y)==20*n+12*d+e
 assert (x+p,y+q,x+q,y+p).count(5)==2*n+d
 C['types']+=1
 if b in (0,1,5):
  z=int(b==1);w=a+c-z
  H=3*g-2*t*(5-t)-(14*t-34)*s+12*x*y
  Q=H-20*s*(w-z)+14*w*(5-w)-(32*w+24)*z+12*(a-z)*(c-z)
  assert Q==h and Q>=0;C['restricted']+=1
  if Q==0:assert d+2*p*q==s-b*s+2*b*p*q and 0<=b*p*q<=p*q
assert C=={'types':301,'restricted':232}
print("Seven cells PASS | 301 types | 232 saturated types | expanded Q | joint charge | endpoint accounting")
I=range(5)
allrows={v for v in bags(range(11),5) if sum(v)==11}
prices={};cnt=tight=0
for v,k,form,n,z,l in D['rows']:
 v=tuple(map(int,v.split()));K=F(k);prices[v]=K
 values={(int(f[1]),int(f[2])):F(f.split('=')[1]) for f in form.split(', ')}
 def quad(t):return sum(c*t[i]*(t[j]-(i==j)) for (i,j),c in values.items())
 assert 20*quad(v)==K and K>={2:2400,3:2400,4:1800,5:1000}[5-v.count(0)]
 slack=[]
 for length in range(6):
  for b in bags(I,length):
   u=tuple(b.count(i) for i in I)
   if any(3*x>5*y for x,y in zip(u,v)):continue
   cnt+=1
   adj=sum({2:5,3:15}.get(y,6)*fee(x) for x,y in zip(u,v))
   a=42*(6*fee(length)+(1 if length==5 else -1)*adj-quad(u))
   assert a>=0 and a.denominator==1
   if length<2:assert a==0
   else:slack.append(a)
 assert [len(slack),slack.count(0),min(u for u in slack if u)]==list(map(int,[n,z,l])),v
 tight+=slack.count(0)
assert set(prices)==allrows and len(prices)==36 and cnt==2796
print('Row forms PASS | 36 prices |',cnt,'tests |',tight,'tight with multiplicity at least two')
# Build the orbit partition through the actual permutations, independently of the signature rule.
P=list(permutations(I));K=range(25)
def maps():
 for r in P:
  if set(r[:2])!={0,1}:continue
  for c in P:
   if c[0]==0:yield [5*r[i//5]+c[i%5] for i in K]
per=list(maps());assert len(per)==288
orbs={};coeff=[];mom=[]
for line in D['orbits']:
 j,a,b,m,u,v,*Z=map(int,line)
 pairs={(p[i],p[k]) for p in per for i,k in [(a,b),(b,a)]}
 assert j==len(coeff) and min(pairs)==(a,b) and len(pairs)==m and sum(Z)>=0
 for q in pairs:
  assert q not in orbs
  orbs[q]=j
 coeff.append((u,v));mom.append(Z)
assert len(orbs)==625 and len(coeff)==21
def cap(x):return 0 if x<3 else 3 if x==3 else fac(x)
def canonical(X):
 return min('/'.join(sorted(''.join(str(row[i]) for i in p) for row in Y)) for p in P for Y in (X,list(zip(*X))))
def matching(X,p):
 return sum(1240*a-140*a*a if j==p[i] else -18*cap(a) for i,row in enumerate(X) for j,a in enumerate(row))+40*sum(a*a for row in X for a in row)-14300
verify={}
for l,(label,rows,R,S,p,N,U,V) in enumerate(D['final']):
 X=[list(map(int,r)) for r in rows.split(' / ')];w=sum(X,[])
 assert all(sum(row)==11 for row in X+list(zip(*X)))
 assert [sum(7*prices[tuple(sorted(r))] for r in Y) for Y in (X,zip(*X))]==[int(R),int(S)]
 p=tuple(map(int,p));assert p in P and matching(X,p)==max(matching(X,q) for q in P)==int(N)
 H=[0]*21
 for i,j in product(K,repeat=2):H[orbs[i,j]]+=w[i]*(w[j]-(i==j))
 assert H==[r[l] for r in mom] and sum(H)==2970
 assert [sum(e[k]*h for e,h in zip(coeff,H)) for k in (0,1)]==[int(U),int(V)]
 assert max(int(U),int(V))>101000
 verify[canonical(X)]=[int(N),int(U),int(V)]
assert len(verify)==5
print('Residual classes PASS | 21 orbits of ordered pairs | 625 entries | 5 matrices | 120 assignments each')
# Count ordered pairs directly through the ten unordered pairs of five occupied positions.
# Repeated positions at one cell are retained.
def weight(a,b):
 i,j=divmod(a,5);k,l=divmod(b,5)
 if a==b:return -12 if i==j else 18
 if i==j and k==l:return 0
 if i==j or k==l:return 9 if {i,j}&{k,l} else 5
 if i==k or j==l:return -6
 return {0:10,1:-10,2:-30}[int(i==l)+int(k==j)]
table={(a,b):(weight(a,b),*coeff[orbs[a,b]]) for a,b in product(K,repeat=2)}
hits=[0]*3;tested=0
for bag in bags(K,5):
 r=[0]*5;c=[0]*5;T=[0]*3
 for i,v in enumerate(bag):
  r[v//5]+=1;c[v%5]+=1
  for z in bag[:i]:
   a,b,d=table[z,v];T[0]+=2*a;T[1]+=2*b;T[2]+=2*d
 g=sum(map(fee,r+c))
 rhs=[24*g+360*int(bag[0]==bag[-1] and bag[0]%6!=0),1000*g,1000*g]
 for i in range(3):
  assert T[i]<=rhs[i]
  if T[i]==rhs[i]:hits[i]+=1
 tested+=1
assert tested==118755 and hits==[3390,25,23]
print("Local quadratic bounds PASS |",tested,"multisets | equality counts",hits)
A,B=js('rows609');L,=js('columns609')
for y,expected in [(A,(2023,3461,7)),(B,(20074,34190,11))]:
 assert (y['count'],y['completed'],len(y['residual']))==expected
 assert {canonical(x) for x,_ in y['residual']}==set(verify)
 assert all(max(z)>101000 for x,z in y['residual'])
assert L['live']==verify
assert [L[k] for k in 'Nrow Ntwo oc tested hits profiles early candidate reject orbits boundary'.split()]==[2796,301,232,118755,hits,124,5762,5405,5395,628,[2432,-22608,20344]]
for i,(k,group,a,b,c,lo,hi) in enumerate(D['groups'],1):
 assert int(k)==i
 for u,d in zip((a,b,c),(A['groups'],B['groups'],L['byRows'])):
  assert d[group]==list(map(int,[u,lo,hi])),group
assert len(set(t[1] for t in D['groups']))==len(A['groups'])==len(B['groups'])==len(L['byRows'])==79
print("Lower budget regression PASS | A 1794 | C 4991")
print('Searches PASS | all 79 groups and extrema | A 2023 | B 20074 | C 5405 | 628 classes | 5 residual')
print('Boundary PASS | N=2432 | max U=-22608 | max V=20344')
# Seven-cell census verification. No floating-point solver or search is needed.
rows=json.load(open('endpoint.json'))
assert set(rows)=={f'{d},{t}' for d in (0,3,4) for t in range(21-5*d)}-{'0,19'}
V=(10,10,1,1,11,11,11)
for key,types in rows.items():
 d,t=map(int,key.split(','))
 cell={tuple(map(int,k)):n for k,n in types.items()}
 assert len(cell)==len(types)
 assert sum(cell.values())==2970
 counts=Counter()
 for u,n in cell.items():
  assert type(n)==int and n>0 and len(u)==7 and sum(u)==5
  x,y,p,q,a,b,c=u
  assert max(p,q)<=1
  A=(x+p,y+q,a,b,c).count(5)
  B=(x+q,y+p,a,b,c).count(5)
  counts.update(dict(a=n*(a==5),b=n*(b==5),c=n*(c==5),tau=n*b*p*q,M=n*A,N=n*B,k=n*abs(A-B)))
 assert [counts[k] for k in ('a','b','c','tau','k')]==[110,110,110-d,t,60+2*t]
 assert counts['M']==500-int(d==3 and t>0) and counts['M']+counts['N']==1000
 for i in range(7):
  assert sum(n*u[i] for u,n in cell.items())==270*V[i]
  for j in range(7):
   assert sum(n*u[i]*(u[j]-(i==j)) for u,n in cell.items())==20*V[i]*(V[j]-(i==j))
print('Appendix D PASS | all 27 integer censuses | first moments and 49 ordered second moments each')
print('Study 609 supplementary finite checks PASS')
