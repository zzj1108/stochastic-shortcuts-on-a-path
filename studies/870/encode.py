"""Pack 1,956 paths, 24 clashes and 12 crossed pairs of positions for Lean."""
from graphs import cases
from itertools import combinations
def word(rows,bits=6):return sum(x<<(i*bits)for i,x in enumerate(rows))
def leanList(L):return '['+','.join(str(z)for z in L)+']'
def encode():
    text=[]
    for m,b,_,_,P,tag,*_ in cases():
        h,p,q,r,s,g,a,d,i,j,k=tag
        U,V,W=[[P[t,z]for z in range(b)]for t in range(b,b+3)]
        def code(x,T,skip):
            rows=[]
            for y in range(56):
                if y in skip:
                    rows.append(0)
                    continue
                for l in range(b):
                    for n in range(b):
                        u,v=U[l][x],T[n][y]
                        if (u==v if l==n else P[l,n][u]==v):
                            rows.append(l*16+n)
                            break
                    else:continue
                    break
            assert len(rows)==56
            return word(rows,8)
        text.append(f'def d{m} : Join where')
        for name,z in zip('b h p q r s g a d i j'.split(),[b]+tag[:-1]):text.append(f'  {name} := {z}')
        old=[P[e]for e in combinations(range(b),2)]
        for name,T in zip(['old','u','v','w'],[old,U,V,W]):
            text.append(f'  {name} := '+leanList(map(word,T)))
        text.append(f'  left := {code(p,V,{r,g})}')
        text.append(f'  right := {code(q,V,{s})}')
        text.append(f'  other := {code(p,W,{a,d})}')
        text.append(f'theorem forced{m} : valid d{m} = true := by decide +kernel')
    return '\n'.join(text)+'\n'
if __name__=='__main__':print(encode(),end='')
