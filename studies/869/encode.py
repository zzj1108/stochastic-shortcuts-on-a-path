"""Pack the 1,320 short paths and the crossed matches for the Lean kernel."""
from graphs import readp,Path
from itertools import combinations
def word(rows,bits=6):return sum(x<<(i*bits)for i,x in enumerate(rows))
def leanList(L):return '['+','.join(str(z)for z in L)+']'
def encode():
    old=iter(Path('old.txt').read_text().splitlines())
    aux=iter(Path('joins.txt').read_text().splitlines())
    text=[]
    for m in range(3,15):
        tag,b,w=next(old).split()
        b=int(b)
        pairs=list(combinations(range(b),2))
        P={pair:readp(old)for pair in pairs}
        m2,b2,h,x,t,a,c=map(int,next(aux).split())
        U,V=[[readp(aux)for _ in range(b)]for _ in range(2)]
        readp(aux)
        def code(s,r):
            W=[]
            for y in range(56):
                if y==r:
                    W.append(0)
                    continue
                for i in range(b):
                    for j in range(b):
                        u,v=U[i][s],V[j][y]
                        if (u==v if i==j else P[i,j][u]==v if i<j else P[j,i][v]==u):
                            W.append(i*16+j)
                            break
                    else:continue
                    break
            assert len(W)==56
            return word(W,8)
        text.append(f'def d{m} : Join where')
        for name,z in zip('b h x t a c'.split(),[b,h,x,t,a,c]):text.append(f'  {name} := {z}')
        for name,T in zip(['old','u','v'],[list(P.values()),U,V]):
            text.append(f'  {name} := '+leanList(map(word,T)))
        text.append(f'  left := {code(x,a)}')
        text.append(f'  right := {code(t,c)}')
        text.append(f'theorem forced{m} : valid d{m} = true := by decide +kernel')
    return '\n'.join(text)+'\n'
if __name__=='__main__':print(encode(),end='')
