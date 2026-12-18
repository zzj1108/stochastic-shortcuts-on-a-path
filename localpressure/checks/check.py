"""Enumerate necessary integer conditions only, separately from Lean."""
for b in (2,4):
    d=56//b
    q=d//b
    H=d*d-(2*q+1)*d+b*q*(q+1)
    for e in range(32,37):
        old=[]; new=[]
        for s in range(10,57):
            for m in range(1,s):
                if max(55+2*m,s*m)>2*e or m*(s-1)<56 or d*(57-s)>(m-1)*H:continue
                old.append((s,m))
                if (s-3)*m>=54 or e<=(m+1)*(2*e-s*m):new.append((s,m))
        if e < {2:34,4:36}[b]:assert not new
        print('blocks',b,'edges',e,'before',old,'after',new)
