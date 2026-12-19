from itertools import combinations
rows=[tuple((a*t+b)%7 for t in range(7))+(a,) for a in range(7) for b in range(7)]
pairs=list(combinations(rows,2))
assert all(sum(x==y for x,y in zip(r,s))==1 for r,s in pairs)
print(len(pairs),'single intersections in the model array')
