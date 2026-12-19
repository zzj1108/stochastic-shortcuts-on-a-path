from itertools import combinations_with_replacement
w=lambda r:(r-6)*(r-8)
labels=[1,2,3,4,5,6,8]
rows=[t for t in combinations_with_replacement(labels,8) if sum(t)==53]
low=min(sum(map(w,t)) for t in rows)
assert all(r*w(r)<=5*w(r) for r in labels+[0])
assert 46*low>5*22
print(len(rows),low,46*low,5*22)
