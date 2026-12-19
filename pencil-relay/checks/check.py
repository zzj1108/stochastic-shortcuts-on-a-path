from itertools import product
tot=0
for a,b in product(range(256),repeat=2):
 if a.bit_count()+b.bit_count()>8:
  assert a&b
  tot+=1
assert not (15&240)
print(tot,'strict intersections. Equality can be disjoint.')
