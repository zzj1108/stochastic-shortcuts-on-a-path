# Counting and double-counting checks independent of a candidate graph.
from collections import Counter
assert 49*8==400-8==392
assert 448*49==448*7+2352*8
assert 2352==49*48
assert (448*50+2352*49)*8+48*392==2800*400
for m in range(50):
 assert 2800-8*50-(49-m)*49==49*m-1
for deg,a,b,excess in [(49,7,42,0),(48,8,40,47)]:
 assert a+b==deg
 assert 2401-42-deg-48*a-47*b==excess
print('point incidences, residual counts and layer totals agree')
# Rectangular reconstruction in a standard basis over F7
from itertools import product
def trace4(m):
 a,b,c,d=m
 return (a,(a+b)%7,(a+c)%7,(a+b+c+d)%7)
def invert(t):
 a,b,c,d=t
 return (a,(b-a)%7,(c-a)%7,(d-b-c+a)%7)
assert all(invert(trace4(m))==m for m in product(range(7),repeat=4))
print('All 2401 rectangular reconstructions passed')
