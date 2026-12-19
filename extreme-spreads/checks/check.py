from math import comb
assert 57*comb(8,2)==comb(57,2)
assert 57*49==2850-57
assert 57*7==399
print('possible degrees', [d for d in range(401) if d*57==2850*8])
