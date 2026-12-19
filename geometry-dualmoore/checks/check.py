from math import comb
parts=[comb(400,2),400*2850,comb(2850,2)]
assert sum(parts)==comb(3250,2)
assert 400*57+2850*49//2==3250*57//2
assert 57+57*56==3249
print(parts)
