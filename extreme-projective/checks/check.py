from math import comb
lines=comb(400,2)//comb(8,2)
assert lines==2850 and 57*8//8==57
assert comb(400,3)-lines*comb(8,3)==400*(comb(57,3)-57*comb(8,3))
print('noncollinear triples',comb(400,3)-lines*comb(8,3))
