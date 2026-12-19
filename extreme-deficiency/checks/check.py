valid=[]
for d in range(401):
 v=57*d+8*d*(d-1)-102*57*d+400*2565
 assert v==(d-400)*(8*d-2565)
 if v>=0:valid.append(d)
assert valid==list(range(321))+[400]
print(valid[-3:])
