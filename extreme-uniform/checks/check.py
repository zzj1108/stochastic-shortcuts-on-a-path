allowed=[]
for d in range(401):
 v=d*(d+56)-14*57*d+48*2850
 assert v==(d-342)*(d-400)
 if v>=0:allowed.append(d)
assert allowed==list(range(343))+[400]
assert 57*400==8*2850
print(allowed[-3:])
