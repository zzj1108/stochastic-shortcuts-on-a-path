# Mixed pairs required for each potential count of preserved rows.
allowed=[]
for k in range(401):
 if k*(400-k)==0:allowed.append((k,800-2*k))
assert allowed==[(0,800),(400,0)]
print('overlap and symmetric difference',allowed)
