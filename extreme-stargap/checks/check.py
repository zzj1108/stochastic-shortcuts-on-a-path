cases=[]
for d in range(401):
 for k in range(d+1):
  if not k:cap=d+1
  elif d==57:cap=399
  elif d>48:continue
  elif k==1:cap=d+(400 if d==1 else 57)
  else:cap=1+d+7*k
  if cap>=400:cases.append((d,k))
assert cases==[(1,1),(399,0),(400,0)]
print(cases)
