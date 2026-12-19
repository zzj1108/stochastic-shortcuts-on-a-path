cases={}
for d in range(49):
 for k in range(d+1):
  if k==0:a=1+d
  elif k==1:a=d+(400 if d==1 else 57)
  else:a=1+d+7*k
  cases[d,k]=a
assert max(cases.values())==401
print('extreme small-degree cases', [p for p,x in cases.items() if x==401])
print('two or more extensions',max(a for (d,k),a in cases.items() if k>=2))
