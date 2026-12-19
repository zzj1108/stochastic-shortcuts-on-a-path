cases=[]
for d in range(401):
 for k in range(d+1):
  if not k:upper=1+d
  elif d==57:upper=407
  elif d>55:continue
  elif k==1:upper=d+(400 if d<=8 else 8)
  else:upper=1+d+7*k
  if upper>=441:cases.append((d,k,upper))
assert cases==[(55,55,441)]
print(cases)
