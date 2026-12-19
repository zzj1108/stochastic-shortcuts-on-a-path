# Test composition in a concrete plane. Lines y=m*x through the origin.
# Homogeneous intersection with the line of slope n
def ray(m,n,v,x):
 a,b=v
 X,Y,T=(1,m,0) if x is None else (x,m*x,1)
 d=(Y-b*T)+n*(a*T-X)
 return None if d%7==0 else (a*Y-b*X)*pow(d,-1,7)%7
count=0
for a in range(7):
 for b in range(7):
  if any((b-m*a)%7==0 for m in range(3)):continue
  for x in [*range(7),None]:
   v=(a,b)
   y=ray(0,1,v,x)
   assert ray(1,0,v,y)==x and ray(1,2,v,y)==ray(0,2,v,x)
   count+=1
print(count,'ray tests over the field of seven elements')
