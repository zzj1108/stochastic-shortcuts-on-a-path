costs={(r-6)*(r-8) for r in range(9) if r!=7}
s={0}
for _ in range(57):
 s={x+y for x in s for y in costs if x+y<=10}
assert 10 not in s
print(sorted(s))
