sizes=[1,49,2352,448]
out=[49,48,8]
back=[1,1,42]
assert all(sizes[i]*out[i]==sizes[i+1]*back[i] for i in range(3))
assert 97*49+40*2352+42*448==49**3
print('walk total',49**3)
