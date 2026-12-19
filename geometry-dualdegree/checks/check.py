assert 57-8==49 and 49+8==57 and 50*8==400
possible=[n for n in range(51) if 8*n+(50-n)==57]
assert possible==[1]
print('contained lines per plane',possible)
