for k in range(58):
 failures=2850-57-49*k
 assert failures==49*(57-k) and (failures==0)==(k==57)
print('all 58 possible local counts tested')
