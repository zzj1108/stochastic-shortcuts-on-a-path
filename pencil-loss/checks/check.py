for F in range(33,58):
 k=5 if F<=38 else 6
 rare=(285+2*F-351)//2 if k==5 else 48//5
 assert rare<=9 and F-3>7+7*(k-2)
 print(F,k,rare)
