for F in range(58):
 if 285+2*F<342:continue
 k=4 if F<=34 else 5 if F<=39 else 6
 W=F-(4 if F<40 else 2)
 rare=min((285+2*F-342)//(k-3),57//(k-1))
 assert W+5>=7*k and rare<=11
 print(F,k,W,rare)
