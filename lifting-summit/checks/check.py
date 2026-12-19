for r in range(8):
 assert 2*r<=2+r*(r-1) and 4*r<=6+r*(r-1)
assert 2*49>2*27+42 and 4*28>6*11+42
for F in range(58):
 if 285+2*F<344:continue
 k=4 if F<=35 else 5 if F<=40 else 6
 budget=max((285+2*F-344)//(k-3),0)
 rare=min(budget,(399-344)//(k-1))
 assert rare<=11 and F-4>7+7*(k-2)
 print(F,k,F-3,rare)
for d in range(49,57):assert (d-48)*(d-57)<0
assert 1+57+343==401
