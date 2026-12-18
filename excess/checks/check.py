from integration import cost, Q, combinations
a,b,c,d=[Q(i,10**6) for i in (174771,281289,681191,832689)]
w=((a,c),(a,d),(b,d))
S,T,U=[sum(cost(e) for e in combinations(w,k)) for k in (1,2,3)]
for q,i in zip((S,T,U),(59914,49181,13181)):
    assert q<=Q(i,10**5)
print("Rational witness S,T,U:",S,T,U)
for t in (Q(1,2),Q(5,7)):
    K=Q(59914,10**5)+Q(49181,10**5)*t+Q(5507,10**5)*t*t
    assert K-Q(42465,10**5)*t<=Q(676,1000)
    assert K-Q(58578,10**5)<=Q(55,100)*t
    assert K+(2-t)*Q(55,100)<=Q(1686,1000)
    print("odds",t,"upper bound for S + 2T",K+(2-t)*Q(55,100))
assert Q(4,27)-Q(1686,9000)+Q(5,9)*Q(7674,10**5)>Q(1,300)
