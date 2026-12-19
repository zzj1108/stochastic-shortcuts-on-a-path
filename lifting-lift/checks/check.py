# Abstract incidence model of the added rows and deleted classes.
D={(i,u) for i in range(8) for u in range(7)}
Q=[set(enumerate([(a*t+b)%7 for t in range(7)]+[a])) for a in range(7) for b in range(7)]
assert len(Q)==49 and all(q<=D and len(q)==8 for q in Q)
assert all(len(q&r)==1 for i,q in enumerate(Q) for r in Q[:i])
assert all(len(q&{(i,u) for u in range(7)})==1 for i in range(8) for q in Q)
print(400-1-len(D)+8+len(Q),'points after replacement')
