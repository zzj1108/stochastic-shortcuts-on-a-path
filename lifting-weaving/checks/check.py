# Bijection test in a model of transversal rows.
rows=[tuple((a*t+b)%7 for t in range(7))+(a,) for a in range(7) for b in range(7)]
for j in range(1,8):
 inv={(r[0],r[j]):r for r in rows}
 assert len(inv)==49 and all(inv[r[0],r[j]]==r for r in rows)
print('seven choices of second column, 49 pairs each')
