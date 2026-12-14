from math import sqrt
from pathlib import Path
d=Path(__file__).resolve().parent.parent/"papers"
navy='#142e47';teal='#006f68';rust='#a23f1a';muted='#425970'
def save(name,h): (d/(name+'.svg')).write_text(f'<svg xmlns="http://www.w3.org/2000/svg" width="960" height="{h}" viewBox="0 0 960 {h}">'+''.join(g)+'</svg>\n')
def txt(x,y,t,c=navy,s=20,bold=False):
 w='bold' if bold else 'normal'
 g.append(f'<text x="{x}" y="{y}" text-anchor="middle" font-family="DejaVu Sans" font-weight="{w}" font-size="{s}" fill="{c}">{t}</text>')
def line(x,y,X,Y,c,w=2):
 g.append(f'<path d="M{x} {y} L{X} {Y}" stroke="{c}" stroke-width="{w}"/>')
def rect(x,y,w,h,c):
 g.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{c}"/>')
g=[]
for y,i,c,l in [(104,6,teal,'A'),(260,7,rust,'B')]:
 def x(k):return 80+49*k
 txt(26,y+6,l,c,32,True)
 for a,b,r,col in [(2,15,93,muted),(2,10,52,muted),(i,15,66,c)]:
    g.append(f'<path d="M{x(a)} {y} C{x(a)+5} {y-r*1.29} {x(b)-5} {y-r*1.29} {x(b)} {y}" fill="none" stroke="{col}" stroke-width="{5 if col==c else 3}"/>')
 line(x(0),y,x(17),y,navy,3)
 for k in range(18):
    col=c if k in (i,15) else navy
    g.append(f'<circle cx="{x(k)}" cy="{y}" r="{8 if k in (i,15,2,10) else 5}" fill="{col}"/>')
    txt(x(k),y+32,str(k),col,21,k in (i,15,2,10))
save('layouts',303)
g=[]
r=[(sqrt(b*b+4*a*c)-b)/(2*a) for a,b,c in [(7,12,1),(78,116,47),(15,19,24),(8,19,24),(7,7,24)]]
p=[0]+[x/(1+x) for x in r]+[2/3,6/7,1]
print(p)
colors=['#435570','#567297','#435570','#567297','#435570',teal,rust,teal]
X=lambda t:28+905*t
for i,(a,b) in enumerate(zip(p,p[1:])):
 rect(X(a),48,X(b)-X(a),59,colors[i]);txt(X((a+b)/2),86,'01234ABA'[i],'white',25,True)
for i,v in enumerate(p):
 h=i%2
 label=['0','0.074','0.249','0.439','0.477','0.586','2/3','6/7','1'][i]
 line(X(v),48 if h else 107,X(v),32 if h else 123,muted,1.7)
 txt(X(v),23 if h else 148,label,muted,22)
save('phases',158)
