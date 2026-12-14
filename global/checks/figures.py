from pathlib import Path
from math import sqrt
out=Path(__file__).resolve().parents[1]/'papers'
g=[]
ink='#142e47';teal='#006f68';ochre='#a23f1a';blue='#476681';slate='#607989';grey='#d8e4ea'
def save(name,h):
 (out/(name+'.svg')).write_text(f'<svg xmlns="http://www.w3.org/2000/svg" width="960" height="{h}" viewBox="0 0 960 {h}">'+''.join(g)+'</svg>\n')
 g.clear()
def rect(x,y,w,h,c):
 g.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{c}"/>')
def line(x,y,u,v,c,w=2):
 g.append(f'<path d="M{x},{y} L{u},{v}" stroke="{c}" fill="none" stroke-width="{w}"/>')
def label(x,y,t,c=ink,sz=21,bold='normal'):
 g.append(f'<text x="{x}" y="{y}" font-family="DejaVu Sans" font-size="{sz}" font-weight="{bold}" fill="{c}" text-anchor="middle">{t}</text>')
def point(x,y,r,c):g.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>')
def p(x):return x/(1+x)
v=[.55,p((sqrt(2568)-18)/22),p((17-sqrt(136))/3),p((17+sqrt(136))/3),p((33+sqrt(1617))/4),.96]
def X(p):return 44+870*(p-.55)/.41
for i,(name,c) in enumerate(zip(['7','A','B','A','10'],[blue,teal,ochre,teal,blue])):
 a,b=X(v[i]),X(v[i+1]);rect(a,55,b-a,56,c);label((a+b)/2,92,name,'white',17 if name=='10' else 22,'bold')
for i,a in enumerate(v[1:5]):
 line(X(a),36,X(a),55,ink)
 label(X(a),26,'αβγδ'[i],ink,24,'bold')
for i,q in enumerate((3/5,3/4,12/13,19/20)):
 line(X(q),115,X(q),137,ink);point(X(q),115,4,ink)
 label(X(q)+(-13 if i==2 else 15 if i==3 else 0),163,['3/5','3/4','12/13','19/20'][i],ink,20)
for v0 in [.55,.96]: label(X(v0),44,f'{v0:g}',slate,17)
label(480,27,'p',slate,21)
save('intervals',177)
X=lambda p:146+(p-.56)*3500
a,b=X(2/3),X(3/4)
rect(a,35,b-a,146,'#fbe9de')
for n,y in [(12,77),(13,153)]:
 label(72,y+7,'D = '+str(n),ink,23,'bold')
 line(X(.56),y,X(.78),y,blue)
 for i in range(1,n):
    if .56<i/n<.78:
        x=X(i/n);c=ochre if 2/3<i/n<3/4 else teal
        point(x,y,9,c);label(x,y+32,str(i)+'/'+str(n),c,20)
for x,t in [(a,'2/3'),(b,'3/4')]:
 line(x,35,x,182,ink,1);label(x,23,t,ink,21)
label((a+b)/2,57,'B',ochre,23,'bold')
save('mesh',196)
