"""Draw the scaled layout and the two pairwise crossings."""
from pathlib import Path
from math import sqrt
OUT=Path(__file__).resolve().parent.parent/'papers'
ink,green,rust,slate,light='#142e47','#006f68','#a23f1a','#476780','#d5e2e8'
def save(filename,height):
    svg=f'<svg xmlns="http://www.w3.org/2000/svg" width="920" height="{height}" viewBox="0 0 920 {height}">'
    svg+='<rect width="100%" height="100%" fill="white"/>'
    (OUT/filename).write_text(svg+'\n'+'\n'.join(art)+'\n</svg>\n')
def label(x,y,s,col=ink,sz=22,anchor='middle'):
    art.append(f'<text x="{x:.3f}" y="{y:.3f}" text-anchor="{anchor}" font-family="DejaVu Sans" font-weight="bold" font-size="{sz}" fill="{col}">{s}</text>')
def line(x,y,z,w,color,width=2):
    art.append(f'<path d="M{x:.3f} {y:.3f}L{z:.3f} {w:.3f}" stroke="{color}" stroke-width="{width}"/>')
def circle(x,y,r,color):
    art.append(f'<circle cx="{x:.3f}" cy="{y:.3f}" r="{r}" fill="{color}"/>')
art=[]

def X(i):return 25+29*i
def arch(a,b,h,color,dash=False):
    opt=' stroke-dasharray="10 6"' if dash else ''
    art.append(f'<path d="M{X(a)} 105 Q{(X(a)+X(b))/2} {105+2*h} {X(b)} 105" fill="none" stroke="{color}" stroke-width="4"{opt}/>')
arch(3,22,-90,slate)
arch(3,15,-46,slate)
arch(9,22,80,green)
arch(10,22,49,rust,True)
line(X(0),105,X(25),105,ink,3)
for i in range(26):
    c={9:green,10:rust,3:slate,15:slate,22:slate}.get(i,ink)
    circle(X(i),105,7 if i in [9,10,3,15,22] else 4,c)
    if i in [0,3,9,10,15,22,25]:
        label(X(i)+{9:-5,10:6}.get(i,0),87 if i in [9,10] else 137,str(i),c,21)
line(788,78,839,78,green,5)
label(873,85,'A',green,24)
for x in (788,807,826):line(x,124,x+13,124,rust,5)
label(873,132,'B',rust,24)
save('layout.svg',199)
art=[]
X=lambda k:87+(k-2)*31
Y=lambda p:252-460*(p-0.5)
def bounds(k):
    a=2*k
    b=7*k*k+k+2
    c=10*k*k+4*k
    s=sqrt(b*b-4*a*c)
    return tuple(x/(1+x) for x in (2*c/(b+s),(b+s)/(2*a)))
for p in (0.5,0.6,0.7,0.8,0.9,1):
    line(87,Y(p),893,Y(p),light)
    label(67,Y(p)+7,f"{p:.1f}",slate,18,'end')
for k in [2,3,6,10,15,21,25,28]:
    x=X(k)
    line(x,22,x,252,light)
    label(x,281,str(k),ink,20)
for k in range(2,29):
    lo,hi=bounds(k)
    line(X(k),Y(lo),X(k),Y(hi),rust,4)
    for y in (lo,hi):circle(X(k),Y(y),5,ink)
label(908,248,'k',ink,20)
label(18,28,'p',ink,20)
save('reversal.svg',295)
