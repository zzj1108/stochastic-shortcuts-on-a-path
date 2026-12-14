"""Draw the layouts, the certified odds interval, and the normalized gap."""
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
X=lambda i:31+22*i
def arch(a,b,h,color,dash=False):
    opt=' stroke-dasharray="9 6"' if dash else ''
    art.append(f'<path d="M{X(a)} 117 Q{(X(a)+X(b))/2} {117+2*h} {X(b)} 117" fill="none" stroke="{color}" stroke-width="4"{opt}/>')
arch(5,34,-100,slate)
arch(5,23,-50,slate)
arch(14,34,83,green)
arch(15,34,46,rust,True)
line(X(0),117,X(39),117,ink,3)
for i in range(40):
    c={14:green,15:rust,5:slate,23:slate,34:slate}.get(i,ink)
    circle(X(i),117,7 if i in [14,15,5,23,34] else 4,c)
    if i in [0,5,14,15,23,34,39]:
        label(X(i)+{14:-7,15:7}.get(i,0),100 if i in [14,15] else 150,str(i),c,20)
label(X(26),150,'D',rust,21)
label(X(24),226,'C',green,21)
save('move.svg',234)
art=[]
pos=lambda x:40+(x-2.25)*210
limits=[2.25,(33-sqrt(553))/4,4.5,5,(sqrt(4017)-27)/6,6.25]
for a,b,c,k in zip(limits,limits[1:],[slate,green,rust,green,ink],'LCDCR'):
    art.append(f'<rect x="{pos(a):.4f}" y="47" width="{pos(b)-pos(a):.4f}" height="49" fill="{c}"/>')
    label(pos((a+b)/2),79,k,'#ffffff',20)
for x,s,up in zip(limits,['9/4','α','9/2','5','δ','25/4'],[False,True,True,True,True,False]):
    w=pos(x)
    line(w,37 if up else 96,w,47 if up else 106,ink)
    label(w,28 if up else 130,s,ink,21)
label(460,129,'x = p / (1 − p)',slate,19)
save('phases.svg',140)
art=[]
X=lambda x:74+(x-4.25)*802
Y=lambda y:177-126*y
for y,s in [(1.125,'9/8'),(0,'0'),(-0.375,'−3/8')]:
    line(74,Y(y),876,Y(y),ink if y==0 else light)
    label(61,Y(y)+6,s,slate,18,'end')
for x,s in [(4.25,'4.25'),(4.5,'4.5'),(4.75,'4.75'),(5,'5'),(5.25,'5.25')]:
    line(X(x),33,X(x),233,light)
    label(X(x),260,s,ink,19)
for a,b,c in [(4.25,4.5,green),(4.5,5,rust),(5,5.25,green)]:
    f=lambda x:6*(x-4.5)*(x-5)
    t=(a+b)/2
    art.append(f'<path d="M{X(a)} {Y(f(a))} Q{X(t)} {Y(2*f(t)-(f(a)+f(b))/2)} {X(b)} {Y(f(b))}" fill="none" stroke="{c}" stroke-width="5"/>')
for x in [4.5,4.75,5]:
    circle(X(x),Y(6*(x-4.5)*(x-5)),6,ink)
label(475,68,'F(C) − F(D)',ink,23)
label(910,227,'x',slate,21)
save('gap.svg',276)
