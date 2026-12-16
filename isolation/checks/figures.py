"""Vector diagrams. The first uses the exact ordered BFS profile from audit20.py."""
from pathlib import Path
from audit20 import profile
out=Path(__file__).resolve().parents[1]/'papers'
navy='#15354f';teal='#006f68';rust='#ac4218';gray='#5f7786'
def start(h):return f'<svg xmlns="http://www.w3.org/2000/svg" width="960" height="{h}" viewBox="0 0 960 {h}">'
def line(x,y,z,t,c=navy,w=2):return f'<path d="M{x} {y} L{z} {t}" stroke="{c}" stroke-width="{w}"/>'
def text(x,y,s,c=navy,sz=23,align='middle'):
    return f'<text x="{x}" y="{y}" text-anchor="{align}" fill="{c}" font-family="DejaVu Sans" font-size="{sz}">{s}</text>'
def circ(x,y,c=teal):return f'<circle cx="{x}" cy="{y}" r="7" fill="{c}" stroke="white" stroke-width="2"/>'
u,v=[profile(18,[(2,10),(2,15),(b,15)]) for b in [6,7]]
a,b,c=[x-y for x,y in zip(u,v)]
assert (a,b,c)==(-48,32,-4)
F=lambda p:a*(1-p)**2+b*p*(1-p)+c*p*p
X=lambda x:85+812*(x-.6)/.32
Y=lambda t:143-116*t
s=start(362)
left=X(2/3);right=X(6/7)
s+=f'<rect x="{left}" y="28" width="{right-left}" height="263" fill="#fcf1e8"/>'
for i in range(-2,3):
    s+=line(85,Y(i/2),897,Y(i/2),navy if not i else '#dae4eb',2)
    s+=text(68,Y(i/2)+7,str(i/2).replace('-','−'),gray,20,'end')
for p,label in [(.6,'0.60'),(2/3,'2/3'),(.75,'0.75'),(6/7,'6/7'),(.92,'0.92')]:
    s+=line(X(p),28,X(p),291,'#b7c9d5',1)
    s+=text(X(p),324,label)
for x,z,col in [(.60,2/3,teal),(2/3,6/7,rust),(6/7,.92,teal)]:
    y=Y(F(x));w=Y(F(z));t=2*Y(F((x+z)/2))-(y+w)/2
    s+=f'<path d="M{X(x)} {y} Q{(X(x)+X(z))/2} {t} {X(z)} {w}" fill="none" stroke="{col}" stroke-width="5"/>'
for p in [2/3,6/7]:s+=circ(X(p),143,navy)
s+=text(85,19,'18³ F(p)',navy,21,'start')+text(937,325,'p')+text(501,106,'B',rust,28)
s+=text(186,238,'A',teal,28)+text(795,238,'A',teal,28)
(out/'arch.svg').write_text(s+'</svg>\n')
s=start(263)
for n,(caption,bx,H,col) in enumerate([('p',287,'−h/64',teal),('r',473,'+h/64',rust)]):
    y=88+127*n;s+=line(121,y,910,y,gray,3)+text(46,y+6,caption,navy,30)
    for startx,endx,height,color in [(212,706,99,navy),(212,817,83,gray),(bx,817,55,col)]:
        s+=f'<path d="M{startx} {y} Q{(startx+endx)/2} {y-height} {endx} {y}" fill="none" stroke="{color}" stroke-width="3.5"/>'
    for x,label in [(212,'a'),(706,'c'),(817,'d')]:s+=circ(x,y,navy)+text(x,y+34,label)
    s+=circ(380,y,'#a4b5bd')+text(380,y+34,'b',gray)+circ(bx,y,col)+text(bx,y+34,H,col,20)
(out/'move.svg').write_text(s+'</svg>\n')
