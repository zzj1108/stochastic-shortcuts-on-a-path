from pathlib import Path
from fractions import Fraction as Q
HERE=Path(__file__).parent
def write(name,h,content):
    (HERE.parent/'papers'/name).write_text(f'<svg xmlns="http://www.w3.org/2000/svg" width="840" height="{h}" viewBox="0 0 840 {h}"><g font-family="DejaVu Sans" font-size="19" fill="#142e47">'+content+'</g></svg>\n')
def label(x,y,s,color='#142e47',anchor='middle'):
    return f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{color}">{s}</text>'
def line(x,y,a,b,color='#cad8dd',w=1.4):
    return f'<path d="M{x} {y}L{a} {b}" stroke="{color}" stroke-width="{w}"/>'
def dot(x,y,c,r=5):
    return f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>'
teal='#006f68'
rust='#a23f1a'
rows=[s.split() for s in (HERE/'audit.txt').read_text().splitlines() if s and s.split()[0] in {'18','26','34','50','98','170'}]
assert len(rows)==6
out=''
for j in range(6):
    y=212-37*j
    out+=line(53,y,804,y)+label(36,y+6,str(j))
for n in [0,30,60,90,120,150,180]:
    x=53+4.15*n
    out+=line(x,212,x,219)+label(x,242,n)
out+=label(826,241,'n')
for n,f,g,_ in rows:
    x=53+4.15*int(n)
    for val,col in [(f,teal),(g,rust)]:
        y=212-37*float(abs(Q(val))*10000)
        out+=dot(x,round(y,3),col,6)
out+=dot(482,42,teal,6)+label(500,48,'10⁴ |ΔFₙ|',teal,'start')+dot(651,42,rust,6)+label(669,48,'10⁴ |ΔE|',rust,'start')
write('gaps.svg',253,out)
out=''
for j,(a,b) in enumerate([(2,6),(3,6),(2,7)]):
    y=56+66*j
    out+=label(48,y+6,'v'+str(j+1))+line(104,y,770,y,'#75909e',2)
    for i in range(10):
        x=104+74*i
        out+=dot(x,y,teal if i in (a,b) else '#75909e',7 if i in (a,b) else 4.5)
        if j==2:out+=label(x,y+32,i)
    x=104+74*a;z=104+74*b
    out+=f'<path d="M{x} {y} Q{(x+z)//2} {y-78} {z} {y}" fill="none" stroke="{teal}" stroke-width="4"/>'
write('grid.svg',232,out)
