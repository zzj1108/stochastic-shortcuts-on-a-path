"""Draw schematic diagrams for the endpoint theorem and the two-chord proof."""
from pathlib import Path
from math import sqrt
dest=Path(__file__).parent.parent/'papers'
teal='#006f68'
rust='#a23f1a'
navy='#142e47'
def write(name,w,h,content):
    (dest/name).write_text(f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}"><g font-family="DejaVu Sans" font-size="19" fill="{navy}">'+content+'</g></svg>\n')
def label(x,y,s,color=navy,anchor='middle',size=19):
    return f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" text-anchor="{anchor}">{s}</text>'
def line(x,y,a,b,color=navy,w=1.5):
    return f'<path d="M{x} {y}L{a} {b}" stroke="{color}" stroke-width="{w}"/>'
def dot(x,y,c,r=5):
    return f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>'
s=''
for i in range(2):
    x0=14+427*i
    x=lambda t:x0+t*385
    A=(sqrt(2)-1)/2; B=1-A; h=.151
    s+=line(x(0),154,x(1),154,navy,2)
    for d in [1,0,-1]:
        a=x(A-d*h if i else A);b=x(B if i else B+d*h)
        v=154-4*(83+d*41)/3
        color={1:rust,0:navy,-1:teal}[d]
        s+=f'<path d="M{a} 154 C{a} {v} {b} {v} {b} 154" fill="none" stroke="{color}" stroke-width="3.2"/>'
        s+=dot(a,154,color)+dot(b,154,color)
        z=('A' if i else 'B')+{1:'−h' if i else '+h',0:'',-1:'+h' if i else '−h'}[d]
        s+=label(a if i else b,188,z,color,size=17)
    s+=label(x(B if i else A),188,'B' if i else 'A',teal)
write('wings.svg',842,204,s)
# Area-accurate partition, y grows upward.
r=520
M=60;Y=558
x=lambda t:M+t*r
y=lambda t:Y-t*r
cut=[0,A,.5,B,1]
fills={'0':'#f2f5f7','T':'#f9e0c9','Z':'#c4e4df','L':'#d2deed','R':'#e2daf2'}
s=''
for i in range(4):
    for j in range(4):
        X0=x(cut[i]);Y0=y(cut[j]);X1=x(cut[i+1]);Y1=y(cut[j+1])
        mark=['0LZT','L0*Z','Z*0R','TZR0'][i][j]
        s+=f'<rect x="{X0}" y="{Y1}" width="{X1-X0}" height="{Y0-Y1}" fill="{fills.get(mark,fills["0"])}"/>'
        if mark=='*':
            s+=f'<path d="M{X0} {Y0}L{X1} {Y1} L'+(f'{X0} {Y1}' if i<j else f'{X1} {Y0}')+f'Z" fill="{fills["T"]}"/>'
            for d in [-1,1]:
                s+=label((X0+X1)/2+d*29,(Y0+Y1)/2+d*29+8,'T' if (i-j)*d>0 else '0',size=23)
        else:
            s+=label((X0+X1)/2,(Y0+Y1)/2+8,mark,size=23)
for t,m in zip(cut,['0','A','½','B','1']):
    s+=line(x(t),y(0),x(t),y(1),'#6e8695',1.1)+line(x(0),y(t),x(1),y(t),'#6e8695',1.1)
    s+=label(x(t),Y+28,m)+label(M-21,y(t)+7,m)
s+=label(M-22,16,'y',teal)+label(x(1)+28,Y+28,'x',teal)
write('partition.svg',625,606,s)
