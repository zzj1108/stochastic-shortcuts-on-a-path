"""Rebuild both schematic figures. Run audit.py first."""
from pathlib import Path
from math import sqrt

HERE=Path(__file__).parent
teal='#006f68'
rust='#a23f1a'
navy='#142e47'
def write(name,h,content):
    (HERE.parent/'papers'/name).write_text(f'<svg xmlns="http://www.w3.org/2000/svg" width="840" height="{h}" viewBox="0 0 840 {h}"><g font-family="DejaVu Sans" font-size="20" fill="{navy}">'+content+'</g></svg>\n')
def label(x,y,s,color=navy,anchor='middle'):
    return f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{color}">{s}</text>'
def line(x,y,a,b,color='#cad8dd',w=1.4):
    return f'<path d="M{x} {y}L{a} {b}" stroke="{color}" stroke-width="{w}"/>'
def dot(x,y,c,r=5):
    return f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>'
def X(t):return 35+770*t
a=(sqrt(2)-1)/2
s=.1
out=line(35,122,805,122,navy,2.5)
for x,y,c in [(0,.15,rust),(.85,1,rust)]:
    out+=line(X(x),122,X(y),122,c,9)
for r,h,c in [(a,48,teal),(a-s/2,102,rust)]:
    l=X(r);u=X(1-r)
    out+=f'<path d="M{l} 122 C{l} {122-h*4/3} {u} {122-h*4/3} {u} 122" fill="none" stroke="{c}" stroke-width="4"/>'
    for x in (l,u):
        out+=dot(x,122,c,6)
for t,z,col,dy in [(0,'0',navy,153),(.15,'0.15',rust,181),(a,'α',teal,153),(1-a,'1−α',teal,153),(.85,'0.85',rust,181),(1,'1',navy,153)]:
    out+=label(X(t),dy,z,col)
out+=label(420,61,'τ + s',rust)+label(420,111,'τ',teal)
write('tails.svg',196,out)
assert '(69392, 56272, 14144) (71584, 48720, 16240)' in (HERE/'audit.txt').read_text()
def y(p):return 103-9800*p*(-2192*(1-p)**2+7552*p*(1-p)-2096*p*p)/98304
def x(p):return 75+721*p
out=''
for t in [-.02,-.015,-.01,-.005,0,.005]:
    j=103-9800*t
    if j<332:
        out+=line(x(0),j,x(1),j,navy if t==0 else '#c7d6de',1.4)
        out+=label(63,j+6,str(round(t*1000)),navy,'end')
out+=label(80,23,'1000 × ΔE',navy,'start')+label(819,362,'p')+line(75,335,796,335,navy,1.5)
for p in [0,.2,.5,.8,1.0]:
    out+=line(x(p),335,x(p),342,navy,2)+label(x(p),363,f'{p:g}')
for i in range(500):
    p=i/500;q=(i+1)/500
    if max(y(p),y(q))<340:
        out+=line(x(p),y(p),x(q),y(q),teal if y(p)>103 else rust,4)
for p in [.2,.5,.8]:
    out+=dot(x(p),y(p),navy,5)
write('example.svg',375,out)
