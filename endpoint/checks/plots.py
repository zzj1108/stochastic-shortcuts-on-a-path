"""Exact graph layouts and logarithmic positions of the return sequences."""
from pathlib import Path
from math import log
out=Path(__file__).resolve().parents[1]/'papers'
navy,teal,rust,muted='#142e47','#006f68','#a23f1a','#425970'
def path(d,color=navy,w=2):
    return f'<path d="{d}" stroke="{color}" fill="none" stroke-width="{w}" stroke-linecap="round"/>'
def txt(x,y,t,c=navy,s=16,b='normal'):
    return f'<text x="{x}" y="{y}" font-size="{s}" fill="{c}" text-anchor="middle" font-family="DejaVu Sans" font-weight="{b}">{t}</text>'
def dot(x,y,r,c):
    return f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>'
def emit(name,els,h):
    (out/(name+'.svg')).write_text(f'<svg xmlns="http://www.w3.org/2000/svg" width="900" height="{h}" viewBox="0 0 900 {h}">'+''.join(els)+'</svg>')
q=[]
for i,edges in enumerate([[(0,5),(1,5),(1,6)],[(0,4),(1,5),(1,6)],[(0,4),(0,5),(2,6)]]):
    x=39+300*i
    q.append(txt(x+111,20,'ABC'[i],teal,19,'bold'))
    q.append(path(f'M{x} 109h222',muted,3))
    for (a,b),h,c in zip(edges,(70,-46,92),(teal,rust,'#435e96')):
        x1,x2=x+a*37,x+b*37
        q.append(path(f'M{x1} 109 C{x1} {109-h} {x2} {109-h} {x2} 109',c,3))
    for j in range(7):
        q.extend([dot(x+37*j,109,5,navy),txt(x+37*j,166,j,muted,18)])
emit('layouts',q,180)
s=[(11,21),(55,113)]
while len(s)<8:
    s.append(tuple(6*y-x-8 for x,y in zip(s[-2],s[-1])))
a=s[2][0];b=s[5][0]
def pos(n):
    return 50+800*log(n/a)/log(b/a)
q=[path('M24 78H877','#b2c6ce',2)]
for k in range(2,6):
    for j in range(2):
        if k==5 and j:continue
        x=pos(s[k][j]);c=[teal,'#435e96'][j]
        y=[44,110][j]
        q.extend([path(f'M{x} 78 V{y}',c,2),dot(x,78,6,c),txt(x,y+[-10,24][j],f'{"ab"[j]}{"₂₃₄₅"[k-2]}',c,21,'bold')])
        if k<5:
            xx=pos(s[k+j][1-j])
            q.append(txt((x+xx)/2,69,'× '+format(s[k+j][1-j]/s[k][j],'.3f'),navy,17))
emit('returns',q,146)
