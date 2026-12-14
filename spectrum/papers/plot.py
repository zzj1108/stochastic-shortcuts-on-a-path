"""Generate the two exact piecewise laws as a vector figure."""
from math import sqrt
from pathlib import Path
r=sqrt(2); g=(2-r)/2; d=r-1; v=3.5-2*r; s=2-r; w=2*d
K=10+7*r; H=4+3*r; B=2+2*r
sets=[
 ('#006f76',[[(0,r),(g,1+r),(d,0)],[(d,H*d),(v,H*v),(1,6)]]),
 ('#b65027',[[(0,B),(s,B)],[(s,0),(w,B),(1,B)]])]
f=['<svg width="880" height="270" viewBox="0 0 880 270" xmlns="http://www.w3.org/2000/svg">']
for i,(col,lines) in enumerate(sets):
    def X(x):return 42+441*i+x*372
    def Y(y):return 230-34*y
    def line(x,y,a,b,c='#c4d4d6',dash=''):
        f.append(f'<path d="M {X(x)} {Y(y)} L {X(a)} {Y(b)}" stroke="{c}" stroke-width="1.1" {dash}/>')
    def label(x,y,t):
        f.append(f'<text x="{x}" y="{y}" text-anchor="middle" fill="#40556a" font-size="17" font-family="DejaVu Sans">{t}</text>')
    for k in [0,2,4,6]:
        line(0,k,1,k)
        label(X(0)-17,Y(k)+6,k)
    for j in [0,.25,.5,.75,1]:
        line(j,0,j,6,'#e4eaed')
        label(X(j),251,('%g'%j))
    line(0,0,1,0,'#687d8c')
    line(0,0,0,6,'#687d8c')
    for pts in lines:
        data=' '.join(str(X(x))+','+str(Y(y)) for x,y in pts)
        f.append(f'<polyline points="{data}" fill="none" stroke="{col}" stroke-width="4.5" stroke-linejoin="round"/>')
    x=lines[0][-1][0]
    line(x,0,x,lines[0][-1][1]+lines[1][0][1],col,'stroke-dasharray="4,5"')
    for a,b in [lines[0][-1],lines[1][0]]:
        f.append(f'<circle cx="{X(a)}" cy="{Y(b)}" r="4.4" stroke="{col}" stroke-width="2.8" fill="white"/>')
f.append('</svg>')
Path(__file__).with_name('law.svg').write_text('\n'.join(f))
