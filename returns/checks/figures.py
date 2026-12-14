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
def label(x,y,t):txt(x,y,t,navy,22,True)
def strip(y,title,parts):
 txt(126,y+32,title,navy,23,True)
 for a,b,t,c in parts:
    rect(263+665*a,y,665*(b-a),48,c)
    txt(263+665*(a+b)/2,y+32,t,'white',24,True)
def odds(x):return x/(1+x)
def rows(a,b):return [(0,a,'A',teal),(a,b,'B',rust),(b,1,'A',teal)]
strip(43,'P₁₈    A / B',rows(2/3,6/7))
for p,t in [(0,'0'),(2/3,'2/3'),(6/7,'6/7'),(1,'1')]:
 x=263+p*665; txt(x,27,t,muted,22);line(x,31,x,43,muted)
strip(114,'P₁₉    A / B',rows(odds((18-sqrt(108))/4),odds((18+sqrt(108))/4)))
strip(185,'P₁₉    A / B / E',[(0,1,'E','#3b5783')])
save('extension',243)
g=[]
for i in range(5):
 rect(12+188*i,10,183,32,'#cce8e4' if i==2 else '#dee6ed')
for u in [74,362,681,813]:
 g.append(f'<circle cx="{u}" cy="26" r="8" fill="{rust}"/>')
line(52,191,892,191,navy,3)
for x,t in [(52,'0'),(192,'r'),(332,'2r'),(472,'3r'),(612,'4r'),(752,'5r'),(892,'6r')]:
 line(x,184,x,198,navy,2);txt(x,221,t,navy,22)
line(52,191,472,68,muted,2)
line(472,68,892,191,muted,2)
rect(52,174,140,14,teal)
rect(332,174,140,14,teal)
txt(122,166,'I',teal,25,True);txt(401,166,'J',teal,25,True)
g.append(f'<path d="M186 190 Q256 82 332 190" fill="none" stroke="{rust}" stroke-width="4"/>')
txt(258,126,'e′',rust,24,True)
line(388,44,52,92,'#9fb8b5',1);line(571,44,892,92,'#9fb8b5',1)
save('tent',231)
