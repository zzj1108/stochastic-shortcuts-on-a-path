"""Vector illustrations for the two manuscripts. Python standard library."""
from pathlib import Path
from math import sqrt
dest=Path(__file__).resolve().parents[1]/'papers'
navy='#142e47'
teal='#006f68'
rust='#a23f1a'
grey='#698094'
def label(x,y,s,c=navy,size=20,anchor='middle'):
    return f'<text x="{x}" y="{y}" fill="{c}" font-size="{size}" text-anchor="{anchor}">{s}</text>'
def path(d,c,w=2):
    return f'<path d="{d}" stroke="{c}" stroke-width="{w}" fill="none"/>'
def dot(x,y,c,r=5):
    return f'<circle cx="{x}" cy="{y}" fill="{c}" r="{r}"/>'
def save(name,h,s):
    (dest/name).write_text(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 850 {h}" width="850" height="{h}"><g font-family="DejaVu Sans">{s}</g></svg>\n')
s=path('M24 196H826',navy,2.4)
for x,h,c,n in [(750,172,rust,'z'),(644,114,navy,'y'),(502,62,teal,'x')]:
    s+=path(f'M176 196 C176 {196-4*h/3} {x} {196-4*h/3} {x} 196',c,4)
    s+=dot(x,196,c,6)+label(x,224,n,c,23)
for x,t in [(24,'0'),(176,'a'),(826,'1')]:
    s+=dot(x,196,navy,6)+label(x,224,t,navy,23)
s+=dot(176,196,navy,10)+dot(176,196,'white',4)
for x,y,t in [(502,644,'y − x'),(644,750,'z − y')]:
    s+=path(f'M{x} 236v10H{y}v-10',grey)+label((x+y)/2,270,t,grey,18)
save('shared.svg',282,s)
s=''
for row,(name,k) in enumerate(zip('axyz',[(1732-1261*sqrt(2))/294,
        (8787*sqrt(2)-11920)/2058,(13233*sqrt(2)-18748)/2058,(3957*sqrt(2)-8896)/2058])):
    y=46+55*row
    x=626+289*k
    s+=label(36,y+7,name,navy,24)
    s+=path(f'M80 {y}H746','#e1eaed')
    color=teal if k>0 else rust
    s+=path(f'M626 {y}H{x}',color,9)+dot(x,y,color,7)
    s+=label(839,y+7,f'{k:+.5f}'.replace('-','−'),color,19,'end')
for value in [-1.5,-1,-0.5,0]:
    x=626+289*value
    s+=path(f'M{x} 10V238',grey if value==0 else '#b6c8cd',1.2)
    s+=label(x,266,str(value).replace('-','−'),grey)
save('drift.svg',276,s)
