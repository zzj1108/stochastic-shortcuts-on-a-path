"""Orthogonal section through the probability cube and the optimal labelled geometry."""
from pathlib import Path as File
from math import sqrt,atan2
from itertools import permutations
from reportlab.graphics.shapes import Drawing,Line,Polygon,Path,Circle,String
from reportlab.graphics import renderSVG
from reportlab.lib.colors import HexColor as color

ink=color('#132f48')
teal=color('#006f69')
ochre=color('#a04515')
blue=color('#1b6192')
g=Drawing(495,212)
def text(x,y,s,c=ink,w=11,font="Helvetica-Bold"):
    g.add(String(x,y,s,fontName=font,fontSize=w,fillColor=c,textAnchor="middle"))
def point(v):
    a,b,c=v
    return (108+95*(2*a-b-c)/sqrt(12),106+95*(b-c)/2)
v=sorted(permutations((-1,0,1)),key=lambda p:atan2(point(p)[1]-106,point(p)[0]-108))
mids=[tuple((x+y)/2 for x,y in zip(v[k-1],p)) for k,p in enumerate(v)]
for k,p in enumerate(v):
    l,r=mids[k],mids[(k+1)%6]
    g.add(Polygon([108,106,*point(l),*point(p),*point(r)],strokeColor=None,fillColor=color(['#e3f2f0','#e8eff9'][k%2])))
    g.add(Line(108,106,*point(l),strokeWidth=1.35,strokeColor=ochre))
    g.add(Line(*point(p),*point(v[k-1]),strokeColor=ink,strokeWidth=.65))
    x,y=point([z*.63 for z in p])
    text(x,y-4,' < '.join('ABC'[j] for j in sorted(range(3),key=p.__getitem__)),ink,10)
g.add(Circle(108,106,11,fillColor=teal,strokeColor=None))
text(108,102,'12',color('#ffffff'),11)
g.add(Line(226,14,226,198,strokeColor=color('#c1d1d5'),strokeWidth=.8))
text(359,177,'a < b < c < d',ink,12)
text(359,157,'b - a < d - c',ink,11,'Helvetica')
x=[248+222*t for t in (.174770954648,.281288827615,.681191163258,.832688881121)]
g.add(Line(248,65,470,65,strokeColor=ink,strokeWidth=1.6))
for i,j,h,c in [(0,2,29,blue),(0,3,70,ochre),(1,3,43,teal)]:
    p=Path(strokeColor=c,strokeWidth=2,fillColor=None)
    p.moveTo(x[i],65)
    p.curveTo(x[i],65+h*4/3,x[j],65+h*4/3,x[j],65)
    g.add(p)
for i,t in enumerate(x):
    g.add(Circle(t,65,2.7,strokeColor=None,fillColor=ink))
    text(t,47,'abcd'[i],ink,11)
for i,(s,c) in enumerate([('low  ac',blue),('mid  bd',teal),('high  ad',ochre)]):
    text(282+78*i,19,s,c,11)
renderSVG.drawToFile(g,str(File(__file__).with_name('phases.svg')))
