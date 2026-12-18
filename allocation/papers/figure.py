"""Exact extremal locations in a fixed-sum probability triangle. ReportLab."""
from pathlib import Path as File
from reportlab.graphics.shapes import Drawing,Line,Polygon,Circle,String,Rect
from reportlab.graphics import renderSVG
from reportlab.lib.colors import HexColor as color
ink=color('#132f48')
teal=color('#006f69')
ochre=color('#a04515')
grey=color('#b4cccf')
g=Drawing(495,202)
def text(x,y,s,c=ink,w=11,font="Helvetica-Bold"):
    g.add(String(x,y,s,fontName=font,fontSize=w,fillColor=c,textAnchor="middle"))
V=[(33,28),(207,28),(120,178.6884)]
G=(120,78.22947)
g.add(Polygon([a for v in V for a in v],strokeColor=ink,strokeWidth=1,fillColor=color('#eaf4f3')))
for i,(x,y) in enumerate(V):
    a,b=V[i-1]
    for j in range(1,6):
        r=j/6
        c,d=V[i-2]
        g.add(Line(x*r+a*(1-r),y*r+b*(1-r),x*r+c*(1-r),y*r+d*(1-r),strokeColor=grey,strokeWidth=.45))
for i,(x,y) in enumerate(V):
    g.add(Circle(x,y,5.3,fillColor=teal,strokeColor=None))
    text(x,y+10 if i==2 else y-18,['(s, 0, 0)','(0, s, 0)','(0, 0, s)'][i],teal,11)
g.add(Circle(*G,5.8,fillColor=ochre,strokeColor=None))
g.add(Line(*G,248,137,strokeColor=ochre,strokeWidth=1))
g.add(Line(207,28,248,45,strokeColor=teal,strokeWidth=1))
text(364,152,'Largest optimized distance',ochre,14)
text(364,130,'(s/3, s/3, s/3)',ink,13)
text(364,110,'Equal probabilities',ink,11,'Helvetica')
text(364,62,'Smallest optimized distance',teal,14)
text(364,40,'(s, 0, 0) and permutations',ink,12)
text(364,20,'One positive probability',ink,11,'Helvetica')
renderSVG.drawToFile(g,str(File(__file__).with_name('budget.svg')))
