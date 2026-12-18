"""Probability windows and a representative canonical layout. ReportLab."""
from pathlib import Path as File
from reportlab.graphics.shapes import Drawing,Line,Polygon,Path,Circle,String,Rect
from reportlab.graphics import renderSVG
from reportlab.lib.colors import HexColor as color
ink=color('#132f48')
teal=color('#006f69')
ochre=color('#a04515')
blue=color('#1b6192')
g=Drawing(495,182)
def text(x,y,s,c=ink,w=11,font="Helvetica-Bold"):
    g.add(String(x,y,s,fontName=font,fontSize=w,fillColor=c,textAnchor="middle"))
text(118,162,'Common reference rate r',teal,12)
g.add(Line(19,126,218,126,strokeColor=teal,strokeWidth=3))
for x,t in [(19,'0.24'),(118.5,'0.25'),(218,'0.26')]:
    g.add(Circle(x,126,4,fillColor=teal,strokeColor=None))
    text(x,140,t,ink,10)
for x in [25,212]:g.add(Line(159,120,x,94,strokeColor=ink,strokeWidth=.65,strokeDashArray=[3,3]))
g.add(Circle(159,126,4,fillColor=ochre,strokeColor=None))
g.add(Rect(25,40,187,54,fillColor=color('#e3f2f0'),strokeColor=None))
for y,x,t,c in [(84,51,'A',blue),(67,139,'B',teal),(50,193,'C',ochre)]:
    g.add(Line(25,y,212,y,strokeColor=ink,strokeWidth=.5))
    g.add(Circle(x,y,4,fillColor=c,strokeColor=None))
    text(13,y-3,t,c,10)
for x,t in [(25,'-1'),(118.5,'0'),(212,'+1')]:text(x,26,t,ink,10)
text(118,7,'Offset from r in units of 0.00000001',ink,10)
g.add(Line(235,9,235,172,strokeColor=color('#c7dad9'),strokeWidth=.7))
text(365,162,'Canonical layout',teal,12)
text(365,140,'a < b < c < d     and     b - a < d - c',ink,11,'Helvetica')
x=[248+222*t for t in (.174770954648,.281288827615,.681191163258,.832688881121)]
g.add(Line(248,65,470,65,strokeColor=ink,strokeWidth=1.6))
for i,j,h,c in [(0,2,29,blue),(0,3,62,ochre),(1,3,43,teal)]:
    p=Path(strokeColor=c,strokeWidth=2,fillColor=None)
    p.moveTo(x[i],65)
    p.curveTo(x[i],65+h*4/3,x[j],65+h*4/3,x[j],65)
    g.add(p)
for i,t in enumerate(x):
    g.add(Circle(t,65,2.7,strokeColor=None,fillColor=ink))
    text(t,47,'abcd'[i],ink,11)
for i,(s,c) in enumerate([('A    ac',blue),('B    bd',teal),('C    ad',ochre)]):
    text(282+78*i,19,s,c,11)
renderSVG.drawToFile(g,str(File(__file__).with_name('tube.svg')))
