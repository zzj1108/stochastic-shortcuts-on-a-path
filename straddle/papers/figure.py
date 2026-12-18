"""Vector drawing of the two labelled layouts on a common scale."""
from reportlab.graphics.shapes import Drawing,Path,Line,Circle,String
from reportlab.graphics import renderSVG
from reportlab.lib.colors import HexColor
from pathlib import Path as File
import re
src=(File(__file__).resolve().parents[1]/"Numbers32.lean").read_text()
def x(k,i):
    return 51+409*int(re.search(r"def "+k+"abcd"[i]+r" : ℝ := (\d+)",src)[1])/10**42
ink=HexColor('#132f48')
g=Drawing(480,165)
for k,y,edges in [('H',102,[(0,1),(0,2),(0,3)]),('W',20,[(0,2),(0,3),(1,3)])]:
    g.add(String(9,y+6,k,fontName='Helvetica-Bold',fontSize=16,fillColor=ink))
    g.add(Line(51,y,460,y,strokeColor=ink,strokeWidth=1.4))
    for (a,b),height,color in zip(edges,[24,58,40] if k=='H' else [27,58,38],['#116c99','#b54a1a','#087b64']):
        p=Path(fillColor=None,strokeColor=HexColor(color),strokeWidth=1.8)
        l,r=x(k,a),x(k,b)
        p.moveTo(l,y)
        p.curveTo(l,y+height*1.32,r,y+height*1.32,r,y)
        g.add(p)
    for xx,lab in [(51,'0'),(460,'1')]+[(x(k,i),t) for i,t in enumerate('abcd')]:
        g.add(Circle(xx,y,2.6,strokeColor=None,fillColor=ink))
        g.add(String(xx,y-13,lab,fontName='Helvetica',fontSize=10.7,textAnchor='middle',fillColor=ink))
renderSVG.drawToFile(g,str(File(__file__).with_name('layouts.svg')))
