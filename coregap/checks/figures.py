"""Generate the two vector diagrams from endpoint data."""
from pathlib import Path
from itertools import permutations
from html import escape
out=Path(__file__).resolve().parents[1]/'papers'
ink,teal,rust,gray='#142e47','#006f68','#b2441a','#567081'
def start(w,h):
    return [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">',f'<rect width="{w}" height="{h}" rx="15" fill="#f1f6f8"/>']
def text(x,y,t,c=ink,s=22):
    rows.append(f'<text x="{x}" y="{y}" fill="{c}" font-size="{s}" font-family="DejaVu Sans" text-anchor="middle">{escape(t)}</text>')
def path(d,c=ink,k=3):
    rows.append(f'<path d="{d}" fill="none" stroke="{c}" stroke-width="{k}" stroke-linecap="round"/>')
def dot(x,y,c=ink):
    rows.append(f'<circle cx="{x}" cy="{y}" r="6" fill="{c}"/>')
def write(n):
    (out/n).write_text('\n'.join(rows+['</svg>'])+'\n')
rows=start(1000,236)
left,right=372,700
rows.append(f'<rect x="{left}" y="18" width="{right-left}" height="174" fill="#c4e9e1"/>')
for n,(a,b) in enumerate([(165,right),(245,862),(left,775)]):
    y=48+n*50
    text(48,y+8,'ABC'[n])
    path(f'M90 {y} H954',gray,1.6)
    path(f'M{a} {y} H{b}',ink,6)
    path(f'M{left} {y} H{right}',teal,7)
    dot(a,y);dot(b,y)
path(f'M{left} 176 V193 H{right} V176',teal,3)
text(left,219,'L',teal);text(right,219,'R',teal);text(536,219,'R − L',teal)
write('overlap.svg')
rows=start(1000,342)
for n,order in enumerate(permutations('ABC')):
    x=24+331*(n%3)
    y=111+166*(n//3)
    word='ABC'+''.join(order)
    j=[x+22+46*i+(19 if i>=3 else 0) for i in range(6)]
    rows.append(f'<rect x="{j[2]+5}" y="{y-80}" width="{j[3]-j[2]-10}" height="96" fill="#c4e9e1"/>')
    path(f'M{x} {y} H{x+292}',gray,2)
    for c,color in zip('ABC',[ink,teal,rust]):
        a,b=j[word.index(c)],j[word.rindex(c)]
        ht=26+(b-a)*0.30
        path(f'M{a} {y} C{a} {y-ht} {b} {y-ht} {b} {y}',color,3.7)
        dot(a,y,color);dot(b,y,color)
    text(x+146,y+41,word,ink,24)
write('orders.svg')
