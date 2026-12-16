"""Schematics. Positions in the split drawing are deliberately separated."""
from pathlib import Path
fig=Path(__file__).resolve().parents[1]/'papers'
ink='#152f49'
teal='#00776e'
rust='#b34a29'
gray='#61778b'
def start(w,h):
    return [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">',f'<rect width="{w}" height="{h}" rx="14" fill="#f1f6f8"/>']
def text(x,y,t,color=ink,size=20,anchor='middle'):
    rows.append(f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" font-family="DejaVu Sans" text-anchor="{anchor}">{t}</text>')
def path(pts,c,k):
    rows.append(f'<path d="{pts}" fill="none" stroke="{c}" stroke-width="{k}" stroke-linecap="round"/>')
def finish(fn):
    (fig/fn).write_text('\n'.join(rows+['</svg>'])+'\n')
rows=start(1000,259)
for i in range(2):
    v=500*i
    text(v+25,34,'AB'[i],ink,23)
    path(f'M {v+30} 178 h 440',gray,3)
    x,y=(v+135,v+370) if i==0 else (v+99,v+408)
    a,b,c,d=[j+v for j in [99,178,316,408]]
    for j,k,h,col in [(a,c,116,teal),(b,d,88,rust),(x,y,177,ink)]:
        path(f'M{j} 178 C{j} {178-h} {k} {178-h} {k} 178',col,5)
    for j,t in [(a,'a'),(b,'b'),(c,'c'),(d,'d')]+([(x,'x'),(y,'y')] if not i else []):
        rows.append(f'<circle cx="{j}" cy="178" r="6.5" fill="{ink}"/>')
        text(j,208,t,ink,22)
    if not i:
        for j,k,name in [(a,x,'s'),(y,d,'t')]:
            path(f'M{j} 218 v 5 H{k} v -5',teal,2)
            text((j+k)/2,244,name,teal,18)
    else:
        text(750,240,'x = a      y = d',teal,18)
path('M 500 22 v 215','#cbd9de',2)
finish('fusion.svg')
rows=start(1000,292)
text(36,40,'I',ink,24)
text(525,40,'II',ink,24)
path('M 500 25 v 240','#cbd9de',2)
for i in range(2):
    q=500*i
    path(f'M{q+48} 207 h 405',gray,3)
    a,b,c,d=[q+j for j in [105,169,311,395]]
    nodes=[a,b,c,d]
    for j,k,col,h in [(a if not i else b,c,teal,116),(b if not i else a,d,ink,195)]:
        path(f'M{j} 207 C{j} {207-h} {k} {207-h} {k} 207',col,5)
    path(f'M{a} 207 H{b}',rust,6)
    text((a+b)/2,196,'s',rust,20)
    for j,t in zip(nodes,'axcd' if not i else 'xacd'):
        rows.append(f'<circle cx="{j}" cy="207" r="7" fill="{ink}"/>')
        text(j,240,t,ink,24)
    text(q+250,273,'x = a + s' if not i else 'x = a − s',rust,20)
finish('sites.svg')
