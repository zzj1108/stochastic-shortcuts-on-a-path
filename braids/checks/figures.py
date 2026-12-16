"""Reproduce both manuscript illustrations with Python 3."""
from pathlib import Path
out=Path(__file__).resolve().parents[1]/'papers'
ink='#16364d'
teal='#00736c'
rust='#ad491e'
gray='#6a8092'
def text(x,y,s,size=18,color=ink,weight='normal',anchor='middle'):
    return f'<text font-family="DejaVu Sans" x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" fill="{color}" text-anchor="{anchor}">{s}</text>'
def write(name,w,h,parts):
    (out/(name+'.svg')).write_text(f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">\n'+'\n'.join(parts)+'\n</svg>\n',encoding='utf8')
p=[]
for u,label,sites,pairs,letters in [
    (0,'H₀',[.20097487143,.68466824089,.78652335620,.85856097976],[(0,3),(0,2),(0,1)],'axyz'),
    (480,'B₀',[.17307301117,.29280389301,1-.29280389301,1-.17307301117],[(0,3),(0,2),(1,3)],'abcd')]:
    left=u+28
    Y=139
    p.append(f'<rect x="{u+2}" y="2" width="466" height="186" fill="#f2f6f8" rx="10"/>')
    p.append(text(left,36,label,25,ink,'bold','start'))
    p.append(f'<path d="M{left},{Y}h414" stroke="{gray}" stroke-width="4"/>')
    p.extend([text(left,Y+30,0,18,gray),text(left+414,Y+30,1,18,gray)])
    S=[round(left+414*s,4) for s in sites]
    for (i,j),k,c in zip(pairs,[145,98,54],[ink,teal,rust]):
        x,y=S[i],S[j]
        p.append(f'<path d="M{x},{Y} C{x},{Y-k} {y},{Y-k} {y},{Y}" fill="none" stroke="{c}" stroke-width="4"/>')
    for i,x in enumerate(S):
        p.append(f'<circle cx="{x}" cy="{Y}" r="6.1" fill="{ink}"/>')
        p.append(text(x,Y+30,letters[i],21,ink,'bold'))
    if u==0: p.append(f'<circle cx="{S[0]}" cy="{Y}" r="11" fill="none" stroke="{teal}" stroke-width="2"/>')
write('layouts',950,190,p)
p=['<rect x="0" y="0" width="920" height="248" rx="12" fill="#f2f6f8"/>']
p += [text(226,34,'w(s)',22,teal,'bold'),text(689,28,'2 min(w(s), w(1−t))',20,teal,'bold')]
p.append(f'<path d="M42,193H417 M88,53V204" stroke="{gray}" stroke-width="2"/>')
p.append(f'<path d="M88,193 L228,63 L368,193 Z" fill="#d6eeeb"/>')
p.append(f'<path d="M42,193 H88 L228,63 L368,193 H417" fill="none" stroke="{teal}" stroke-width="4"/>')
p.append(f'<path d="M88,63H228V193" fill="none" stroke="{gray}" stroke-dasharray="6 5" stroke-width="1.6"/>')
p.extend([text(88,222,'b'),text(368,222,'m'),text(228,222,'(b+m)/2'),text(57,68,'e/2')])
for j in range(25):
    f=j/25
    size=160*(1-f)
    color='rgb('+','.join(str(round(a*(1-f)+b*f)) for a,b in [(214,0),(238,115),(235,108)])+')'
    p.append(f'<rect x="{688-size/2}" y="{121-size/2}" width="{size}" height="{size}" fill="{color}"/>')
p.extend([text(688,129,'e',19,'white','bold'),text(608,224,'b'),text(768,224,'m'),text(589,207,'b'),text(589,49,'m'),text(802,221,'s',20,teal),text(545,125,'1−t',19,teal)])
write('fold',920,248,p)
