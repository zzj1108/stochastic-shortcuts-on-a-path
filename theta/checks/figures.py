"""Vector diagrams regenerated with Python only."""
from pathlib import Path
out=Path(__file__).resolve().parents[1]/'papers'
ink='#142e47'
teal='#006f68'
rust='#a23f1a'
muted='#658098'
bg='#f0f5f8'
def text(x,y,t,size=19,color=ink,weight='normal',anchor='middle'):
    return f'<text font-family="DejaVu Sans" fill="{color}" x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}">{t}</text>'
def path(d,color=ink,w=3):
    return f'<path d="{d}" stroke="{color}" stroke-width="{w}" fill="none" stroke-linecap="round"/>'
def spot(x,y,c=ink,r=7):
    return f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>'
def write(name,w,h,p):
    (out/(name+'.svg')).write_text(f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">\n<rect width="{w}" height="{h}" fill="{bg}" rx="14"/>\n'+'\n'.join(p)+'\n</svg>\n',encoding='utf8')
p=[]
for off,label,X in [(0,'B',[.175,.295,.705,.825]),(505,'A',[.175,.264,.674,.825])]:
    T=[round(off+33+435*x,5) for x in X]
    p+=[text(off+39,39,label,26,teal,'bold'),path(f'M{off+33},148 h435',muted,4)]
    for i,j,k,c in [(0,3,155,ink),(0,2,102,teal),(1,3,78,rust)]:
        x,y=T[i],T[j]
        p.append(path(f'M{x},148 C{x},{148-k} {y},{148-k} {y},148',c,4))
    for i,(x,site) in enumerate(zip(T,('a','b','c','d'))):
        p.extend([spot(x,148),text(x,179,site if i in [0,3] or not off else site+'−t',20,ink,'bold')])
    for i,l in enumerate(['L','M','R'] if off==0 else ['L−t','M','R+t']):
        x,y=T[i],T[i+1]
        p.extend([path(f'M{x},195 v8 H{y} v-8',muted,1.7),text((x+y)/2,229,l,17,teal if i==0 else rust if i==2 else ink,'bold')])
p.append(path('M502,30V218','#c4d2de',2))
write('motion',1005,246,p)
p=[path('M42,126 H231',muted,5),path('M675,126 H866',muted,5),path('M231,126H675',ink,5)]
for dy,c in [(-121,teal),(121,rust)]: p.append(path(f'M231,126 C292,{126+dy} 614,{126+dy} 675,126',c,5))
p.extend([spot(231,126),spot(675,126),spot(42,126,muted,5),spot(866,126,muted,5),
          text(42,157,'0'),text(866,157,'1'),text(201,110,'a = c',21,ink,'bold'),text(705,110,'b = d',21,ink,'bold'),
          text(112,115,'X',20,muted),text(797,115,'Y',20,muted),text(453,24,'L',21,teal,'bold'),text(453,117,'M',21,ink,'bold'),text(453,244,'R',21,rust,'bold')])
write('parallel',908,258,p)
