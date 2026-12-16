"""Use the five formally enclosed rational centres in the diagrams."""
from audit import nodes, root
out=root/'papers'
ns=list(nodes())
navy='#173852'
teal='#007569'
rust='#b34e21'
col=[rust,teal,navy,'#745399']
def text(x,y,label,color=navy,size=22,align='middle'):
    return f'<text x="{x}" y="{y}" text-anchor="{align}" fill="{color}" font-family="DejaVu Sans" font-size="{size}">{label}</text>'
def line(x,y,u,v,colour,width):
    return f'<path d="M{x},{y}L{u},{v}" fill="none" stroke="{colour}" stroke-width="{width}"/>'
def dot(x,y,colour):
    return f'<circle cx="{x}" cy="{y}" r="8" fill="{colour}" stroke="#fff" stroke-width="2"/>'
def save(name,h,L):
    (out/name).write_text(f'<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="{h}" viewBox="0 0 1000 {h}">\n'+'\n'.join(L)+'\n</svg>\n')
L=[]
for n in range(-4,5,2):
    y=221-46*n
    L.extend([line(92,y,885,y,navy if n==0 else '#c4d3da',2 if n==0 else 1.5),
              text(66,y+8,str(n).replace('-','−'),navy,22,'end')])
for i,(p,z) in enumerate(ns):
    x=92+198*i
    L.extend([line(x,37,x,405,'#c4d3da',1.4),text(x,444,f'{float(p):.3f}')])
L.append(text(955,443,'p'))
for k,c in enumerate(col):
    pos=[(92+198*i,221-46000*float(z[k]-ns[2][1][k])) for i,(p,z) in enumerate(ns)]
    for a,b in zip(pos,pos[1:]):L.append(line(*a,*b,c,4))
    for x,y in pos:L.append(dot(x,y,c))
    L.append(text(923,pos[-1][1]+9,'abcd'[k],c,30))
save('motion.svg',462,L)
v=[46+908*float(x) for x in ns[2][1]]
L=[line(46,158,954,158,navy,3)]
for i,j,h,c in [(0,3,186,navy),(0,2,116,teal),(1,3,67,rust)]:
    x,y=v[i],v[j]
    L.append(f'<path d="M{x},158 C{x},{158-h} {y},{158-h} {y},158" stroke="{c}" fill="none" stroke-width="5"/>')
for i,x in enumerate(v):
    L.extend([dot(x,158,navy),text(x,197,'abcd'[i],navy,27)])
for x,s in [(46,'0'),(954,'1')]:L.extend([line(x,151,x,165,navy,3),text(x,196,s)])
save('sites.svg',210,L)
