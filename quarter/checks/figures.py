"""Draw the two optimizing layouts to scale using the certified centres."""
from pathlib import Path
out=Path(__file__).resolve().parents[1]/'papers'
a,b,c,d=[v/10**12 for v in (174770954648,281288827615,681191163258,832688881121)]
N,T,R,G='#142e47','#00766c','#b6491e','#536d80'
def start(w,h):
    return [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">']
def label(x,y,t,size=23,color=N):
    return f'<text x="{x}" y="{y}" text-anchor="middle" font-family="DejaVu Sans" font-size="{size}" fill="{color}">{t}</text>'
def path(x,y,z,h,color):
    return f'<path d="M{x},{y} C{x},{y-h} {z},{y-h} {z},{y}" stroke="{color}" stroke-width="4.5" fill="none"/>'
def axis(x,y,z):
    return f'<path d="M{x},{y} H{z} M{x},{y-7} v14 M{z},{y-7} v14" stroke="{N}" stroke-width="3"/>'
def dot(x,y):
    return f'<circle cx="{x}" cy="{y}" r="6.7" fill="{N}" stroke="white" stroke-width="1.3"/>'
def save(name,L):
    (out/name).write_text('\n'.join(L+['</svg>','']),encoding='utf-8')
L=start(1000,356)
for flip,y in [(False,124),(True,310)]:
    L.append(label(45,y-16,'R(W)' if flip else 'W',24,T))
    X=[100+860*(1-x if flip else x) for x in (a,b,c,d)]
    L.extend([axis(100,y,960),label(100,y+31,'0',20,G),label(960,y+31,'1',20,G)])
    for i,j,h,color in [(0,3,146,N),(0,2,88,T),(1,3,57,R)]:
        L.append(path(X[i],y,X[j],h,color))
    for x,s in zip(X,'abcd'):
        L.extend([dot(x,y),label(x,y+32,('1−' if flip else '')+s,22)])
save('orbit.svg',L)
L=start(1000,360)
for t,w in enumerate(['ABC','ACB','BAC','BCA','CAB','CBA']):
    x=16+500*(t%2)
    y=84+120*(t//2)
    L.append(label(x+38,y-15,w,23,T if t<4 else R))
    X=[x+104+69*i for i in range(6)]
    L.append(axis(X[0]-19,y,X[5]+19))
    for i,j in enumerate('ABC'):
        L.extend([path(X[i],y,X[3+w.index(j)],(97,63,31)[i],(N,T,R)[i])])
    for p,s in zip(X,'ABC'+w):
        L.extend([dot(p,y),label(p,y+25,s,18)])
save('six.svg',L)
