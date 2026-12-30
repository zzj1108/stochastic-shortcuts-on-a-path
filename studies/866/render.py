"""Recreate both papers and print 144 dpi page checksums. Run in this directory."""
from pathlib import Path
import pymupdf as pm
import re, os, hashlib, sys, io
from fontTools import subset
from fontTools.ttLib import TTFont
import logging
logging.getLogger('fontTools').setLevel(logging.ERROR)
root=Path(os.getenv('DEJAVU','/usr/share/fonts/truetype/dejavu'))
src={k:Path(k+'.md').read_text(encoding='utf-8').replace(r'p\*','p*') for k in ['ZH','EN']}
chars=''.join(src.values())+''.join(map(chr,range(32,127)))+'·₁₂₃′−→'
def cut(buf):
    ft=TTFont(io.BytesIO(buf),recalcTimestamp=False)
    a=subset.Subsetter(options=subset.Options(retain_gids=True));a.populate(text=chars);a.subset(ft)
    out=io.BytesIO();ft.save(out);return out.getvalue()
buf={j:cut((root/('DejaVuSans'+k+'.ttf')).read_bytes()) for j,k in [('Body',''),('Heavy','-Bold'),('Mono','Mono')]}
buf['Han']=cut(pm.Font('china-s').buffer)
fonts={k:pm.Font(fontbuffer=v)for k,v in buf.items()}
from functools import lru_cache
@lru_cache(None)
def pick(ch,f):
    n=ord(ch)
    for g in (f,'Body','Han'):
        if fonts[g].has_glyph(n):return g,fonts[g].glyph_advance(n)
    raise ValueError(ch)
def width(s,sz,f='Body'):return sz*sum(pick(c,f)[1]for c in s)
def draw(pg,x,y,s,sz,col,f='Body'):
    from itertools import groupby
    begin=x
    for key,v in groupby(s,key=lambda c:pick(c,f)[0]):
        t=''.join(v)
        if pg is not None:
            pg.insert_text((x,y),t,fontsize=sz,fontname=key,fontfile=None,color=col)
        x+=width(t,sz,key)
    if x>551:raise ValueError((s,begin,x))
def wrap(t,sz):
    parts=re.findall(r'[0-9]{1,3}(?:,[0-9]{3})+|[A-Za-z0-9₀-₉ᵢₚⱼ+−=≤≥×*′ᵀ²]+|.',t)
    lines=[];s=''
    for p in parts:
        if not s and p==' ':continue
        if s and width(s+p,sz)>470 and p[0] not in '.,。；，、：！？）。)]':
            if s[-1]in '（([':p=s[-1]+p;s=s[:-1]
            lines.append(s.rstrip());s=''
        s+=p
    if s.strip():lines.append(s.rstrip())
    return lines
blue=(.065,.17,.27);teal=(.01,.39,.40);ink=(.10,.16,.21);gray=(.28,.38,.43)
pale=(.935,.966,.968);line=(.77,.84,.86)
def display(pg,ss,y,sz):
    h=sz*1.51;end=y+len(ss)*h+11
    if pg:
        pg.draw_rect((50,y,545,end),color=None,fill=pale)
        pg.draw_rect((50,y,52,end),color=None,fill=teal)
        for i,s in enumerate(ss):
            f='Body'
            z=min(sz,468/width(s,1,f))
            draw(pg,63,y+5+h*(i+.75),s,z,blue,f)
    return end+7
def body(pg,idx,p,sz):
    title,rest=p.split('\n',1)
    start=99 if idx==0 else 85
    big=min(25 if idx==0 else 19,492/width(title,1,'Heavy'))
    draw(pg,50,start,title,big,blue,'Heavy')
    y=start+16
    ss=None
    for t in rest.splitlines():
        if t=='```':
            if ss is None:ss=[]
            else:y=display(pg,ss,y,sz*.99);ss=None
        elif ss is not None:ss.append(t)
        elif not t:continue
        elif t.startswith('## '):
            draw(pg,50,y+16,t[3:],15.8,teal,'Heavy');y+=28
        elif t.startswith('*'):
            draw(pg,50,y+11,t[1:-1],14,teal);y+=28
        elif t.startswith(('ChatGPT','Research, writing','Zijia')):
            draw(pg,50,y+7,t,9.3,gray);y+=14
            if not t.startswith('Zijia'):y+=13
        else:
            for u in wrap(t,sz):
                draw(pg,50,y+sz,u,sz,ink);y+=1.62*sz if label=="ZH" else 1.5*sz
            y+=7
    assert ss is None
    return y
def diagram(pg,idx,y):
    if idx not in (2,9,11,14):return
    top=y+10
    def node(x,h,name,dx=0,dy=-10):
        pg.draw_circle((x,h+top),3.4,color=blue,fill=blue)
        draw(pg,x+dx-width(name,11)/2,h+top+dy,name,11,ink)
    def link(x,h,v,k,aux=False):
        pg.draw_line((x,h+top),(v,k+top),color=teal if aux else blue,
                     width=1.65,dashes='[4 3]' if aux else None)
    def caption(x,h,s):
        draw(pg,x-width(s,11)/2,top+h,s,11,teal,'Heavy')
    pg.draw_line((50,top),(545,top),color=line,width=.7)
    if idx==2:
        for x,h,g,lab in [(126,45,272,'u'),(126,129,272,'v')]:
            node(x,h,lab,-16,4)
            for z in [g,448]:
                link(x,h,z,h if z==272 else (h-25 if h==45 else h+25))
        pts={'B_z':(272,45),'B_t':(448,20),'A_z':(272,129),'A_t':(448,154)}
        for a,b in [('B_z','A_t'),('B_t','A_z')]:
            link(*pts[a],*pts[b],True)
        for k,(x,h) in pts.items():node(x,h,k,0,(27 if x==272 else 18) if h>80 else (-21 if x==272 else -9))
        caption(362,55,'s(z)=t')
        caption(362,128,'s(t)=z')
    elif idx==9:
        import math
        for m,xx,n,marks in [(0,183,4,['0','1','2','3']),(1,408,2,['k','sk'])]:
            a=[(xx+54*math.cos(2*math.pi*j/n),86+54*math.sin(2*math.pi*j/n)) for j in range(n)]
            for i,(x,y) in enumerate(a):
                b,c=a[(i+1)%n]
                if n==2:
                    y+=-7 if i==0 else 7;c=y
                link(x,y,b,c)
                p=(.37*x+.63*b,.37*y+.63*c)
                dx=(b-x)/abs(complex(x-b,y-c));dy=(c-y)/abs(complex(x-b,y-c))
                for q in [-1,1]:link(*p,p[0]-6*dx+q*3*dy,p[1]-6*dy-q*3*dx)
            for i,(x,y) in enumerate(a):
                node(x,y,marks[i],-16 if x<xx-10 else 16 if x>xx+10 else 0,-10 if y<50 else 19 if y>120 else 4)
            caption(xx,90 if m==0 else 63,'4' if m==0 else '2')
        pg.draw_line((297,top+22),(297,top+149),color=line,width=.8)
    else:
        def row(y,xs,tag,n=9):
            draw(pg,50,top+y+4,tag,11,blue,'Heavy')
            for j in range(n):
                x=137+j*46
                pg.draw_rect((x-18,top+y-12,x+18,top+y+12),fill=teal if j in xs else pale,color=None)
                draw(pg,x-3.6,top+y+4,str(j),11,(1,1,1) if j in xs else gray,'Heavy')
        if idx==11:
            row(35,[0,4,5,7,8],'(3)')
            row(80,[0,1,2,3,4],'(4)')
            row(125,[0,1,5,6,7],'(5)')
        else:
            import math
            for x,shift in [(130,0),(300,1),(468,2)]:
                pts=[(x+56*math.sin(i*math.pi/6),86-56*math.cos(i*math.pi/6))for i in range(12)]
                for p,q in zip(pts,pts[1:]+pts[:1]):link(*p,*q)
                for i,(a,b) in enumerate(pts):
                    col=teal if (i-shift)%12 in [0,4,5,7,8] else line
                    pg.draw_circle((a,top+b),5.2,color=col,fill=col)
                caption(x,90,'i = '+str(shift))
for label,s in src.items():
    doc=pm.open()
    pages=re.split(r'^# ',s,flags=re.M)[1:]
    assert len(pages)==21
    toc=[]
    for idx,p in enumerate(pages):
        pg=doc.new_page(width=595,height=760)
        for k,fl in buf.items():
            if label=='ZH' or k!='Han':pg.insert_font(fontname=k,fontbuffer=fl)
        for x in (49,710):pg.draw_line((50,x),(545,x),color=line,width=.7)
        pg.draw_rect((50,30,57,37),fill=teal,color=None)
        draw(pg,64,37,'STUDY 866     /     MOORE GRAPHS',9,blue,'Heavy')
        draw(pg,453,37,'2026.12.31    '+label,9,gray)
        draw(pg,50,729,'Zijia Zhang     /     '+('研究稿  ·  未经同行评审' if label=='ZH' else 'Working paper  ·  Not peer reviewed'),8.9,gray)
        draw(pg,508,729,f'{idx+1:02d} / 21',9,teal,'Heavy')
        sz=16.4 if label=='ZH' else 14.5
        while body(None,idx,p,sz)>(516 if idx in (2,9,11,14) else 700):sz-=.1
        assert sz>=9.2,sz
        end=body(pg,idx,p,sz)
        diagram(pg,idx,end)
        toc.append([1,p.splitlines()[0],idx+1])
        print(label,idx+1,round(sz,2),round(end,2),file=sys.stderr)
    doc.set_toc(toc)
    doc.set_metadata({'title':pages[0].splitlines()[0],'author':'Zijia Zhang','subject':'Study 866 / AI-assisted working paper'})
    doc.save(label+'.pdf',no_new_id=True,garbage=4,deflate=True)
    doc.close()
    with pm.open(label+'.pdf') as out:
        for idx,pg in enumerate(out):
            assert '\ufffd' not in pg.get_text()
            pmx=pg.get_pixmap(dpi=144,alpha=False)
            print(label,idx+1,pmx.width,pmx.height,hashlib.sha256(pmx.samples).hexdigest())
