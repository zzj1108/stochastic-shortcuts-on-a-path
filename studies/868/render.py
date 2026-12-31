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
chars=''.join(src.values())+''.join(map(chr,range(32,127)))+'·₁₂₃′−→周期…σ×'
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
    if idx not in (2,6,8,9,18):return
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
        pts={'B_k':(272,45),'B_t':(448,20),'A_k':(272,129),'A_t':(448,154)}
        for a,b in [('B_k','A_t'),('B_t','A_k')]:
            link(*pts[a],*pts[b],True)
        for k,(x,h) in pts.items():node(x,h,k,0,(27 if x==272 else 18) if h>80 else (-21 if x==272 else -9))
        caption(362,55,'s(k)=t')
        caption(362,128,'s(t)=k')
    elif idx==6:
        pts={0:(112,48),1:(368,48),2:(226,48),3:(482,48),7:(169,138),5:(425,138),4:(169,95),6:(425,95)}
        for u,v in [(0,2),(0,7),(2,7),(1,3),(1,5),(3,5),(0,4),(2,4),(1,6),(3,6)]:
            link(*pts[u],*pts[v],(4 in [u,v] or 6 in [u,v]))
        for k,(x,t) in pts.items():
            node(x,t,str(k),0,(-9 if k<4 else 18) if k not in [4,6] else -10)
        caption(169,24,'{0, 2, 7}');caption(425,24,'{1, 3, 5}')
    elif idx==8:
        pts=[(123,64),(236,64),(353,64),(468,64)]
        for j in range(3):link(*pts[j],*pts[j+1])
        for j,(a,b) in enumerate(pts):
            v=['r','t','w','z'][j]
            node(a,b,v)
            link(a,67,a,116,True)
            caption(a,136,['LH','L','LH','L'][j]+'  ×')
        caption(294,25,'σ')
    elif idx==9:
        S=[(227,53),(368,53),(368,142),(227,142)]
        R=[(98,28),(496,28),(496,165),(98,165)]
        for i in range(4):link(*S[i],*S[(i+1)%4]);link(*S[i],*R[i],True)
        for i in range(4):
            for (a,b),name in [(S[i],'Y'+str(i)),(R[i],'X'+str((i-1)%4))]:
                pg.draw_circle((a,b+top),16,color=teal,fill=pale)
                caption(a,b+4,name)
    elif idx==18:
        for i in range(3,15):
            x=81+39*(i-3)
            caption(x,30,str(i))
            for j in range(7):
                col=teal if j<6 else (line if i in (4,6,8,12) else blue)
                pg.draw_circle((x,top+50+15*j),4.4,color=col,fill=col if col!=line else None)
        caption(295,170,'m = 3 … 14')
for label,s in src.items():
    doc=pm.open()
    pages=re.split(r'^# ',s,flags=re.M)[1:]
    assert len(pages)==25
    toc=[]
    for idx,p in enumerate(pages):
        pg=doc.new_page(width=595,height=760)
        for k,fl in buf.items():
            if label=='ZH' or k!='Han':pg.insert_font(fontname=k,fontbuffer=fl)
        for x in (49,710):pg.draw_line((50,x),(545,x),color=line,width=.7)
        pg.draw_rect((50,30,57,37),fill=teal,color=None)
        draw(pg,64,37,'STUDY 868     /     MOORE GRAPHS',9,blue,'Heavy')
        draw(pg,453,37,'2026.12.31    '+label,9,gray)
        draw(pg,50,729,'Zijia Zhang     /     '+('研究稿  ·  未经同行评审' if label=='ZH' else 'Working paper  ·  Not peer reviewed'),8.9,gray)
        draw(pg,508,729,f'{idx+1:02d} / 25',9,teal,'Heavy')
        sz=16.4 if label=='ZH' else 14.5
        while body(None,idx,p,sz)>(516 if idx in (2,6,8,9,18) else 700):sz-=.1
        assert sz>=9.2,sz
        end=body(pg,idx,p,sz)
        diagram(pg,idx,end)
        toc.append([1,p.splitlines()[0],idx+1])
        print(label,idx+1,round(sz,2),round(end,2),file=sys.stderr)
    doc.set_toc(toc)
    doc.set_metadata({'title':pages[0].splitlines()[0],'author':'Zijia Zhang','subject':'Study 868 / AI-assisted working paper'})
    doc.save(label+'.pdf',no_new_id=True,garbage=4,deflate=True)
    doc.close()
    with pm.open(label+'.pdf') as out:
        for idx,pg in enumerate(out):
            assert '\ufffd' not in pg.get_text()
            pmx=pg.get_pixmap(dpi=144,alpha=False)
            print(label,idx+1,pmx.width,pmx.height,hashlib.sha256(pmx.samples).hexdigest())
