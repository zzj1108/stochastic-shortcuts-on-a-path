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
chars=''.join(src.values())+''.join(map(chr,range(32,127)))+'·₁₂₃′−'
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
    if idx not in (4,8,21):return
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
    if idx==4:
        import math
        pts={}
        for i,(outer,inner) in enumerate(zip("ixuqr","svklp")):
            t=-math.pi/2+i*2*math.pi/5
            for key,r in ((outer,1),(inner,.48)):
                pts[key]=(294+r*178*math.cos(t),87+r*66*math.sin(t))
        for a,b in ('ix','ir','is','xu','xv','rp','rq','sk','sl','uq','vp','uk','pk','vl','ql'):
            link(*pts[a],*pts[b],a in 'uvpqkl' and b in 'uvpqkl')
        for key,(x,h) in pts.items():
            pg.draw_circle((x,h+top),9,fill=(1,1,1),color=blue,width=1)
            draw(pg,x-width(key,11,'Heavy')/2,h+top+3.6,key,11,ink,'Heavy')
    elif idx==8:
        for v in [0,1,2]:
            h=22+v*59
            link(105,81,270,h)
            for j in range(8):
                w=h+6*(j-3.5)
                link(270,h,440,w,True)
                pg.draw_circle((440,w+top),2.4,color=teal,fill=teal)
            node(270,h,['1','2','d'][v],0,-9)
        node(105,81,'F')
        caption(100,123,'a')
        caption(486,85,'8d')
        caption(261,117,'…')
    else:
        for x,n,t in [(35,7143499,'859'),(70,11938333,'860'),(105,12504374,'861'),(140,12650340,'862')]:
            caption(88,x+4,t)
            pg.draw_rect((131,top+x-6,421,top+x+6),fill=pale,color=None)
            pg.draw_rect((131,top+x-6,131+n*290/12650340,top+x+6),fill=teal if t=='862' else gray,color=None)
            caption(482,x+4,format(n,','))
        caption(277,12,'W')

for label,s in src.items():
    doc=pm.open()
    pages=re.split(r'^# ',s,flags=re.M)[1:]
    assert len(pages)==24
    toc=[]
    for idx,p in enumerate(pages):
        pg=doc.new_page(width=595,height=760)
        for k,fl in buf.items():
            if label=='ZH' or k!='Han':pg.insert_font(fontname=k,fontbuffer=fl)
        for x in (49,710):pg.draw_line((50,x),(545,x),color=line,width=.7)
        pg.draw_rect((50,30,57,37),fill=teal,color=None)
        draw(pg,64,37,'STUDY 862     /     MOORE GRAPHS',9,blue,'Heavy')
        draw(pg,453,37,'2026.12.31    '+label,9,gray)
        draw(pg,50,729,'Zijia Zhang     /     '+('研究稿  ·  未经同行评审' if label=='ZH' else 'Working paper  ·  Not peer reviewed'),8.9,gray)
        draw(pg,508,729,f'{idx+1:02d} / 24',9,teal,'Heavy')
        sz=16.4 if label=='ZH' else 14.5
        while body(None,idx,p,sz)>(516 if idx in (4,8,21) else 700):sz-=.1
        assert sz>=9.2,sz
        end=body(pg,idx,p,sz)
        diagram(pg,idx,end)
        toc.append([1,p.splitlines()[0],idx+1])
        print(label,idx+1,round(sz,2),round(end,2),file=sys.stderr)
    doc.set_toc(toc)
    doc.set_metadata({'title':pages[0].splitlines()[0],'author':'Zijia Zhang','subject':'Study 862 / AI-assisted working paper'})
    doc.save(label+'.pdf',no_new_id=True,garbage=4,deflate=True)
    doc.close()
    with pm.open(label+'.pdf') as out:
        for idx,pg in enumerate(out):
            assert '\ufffd' not in pg.get_text()
            pmx=pg.get_pixmap(dpi=144,alpha=False)
            print(label,idx+1,pmx.width,pmx.height,hashlib.sha256(pmx.samples).hexdigest())
