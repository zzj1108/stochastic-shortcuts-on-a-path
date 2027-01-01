"""Recreate both papers and print 144 dpi page checksums. Run in this directory."""
from pathlib import Path
import pymupdf as pm
import math, re, os, hashlib, sys, io
from fontTools import subset
from fontTools.ttLib import TTFont
import logging
logging.getLogger('fontTools').setLevel(logging.ERROR)
root=Path(os.getenv('DEJAVU','/usr/share/fonts/truetype/dejavu'))
src={k:Path(k+'.md').read_text(encoding='utf-8').replace(r'p\*','p*') for k in ['ZH','EN']}
chars='≠'+''.join(src.values())+''.join(map(chr,range(32,127)))+'·₁₂₃′−→周期…σ×ᵢⱼₖ'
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
        f='Mono' if len(ss)>1 and '   ' in ss[0] else 'Body'
        mono=min(sz,468/max(width(v,1,f) for v in ss))
        for i,s in enumerate(ss):
            z=mono if f=="Mono" else min(sz,468/width(s,1,f))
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
    if idx not in (6,16):return
    top=y+10
    pg.draw_line((50,top),(545,top),color=line,width=.7)
    def centered(x,y,t,sz=10,co=blue):
        draw(pg,x-width(t,sz,'Heavy')/2,y,t,sz,co,'Heavy')
    if idx==6:
        pts=[(110,top+80),(297,top+80),(484,top+80)]
        for j,col in enumerate([teal,blue]):
            p,q=pts[j:j+2]
            pg.draw_line(p,q,color=col,width=2)
            title=(['相同行集','相同列集']if label=='ZH'else ['Equal row set','Equal column set'])[j]
            centered((p[0]+q[0])/2,top+61,title,10,col)
        for j,(x,v) in enumerate(pts):
            pg.draw_circle((x,v),20,color=blue,fill=pale)
            centered(x,v+4,'H'+str(j+1),12)
            centered(x,v+46,'t = '+str([1,2,1][j]),11,teal)
    else:
        root=(297,top+21)
        ends=[(105,top+126),(297,top+126),(489,top+126)]
        for j,p in enumerate(ends):
            c=teal if j<2 else blue
            pg.draw_line(root,p,color=c,width=1.9)
            centered(p[0],p[1]+23,'p'+str(j+1)+'  /  S'+str(1+(j==2)),10,c)
        pg.draw_line(ends[1],ends[2],color=gray,width=1.5,dashes='[4 3] 0')
        pg.draw_bezier(ends[0],(160,top+64),(434,top+64),ends[2],color=gray,width=1.5,dashes='[4 3] 0')
        for j,p in enumerate(ends):
            pg.draw_circle(p,5,color=None,fill=teal if j<2 else blue)
        pg.draw_circle(root,12,fill=blue,color=blue)
        centered(297,top+24,'z',10,(1,1,1))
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
        draw(pg,64,37,'STUDY 894     /     MOORE GRAPHS',9,blue,'Heavy')
        draw(pg,453,37,'2027.01.02    '+label,9,gray)
        draw(pg,50,729,'Zijia Zhang     /     '+('研究稿  ·  未经同行评审' if label=='ZH' else 'Working paper  ·  Not peer reviewed'),8.9,gray)
        draw(pg,508,729,f'{idx+1:02d} / 24',9,teal,'Heavy')
        sz=16.4 if label=='ZH' else 14.5
        while body(None,idx,p,sz)>(516 if idx in (6,16) else 700):sz-=.1
        assert sz>=9.2,sz
        end=body(pg,idx,p,sz)
        diagram(pg,idx,end)
        toc.append([1,p.splitlines()[0],idx+1])
        print(label,idx+1,round(sz,2),round(end,2),file=sys.stderr)
    doc.set_toc(toc)
    doc.set_metadata({'title':pages[0].splitlines()[0],'author':'Zijia Zhang','subject':'Study 894 / AI-assisted working paper'})
    doc.save(label+'.pdf',no_new_id=True,garbage=4,deflate=True)
    doc.close()
    with pm.open(label+'.pdf') as out:
        for idx,pg in enumerate(out):
            assert '\ufffd' not in pg.get_text()
            pmx=pg.get_pixmap(dpi=144,alpha=False)
            print(label,idx+1,pmx.width,pmx.height,hashlib.sha256(pmx.samples).hexdigest())
