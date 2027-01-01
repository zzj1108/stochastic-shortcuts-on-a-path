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
        for j,x0 in enumerate((168,417)):
            cy=top+87
            title=(['格边','已占用的端点对'] if label=='ZH' else ['Grid edges','Occupied pairs'])[j]
            centered(x0,top+18,title,11)
            pts=[(x0+s*55,cy+t*36) for t in [-1,1] for s in [-1,1]]
            if j:
                for i,p in enumerate(pts):
                    for q in pts[:i]:pg.draw_line(p,q,color=blue,width=1.4,dashes='[4 2] 0')
            else:
                for p in pts:pg.draw_line((x0,cy),p,color=teal,width=1.6)
                pg.draw_circle((x0,cy),12,color=blue,fill=blue)
                centered(x0,cy+3,'z',10,(1,1,1))
            for i,p in enumerate(pts):
                pg.draw_circle(p,5,color=teal,fill=teal)
                centered(p[0],p[1]+(19 if i>1 else -12),'p'+str(i+1),10)
    else:
        for j,(x,title) in enumerate(zip([128,297,466],['Q(m,H)','m + n','2 min(m,r)'])):
            pg.draw_rect((x-76,top+31,x+76,top+116),color=line,fill=pale)
            t=(['端点','格点重数','中间点'] if label=='ZH' else ['Endpoint','Cell counts','Middle'])[j]
            centered(x,top+56,t,11,teal)
            centered(x,top+92,title,13)
        for x in (212,381):
            pg.draw_line((x-18,top+74),(x+18,top+74),color=teal,width=1.5)
            pg.draw_polyline([(x+12,top+70),(x+18,top+74),(x+12,top+78)],color=teal,width=1.5)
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
        draw(pg,64,37,'STUDY 893     /     MOORE GRAPHS',9,blue,'Heavy')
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
    doc.set_metadata({'title':pages[0].splitlines()[0],'author':'Zijia Zhang','subject':'Study 893 / AI-assisted working paper'})
    doc.save(label+'.pdf',no_new_id=True,garbage=4,deflate=True)
    doc.close()
    with pm.open(label+'.pdf') as out:
        for idx,pg in enumerate(out):
            assert '\ufffd' not in pg.get_text()
            pmx=pg.get_pixmap(dpi=144,alpha=False)
            print(label,idx+1,pmx.width,pmx.height,hashlib.sha256(pmx.samples).hexdigest())
