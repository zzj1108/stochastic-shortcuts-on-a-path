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
    if idx not in (7,19):return
    top=y+6
    pg.draw_line((50,top),(545,top),color=line,width=.7)
    def center(x,y,t,sz=10,co=blue):
        draw(pg,x-width(t,sz,'Heavy')/2,y,t,sz,co,'Heavy')
    white=(1,1,1)
    ochre=(.69,.34,.12)
    if idx==7:
        for j,(row,apex,colors) in enumerate([('C','r','DFE'),('D','s','CFE')]):
            x=171+j*248
            pts=[(x-81,top+139),(x+81,top+139),(x,top+35)]
            for m,n in [(0,1),(1,2),(2,0)]:
                a,b=pts[m];c,d=pts[n]
                if j:a,b,c,d=c,d,a,b
                co=ochre if m==0 else teal
                pg.draw_line((a,b),(c,d),color=co,width=2)
                ex,ey=(a+c)*.5,(b+d)*.5
                ang=math.atan2(d-b,c-a)
                for z in [-.55,.55]:
                    pg.draw_line((ex,ey),(ex-9*math.cos(ang+z),ey-9*math.sin(ang+z)),color=co,width=2)
            for t,(a,b) in zip(['p','q',apex],pts):
                pg.draw_circle((a,b),12,color=blue,fill=blue)
                center(a,b+4,t,12,white)
            center(x,top+125,colors[0],12,ochre)
            center(x-61,top+88,colors[1],12,teal)
            center(x+61,top+88,colors[2],12,teal)
            center(x,top+173,'Row '+row,11)
    else:
        center(298,top+26,'ABC',13)
        for i,(u,a) in enumerate([('AB',1),('BC',4),('CA',7)]):
            cx=130+168*i
            pg.draw_line((298,top+32),(cx,top+61),color=line,width=1.5)
            pg.draw_rect((cx-28,top+61,cx+28,top+83),fill=teal,color=None)
            center(cx,top+76,u,11,white)
            for j in range(3):
                x=cx+(j-1)*49
                pg.draw_line((cx,top+83),(x,top+116),color=line,width=1.7)
                pg.draw_rect((x-22,top+116,x+22,top+143),fill=pale,color=None)
                center(x,top+133,u+'D'+str(a+j),9)
        center(298,top+174,'3 × 3 = 9',12,ochre)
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
        draw(pg,64,37,'STUDY 903     /     MOORE GRAPHS',9,blue,'Heavy')
        draw(pg,453,37,'2027.01.02    '+label,9,gray)
        draw(pg,50,729,'Zijia Zhang     /     '+('研究稿  ·  未经同行评审' if label=='ZH' else 'Working paper  ·  Not peer reviewed'),8.9,gray)
        draw(pg,508,729,f'{idx+1:02d} / 24',9,teal,'Heavy')
        sz=17.1 if label=='ZH' else 15.2
        while body(None,idx,p,sz)>(487 if idx==7 else 495 if idx==19 else 700):sz-=.1
        assert sz>=9.2,sz
        end=body(pg,idx,p,sz)
        diagram(pg,idx,end)
        toc.append([1,p.splitlines()[0],idx+1])
        print(label,idx+1,round(sz,2),round(end,2),file=sys.stderr)
    doc.set_toc(toc)
    doc.set_metadata({'title':pages[0].splitlines()[0],'author':'Zijia Zhang','subject':'Study 903 / AI-assisted working paper'})
    doc.save(label+'.pdf',no_new_id=True,garbage=4,deflate=True)
    doc.close()
    with pm.open(label+'.pdf') as out:
        for idx,pg in enumerate(out):
            assert '\ufffd' not in pg.get_text()
            pmx=pg.get_pixmap(dpi=144,alpha=False)
            print(label,idx+1,pmx.width,pmx.height,hashlib.sha256(pmx.samples).hexdigest())
