#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([稀疏线族中的两种关联计数],[Two incidence bounds for sparse line families])
  set document(title:if zh {"稀疏线族中的两种关联计数"} else {"Two incidence bounds for sparse line families"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXXI  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 19 日],[WORKING MANUSCRIPT   /   19 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(12.6pt,13.1pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(0.80em,0.63em),justify:true,spacing:0.86em)
  show math.equation.where(block:true): set block(above:0.85em,below:0.85em)
  let sub(c,e)=block(above:14pt,below:10pt,inset:(top:6pt,bottom:4pt),sans(b(c,e),sz:12.7pt))
  let top(i,c,e) = block(above:0pt,below:19pt, [#sans(i,sz:17pt)#h(12pt)#sans(b(c,e),sz:17.4pt,color:deep)])
  let boxy(it)=block(width:100%,fill:rgb("#edf6f5"),stroke:(left:2.4pt+teal),inset:(x:12pt,y:10pt),above:12pt,below:12pt,it)
  let tab(n,..items) = block(width:100%,above:12pt,below:12pt,{
    set text(size:b(13pt,13pt))
    table(columns:n,inset:9pt,align:center+horizon,stroke:(x,y)=>(bottom:.45pt+linecol),fill:(x,y)=>if y==0 {rgb("#e1f0ee")},..items)
  })
  let note(body)=block(above:7pt,below:10pt,inset:(top:7pt),text(size:b(11.8pt,12pt),fill:teal,body))
  let code(body)=text(font:"DejaVu Sans Mono",size:11.1pt,fill:teal,body)
  let repo="https://github.com/zzj1108/stochastic-shortcuts-on-a-path/"
  let prior(n)=link(repo+"blob/main/papers/"+n+".md",text(fill:teal,b([第 #n 篇],[Paper #n])))
  [
  #sans(b([组合数学  /  网络优化   ·   第 131 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 131]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([假设存在 57 度直径二摩尔图。以 400 点独立集为顶点、交换 57 点为边。第 101 篇在特定的 57 邻集情形中给出一个七阶平面。我们需要在其中控制两类例外点。],[Consider independent sets of size 400 in a hypothetical degree-57 Moore graph of diameter two. Join two sets when each loses 57 points to the other. Paper 101 gives a plane of order seven in the common-deletion case with 57 neighbors. Two kinds of exceptions matter there.])
#sub([主要结论],[Result])
#b([在任意有限点线系统中，若两点至多共一线且两线至多交于一点，则选取至多 24 条线时，至少落在其中七条线上的点至多四个。选取至多九条线时，至少落在其中四条线上的点至多六个。],[In a finite incidence system with at most one line per pair of points and at most one point per pair of lines, at most four points meet seven or more of 24 selected lines. At most six points meet four or more of nine selected lines. Both bounds allow fewer selected lines.])
#boxy(align(center,[$ sum_l r_l (r_l - 1) <= n(n-1) $]))
#note(b([前置结果],[Background]) + [  ] + prior("101") + [ · ] + prior("130"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([取任意 n 个点，以 r 表示一条选定线上的入选点数。逐线计数有序异点对，得到第一页的不等式。若可取五个每点至少关联七线的点，则总关联数至少 35。另一方面，对每条线应用下式，再对全部选定线求和。],[Select n points and let r count the selected points on a line. Counting ordered pairs of distinct points by their line gives the first inequality. Five points of degree at least seven would give at least 35 incidences. Apply the following elementary inequality to each selected line.])
#boxy(align(center,[$ 2r <= 2 + r(r-1) $]))
#b([两倍关联数至多为 48 加 20，即 68，与至少 70 矛盾。对第二个界，改数有序异线对。每个高次点消耗至少 12 对，而九条线只提供 72 对。两个论证都不需要给点赋坐标。复算程序检查五点时所有可能的线重数分布。],[Twice the incidence count is at most 48 plus 20, contradicting the required 70. For the second bound, count ordered pairs of distinct lines. Each qualifying point consumes at least twelve pairs and nine lines supply only 72. Neither argument uses coordinates. The accompanying check enumerates line multiplicities for five points.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([IncidencesMain.lean]). #b([关键定理],[Key declarations]) #code([bounds131]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
