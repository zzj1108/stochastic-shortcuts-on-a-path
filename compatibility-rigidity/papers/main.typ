#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([共同标记的逆定理],[A converse for coincident marks])
  set document(title:if zh {"共同标记的逆定理"} else {"A converse for coincident marks"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 19 日],[WORKING MANUSCRIPT   /   19 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(13.6pt,14.1pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(0.93em,0.72em),justify:true,spacing:0.86em)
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
  #sans(b([组合数学  /  网络优化   ·   第 113 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 113]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([两分支在两基线外的标记恰在连接线上相同。这个逆向判据把逐点相等转化成了点线关联。],[Outside the two bases, marks coincide exactly on the joining line. The converse turns equality of labels into a geometric incidence test.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([反设另有相同标记],[A putative extra agreement])

#b([设 $B,E$ 的分支为 $A,F$。记基线交点为 $p$，逆像为 $y,j$，连接线为 $D$。由 #prior("112")，可在 $D$ 上取一个避开两基线的共同标记位置 $i$。],[Write $A,F$ for arms on $B,E$, let $p$ be the base intersection and $y,j$ its inverse images. The joining line $D$ contains six off-base agreements by #prior("112"). Fix one such position $i$.])

#b([假设另一个共同标记位置 $v$ 不在 $D$ 上。令 $J$ 为过 $i,v$ 的直线。它与两条基线均不同。],[Suppose another off-base agreement $v$ lies outside $D$. The line $J$ through $i,v$ differs from both bases.])

#pagebreak()
#top([2],[两点决定选点],[Two marks force the selection])

#b([两个标记属于不同的七元类，所以它们是不同顶点。由 #prior("108")，两分支在 $J$ 纤维中的选点均与这两个标记相邻。摩尔图的公共邻点唯一性迫使两个选点相同。],[The two marks belong to different groups and are distinct. By #prior("108") the selections of both arms in the fiber of $J$ see both marks. Uniqueness of a common neighbor in the Moore graph forces the selections to coincide.])

#b([共同选点的平面邻点在两条基线上，故只能是 $p$。因此 $J$ 与 $B$ 的交点必须是 $f_A$ 对 $p$ 的唯一逆像 $y$。但 $D$ 和 $J$ 已经过不同于 $y$ 的点 $i$。由两点定线，它们相等，与假设矛盾。],[The plane neighbor of that selection belongs to both bases and must be $p$. Hence $J$ meets $B$ at the unique inverse image $y$ under $f_A$. But both $D$ and $J$ already contain $i$, distinct from $y$. Two points determine a line, contradicting the choice of $v$.])

#b([由此得到全部一致位置。证明只使用关联与邻接，不要求平面可坐标化。],[This exhausts all agreements using incidence and adjacency alone, without a coordinate hypothesis.])

#sub([核验范围],[Verification scope])
#code("reflect113")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
