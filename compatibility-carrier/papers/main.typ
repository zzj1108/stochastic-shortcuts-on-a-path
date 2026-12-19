#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([两条基线的共同选点与连接线],[A shared selection on the join of two directions])
  set document(title:if zh {"两条基线的共同选点与连接线"} else {"A shared selection on the join of two directions"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 111 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 111]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([不同基线的两个分支在一条由错排确定的直线上选中同一个外部顶点。该直线由两个逆像唯一确定。],[Two arms on different bases select the same exterior vertex on a line determined by their derangements. Two inverse images specify the line.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([构造连接线],[Constructing the join])

#b([设两基线 $B,E$ 交于 $p$，分支分别为 $A,F$。取],[Let bases $B,E$ meet at $p$, with arms $A,F$ respectively. Put])

$ y=f_A^(-1)(p), quad j=f_F^(-1)(p), quad D=y j. $

#b([错排没有固定点，故两点都不同于 $p$。它们分属两基线，又各自在另一基线外。由两点定线，$D$ 既不是基线也不过 $p$。],[Neither inverse image equals $p$. Each belongs to just one of the two bases. The unique joining line differs from both bases and misses $p$.])

#pagebreak()
#top([2],[从方向恢复选点],[Recovering a selection])

#b([对每条非基线 $D$，#prior("107") 给出分支在纤维 $D without (C union P)$ 中的唯一选点。它在平面上有唯一邻点。由 #prior("109")，该邻点仅由 $D$ 与基线的交点决定。],[For each nonbase line $D$, #prior("107") gives a unique selection of the arm in the fiber $D without (C union P)$. It has a single plane neighbor. By #prior("109") that neighbor depends only on where $D$ meets the base.])

#b([在刚构造的连接线上，两个选点的平面邻点分别为 $f_A(y)$ 和 $f_F(j)$。这两个值均为 $p$。由 #prior("104")，给定线外点和直线，纤维中恰有一个与该点相邻的顶点。因此两个选点相同。],[On the constructed join the two plane neighbors are $f_A(y)$ and $f_F(j)$, both equal to $p$. By #prior("104") just one vertex in a given fiber sees a specified point off its line. The selections therefore coincide.])

#b([这个构造把一个交集问题化为查找两个置换的逆像。证明无需选择坐标。],[Thus two inverse lookups locate a common selection without any choice of coordinates.])

#sub([核验范围],[Verification scope])
#code("Dir111.read · join111")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
