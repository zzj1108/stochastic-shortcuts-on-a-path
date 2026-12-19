#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三条连接线的条件共点定理],[Conditional concurrence of three joining lines])
  set document(title:if zh {"三条连接线的条件共点定理"} else {"Conditional concurrence of three joining lines"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 114 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 114]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([三条不同基线各取一个分支。若前两条两两连接线在三条基线外相交，第三条连接线也必须通过交点。],[Choose one arm on each of three distinct bases. If two pairwise joining lines meet off all three bases, the third join must pass through the same point.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([关联判据],[An incidence test])

#b([基线 $B,E$ 的交点为 $p$，分支为 $A,F$。记两逆像的连线为],[For arms $A,F$ on bases $B,E$ meeting at $p$, denote their join by])

$ D_(A F) = "line"(f_A^(-1)(p), f_F^(-1)(p)). $

#b([对两基线以外的点 $v$，记 $m_A(v)$ 为七元类 $(C inter N(v)) without {x}$ 中被 $A$ 删去的唯一成员。由 #prior("112") 和 #prior("113")，有],[Off both bases let $m_A(v)$ denote the unique omission of $A$ in $(C inter N(v)) without {x}$. By #prior("112") and #prior("113"),])

$ v in D_(A F) quad arrow.l.r.double quad m_A(v)=m_F(v). $

#pagebreak()
#top([2],[传递性如何约束几何],[Transitivity as a geometric constraint])

#b([加入第三条基线及其分支 $K$。令 $v$ 同时在 $D_(A F)$ 和 $D_(F K)$ 上，且不在任何基线上。分别应用关联判据，得],[Introduce a third base and its arm $K$. Take a point $v$ on $D_(A F)$ and $D_(F K)$ outside all bases. Applying the test twice gives])

$ m_A(v)=m_F(v)=m_K(v). $

#b([这一步依赖 #prior("108") 给出的唯一性。两个相等关系中为 $F$ 找到的见证必是同一个顶点。再对首尾分支用逆向判据，得到 $v in D_(A K)$。],[Uniqueness in #prior("108") is essential. The witnesses for the middle arm must be the same vertex. Apply the reverse implication to the outer arms to obtain $v in D_(A K)$.])

#b([这里没有要求基线本身构成三角形。交点必须在三条基线外，因为基线上的类没有可用的唯一标记。],[The bases themselves need not form a triangle. The off-base restriction matters because a label on a base lacks the required unique mark.])

#sub([核验范围],[Verification scope])
#code("locus114 · concur114")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
