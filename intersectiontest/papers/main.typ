#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([紧交换图的二分性与距离余数],[Bipartition and distance residues in the tight exchange graph])
  set document(title:if zh {"紧交换图的二分性与距离余数"} else {"Bipartition and distance residues in the tight exchange graph"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXV  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 18 日],[WORKING MANUSCRIPT   /   18 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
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
  #sans(b([组合数学  /  网络优化   ·   第 75 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 75]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([以假设的 57 度摩尔图中的 400 点独立集为顶点，交换 57 点时连边。这个图是二分图。每个连通分量内，两集的交换距离模 15 决定连接它们的所有游走的奇偶性。],[Join independent 400-sets of a hypothetical degree-57 Moore graph when they differ by 57 additions. The resulting graph is bipartite. Within a component, exchange distance modulo 15 determines the parity of every connecting walk.])

#sub([两个距离],[Two notions of distance])
#b([记 $d(S,T)=400-op("card")(S inter T)$，即从 $S$ 换成 $T$ 时新增的点数。游走长 $k$ 则计算紧交换的次数，允许重复访问顶点。],[Write $d(S,T)=400-op("card")(S inter T)$ for the number of additions. Walk length $k$ counts tight exchanges and permits repeated vertices.])

#boxy[#b([定理　沿任意从 $S$ 到 $T$ 的 $k$ 步游走，对任意参照集 $R$ 都有下表。],[Theorem　For any walk of length $k$ from $S$ to $T$ and any reference set $R$, the table gives congruences modulo 15.])]
#tab((1fr,2.5fr,1.3fr),[$k$],[$d(T,R)$],[$d(S,T)$],[#b([偶],[Even])],[$d(S,R)$],[0],[#b([奇],[Odd])],[$12-d(S,R)$],[12])
#b([参照集甚至可以来自其他分量。最后一列取 $R=T$ 得到。特别地，距离为 100 的两个集合即使存在，也不可能经过一串紧交换相连。],[The reference set may even belong to another component. Set $R=T$ to get the last column. For example, two sets at distance 100, if present, cannot be linked by any sequence of tight exchanges.])

#note(b([逆命题没有得到证明。余数符合要求并不提供一条连接两点的游走。],[No converse is asserted. A compatible residue supplies no walk.]))
#pagebreak()
#top([1],[沿边的反射与染色],[Reflection along edges and coloring])
#b([固定 $R$。由 #prior("74")，每条紧边 $A B$ 都对应一个非负整数 $l$，满足],[Fix $R$. By #prior("74") every tight edge $A B$ has a nonnegative integer $l$ satisfying])

$ d(A,R)+d(B,R)=57+15l. $
#b([故每走一步，余数按 $x arrow.r 12-x$ 更新。连续两次回到原余数。从零步开始归纳即得表中的公式。沿闭游走取起点为参照，奇数步会把零变成 12，矛盾。],[One step sends a residue $x$ to $12-x$. Two steps restore the initial value. Induction from length zero proves the table. For a closed walk based at the reference point, odd length would send zero to 12, a contradiction.])

#b([在每个分量任选基点 $S$，以 $d(S,T)$ 的余数为 $T$ 染色。可达点只能取 0 和 12，且每条边都改变颜色。孤点单独取色 0。],[Choose a base $S$ in each component and color $T$ by the residue of $d(S,T)$. Reachable vertices have just two possible colors, 0 and 12, and every edge changes the color. Isolated vertices receive zero.])

#sub([低度对照],[A smaller example])
#b([程序从霍夫曼–辛格尔顿图每个 15 点独立集出发作广度优先搜索。下表为每个起点的层大小。此处反射为模五的 $2-x$。],[Breadth-first search from each independent 15-set of the Hoffman–Singleton graph gives these layer sizes per base. Here the reflection is $2-x$ modulo five.])

#tab((1.7fr,1fr,1fr,1fr,1fr,1fr),[#b([最短步数],[Steps])],[0],[1],[2],[3],[4],[$d$],[0],[7],[10],[12],[15],[#b([集合数],[Count])],[1],[15],[42],[35],[7])
#note(b([Lean 证明任意游走的余数公式、分量染色条件及闭游走偶性。低度层数没有外推到 57 度。],[Lean verifies the walk formula, component coloring rule and closed-walk parity. The layer sizes apply only to the smaller graph.]))
#code("Trade.parity75 · endpoint75 · color75 · closed75")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
