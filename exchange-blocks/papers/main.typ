#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([紧交换图中高度数顶点不能相邻],[High-degree vertices cannot be adjacent in the tight exchange graph])
  set document(title:if zh {"紧交换图中高度数顶点不能相邻"} else {"High-degree vertices cannot be adjacent in the tight exchange graph"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XCVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 96 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 96]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图的紧交换图中，每条边至少有一个端点的度数不超过八。所以度数至少为九的顶点组成独立集。],[In the tight exchange graph of a hypothetical degree-57 Moore graph, every edge has an endpoint of degree at most eight. Vertices of degree at least nine therefore form an independent set.])

#sub([给延伸方向标记一个母图顶点],[Labeling extensions by ambient vertices])
#b([取两个 400 点独立集 $B,C$，单侧差集大小为 57。对每个紧邻 $B$ 且不同于 $C$ 的集合 $A$，由 #prior("74") 指定唯一标记。],[Take two independent 400-sets $B,C$ differing by 57 additions. For each tight neighbor $A$ of $B$ other than $C$, assign the unique label given by #prior("74").])

$ {x_A}=A inter (C without B). $
#b([若 $B$ 的度数至少九，则标记至少有两种。否则同一点由每个邻集从 $B$ 新增，包括 $C$ 本身，违反 #prior("87") 的八次上界。],[If $B$ has degree at least nine, two different labels occur. Otherwise all its neighbors, including $C$, add the same point from outside $B$, violating the bound of eight in #prior("87").])

#b([另一端同样为每个 $D!=B$ 指定 $y_D$。],[At the opposite end assign a label to each neighbor $D!=B$ of $C$ by])

$ {y_D}=D inter (B without C). $
#boxy[#b([每一个左侧标记都与每一个右侧标记在母图中相邻。],[Every left label is adjacent to every right label in the ambient graph.])]
#b([这是因为各取一个选择就得到三步不立即折返的游走 $A,B,C,D$，适用 #prior("84")。],[Indeed any two choices give three steps $A,B,C,D$ without immediate reversal, so #prior("84") applies.])

#pagebreak()
#top([1],[两个公共邻点的矛盾],[A contradiction from two common neighbors])
#b([假设两个端点度数都至少为九。选取两个不同左标记 $x_1,x_2$ 和两个不同右标记 $y_1,y_2$。左右标记分别在互不相交的两个差集内，故这四点互异。],[Suppose both degrees are at least nine. Choose distinct left labels $x_1,x_2$ and distinct right labels $y_1,y_2$. The two sides lie in disjoint differences, so these are four distinct vertices.])

#tab((1fr,1fr,1fr),[#b([母图邻接],[Adjacency])],[$y_1$],[$y_2$],[$x_1$],[1],[1],[$x_2$],[1],[1])
#b([右侧两点具有两个不同公共邻点。摩尔图中相邻顶点没有公共邻点，非相邻异点恰有一个，矛盾。],[The right pair has two distinct common neighbors. Adjacent vertices of a Moore graph have none, and distinct nonadjacent vertices have exactly one. This is impossible.])

#sub([与分量结构的关系],[Consequences for components])
#b([若一条边的两端都有其他邻集，则由 #prior("95")，两端度数都至多 57。本篇使两度数之和至多为 65。对于直径三的树，中央边两端的度数之和就是顶点数。],[If both ends have other neighbors, #prior("95") bounds each degree by 57. The present result caps their sum at 65. In a tree of diameter three the degree sum at the central edge equals the order.])

#note(b([7 度模型的 1500 条有向边各有七种左标记与七种右标记，49 个交叉位置中只有 21 个相邻。该模型缺少完全交叉邻接。],[On all 1500 directed edges of the degree-seven model there are seven labels on each side but only 21 of 49 cross pairs are adjacent. Complete cross adjacency fails there.]))
#code("Trade.pair96 · Trade.edge96")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
