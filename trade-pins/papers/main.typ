#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([排除五步不立即折返的紧交换],[Excluding five tight exchanges without immediate reversal])
  set document(title:if zh {"排除五步不立即折返的紧交换"} else {"Excluding five tight exchanges without immediate reversal"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXXVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 86 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 86]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([假设存在 57 度摩尔图。在其 400 点独立集之间，不立即折返的紧交换至多连续进行四次。由此，紧交换森林每个分量的直径至多为四。],[In a hypothetical degree-57 Moore graph, a walk of tight exchanges among independent 400-sets has at most four steps without immediate reversal. Each component of the tight exchange forest therefore has diameter at most four.])

#sub([第五步所需的点],[Vertices required by a fifth step])
#b([紧交换每次删去并新增各 57 点。不立即折返指隔一步的两项不同。#prior("79") 给出的上限是五步。假设存在这样的五步游走，依次为 $A,B,C,D,E,F$。],[Each tight exchange deletes and adds 57 vertices. No immediate reversal means sets two steps apart are distinct. The bound of #prior("79") was five. Suppose such a five-step walk exists, visiting $A,B,C,D,E,F$ in order.])

$ L=(A without B) inter (F without E), quad H=(B without A) inter (E without F). $
#boxy[#b([矛盾的两侧　交数公式迫使 $L$ 至少有两点，而 $H$ 至多有八点。母图的邻接关系却要求 $H$ 至少有九点。],[The contradiction　Intersection counts force at least two vertices in $L$ and at most eight in $H$. Ambient adjacency requires at least nine in $H$.])]
#b([两侧论证都依赖 #prior("85")。取前四步，得到唯一的 $x$ 属于 $A,C,E$ 且避开 $B,D$。再看 $C,D,E,F$，由 #prior("84") 的交替规律，$x$ 不在 $F$。],[Both counts use #prior("85"). The first four steps give a unique $x$ belonging to $A,C,E$ but avoiding $B,D$. Applied to $C,D,E,F$, the alternating pattern of #prior("84") excludes $x$ from $F$.])

#note(b([这一步提供了一个实际被换出的点。若只比较交数净变化，将少算一点。],[This identifies an actual departure. The net change alone would miss one point.]))
#pagebreak()
#top([1],[由端点距离计算容量],[Capacity from endpoint distances])
#b([距离 $d$ 始终按单侧差集大小计算。由 #prior("79")，从 $A$ 到 $E,F$ 的距离是 180、207，从 $B$ 到 $E,F$ 的距离是 147、180。用 #prior("78") 中沿边 $A,B$ 的转移表。],[Distance $d$ counts the one-sided difference. By #prior("79"), distances from $A$ to $E,F$ are 180 and 207, while those from $B$ are 147 and 180. Apply #prior("78") along the edge $A,B$.])

#tab((1.6fr,1fr,1fr,1fr),[∩],[$E$],[$F$],[#b([净变化],[Change])],[$A without B$],[3],[4],[+1],[$B without A$],[36],[31],[−5])
#b([在第一行，$x$ 是原有三点中被换出的一点。净增一意味着至少新增两点，即 $L$ 至少有两点。],[In the first row $x$ leaves the original three. The net increase of one requires at least two arrivals, giving at least two points of $L$.])

#b([第二行净减五。新增部分包含在 $B inter (F without E)$ 中。从 $B$ 看 $E,F$，距离 147 到 180 对应恰有三个新增点属于 $B$。所以第二行删去的点至多为 $5+3=8$，恰好给出 $H$ 的上界。],[In the second row the net loss is five. Arrivals lie in $B inter (F without E)$. The transition from 147 to 180 relative to $B$ gives exactly three additions in $B$. Thus at most $5+3=8$ points leave the second row. These departures constitute $H$.])

#sub([排除中间出现],[Excluding intermediate membership])
#b([若 $L$ 中一点属于 $C$，它就属于 $A inter (C without B)$，只能是 $x$。但 $x$ 不在 $F$。反向同理排除 $D$。所以 $L$ 中每一点都避开 $B,C,D,E$。],[Any point of $L$ in $C$ lies in $A inter (C without B)$ and must be $x$, contradicting absence from $F$. Reversal excludes $D$. Every point of $L$ thus avoids $B,C,D,E$.])

#pagebreak()
#top([2],[八点容不下两个五点邻域],[Two five-sets cannot fit])
#b([在 $L$ 中取不同的 $u,v$。由 #prior("83")，沿 $B,C,D,E$ 的三次交换，每一步至多丢失一个原有邻点。$u$ 在 $B$ 中的八个邻点至少五个保留在 $E$ 中。],[Take distinct $u,v$ in $L$. By #prior("83"), along $B,C,D,E$ at most one original neighbor is lost at each of three steps. Of the eight neighbors of $u$ in $B$, at least five remain in $E$.])

#b([因为 $u$ 属于 $A,F$，独立性排除其邻点属于这两集。所以这五个邻点都落在 $H$ 内。对 $v$ 同理。用 $s$ 表示集合大小，母图中两个异点至多有一个公共邻点，故],[Since $u$ belongs to both $A,F$, its neighbors avoid both by independence. The five vertices therefore lie in $H$. The same holds for $v$. With $s$ denoting cardinality, the ambient common-neighbor bound gives])

$ s(H)>=s(N(u) inter H)+s(N(v) inter H)-1>=9. $
#b([这与上页的八点上界矛盾。任何更长的不立即折返游走都有长为五的前段。最短路不立即折返，故直径界成立。],[This contradicts the upper bound of eight. Every longer walk without immediate reversal has a five-step prefix. Shortest paths avoid reversal, proving the diameter bound.])

#sub([核验与限制],[Verification and limits])
#b([Lean 证明五步构型不可能，并将一般游走的上界降至四。复算程序从距离重建交数表，枚举八点集中的五点子集对。尚未证明四步可达，也没有推出母图不存在。],[Lean excludes the five-step configuration and bounds all reduced walks by four. The script reconstructs the transitions and checks pairs of five-subsets of an eight-set. Attainment at four and existence of the graph remain open.])

#code("Trade.Five.avoid · Five.capacity · noFive86 · fourSteps86")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
