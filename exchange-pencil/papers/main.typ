#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([中间三项固定时的七点分组],[Seven-point groups over a fixed middle triple])
  set document(title:if zh {"中间三项固定时的七点分组"} else {"Seven-point groups over a fixed middle triple"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XCIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 94 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 94]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([固定四步紧交换的中间三项，左右端点的选择在同一组 49 个母图顶点上产生两族七点集。同侧不同集合互不相交，异侧任意两集恰交于一点。],[Fix the middle triple of a four-step tight walk. Choices of the two ends give two families of seven-sets on the same 49 ambient vertices. Different choices on one side are disjoint, and every pair from opposite sides meets once.])

#sub([固定中间三项],[Fixing the middle triple])
#b([在假设的 57 度摩尔图中，取五个 400 点独立集 $A,B,C,D,E$，每步新增 57 点，不立即折返。固定 $B,C,D$，左右分别允许选择 $B,D$ 除 $C$ 外的紧邻集。假设两侧均非空。],[Take independent 400-sets $A,B,C,D,E$ in a hypothetical degree-57 Moore graph, adding 57 points per step without immediate reversal. Fix $B,C,D$. On each side choose a neighbor of $B$ or $D$ other than $C$. Assume both sides are nonempty.])

$ {y}=B inter (D without C), quad P=N(y) without C. $
#b([由 #prior("74")，$y$ 唯一。它在 $C$ 外，有八个邻点在 $C$ 内，所以 $P$ 有 49 点。令两侧的集合为],[By #prior("74") the point $y$ is unique. It lies outside $C$ and has eight neighbors inside it, leaving 49 points in $P$. Define])

$ L_A=P inter A, quad R_E=P inter E. $
#boxy[#b([每个交点都能确定一对端点。若两侧各有七个选择，则每个点恰好对应一对选择。],[Every intersection point identifies a pair of ends. If each side has seven choices, each of the 49 points represents exactly one pair.])]
#b([后一个结论通过计数得到，未断言七个选择一定存在。],[The latter statement follows by counting. Existence of seven choices is open.])

#pagebreak()
#top([1],[交点与唯一性],[Intersections and uniqueness])
#b([令 $x$ 为 #prior("85") 的交替点。由 #prior("84")，$x$ 邻接 $y$，故 $y$ 不在 $A$。它在 $A$ 中有八个邻点，其中只有 $x$ 在 $C$ 中。因为其余候选也必须避开 $B$，但 $A inter (C without B)$ 是单点集。因此 $L_A$ 有七点，另一侧同理。],[Let $x$ be the alternating point of #prior("85"). By #prior("84") it sees $y$, so $y$ is outside $A$. Of its eight neighbors in $A$, only $x$ lies in $C$. Any such neighbor avoids $B$ and $A inter (C without B)$ is a singleton. Thus $L_A$ has size seven, as does the opposite group.])

#b([若两个不同左端选择共有组内点 $z$，则 $z$ 不在 $B$。两选择均从 $B$ 新增 $x$，因为固定右端后 #prior("88") 确定了 $x$。由 #prior("74") 只能共同新增一点，故 $z=x$，与 $z$ 在 $C$ 外矛盾。],[If two distinct left choices share a group point $z$, it avoids $B$. Both choices add $x$ from $B$, since fixing the right end fixes $x$ by #prior("88"). Only one common addition is possible by #prior("74"), forcing $z=x$ outside $C$, a contradiction.])

#b([异侧交点必在 $B,C,D$ 外。由 #prior("91")，同时属于首尾的这种点恰有一个，由 #prior("92") 它确实邻接 $y$。],[An opposite-side intersection lies outside $B,C,D$. By #prior("91") exactly one point at both ends meets this condition, and #prior("92") makes it adjacent to $y$.])

#note(b([7 度模型在固定中心及交替点条件下得到 315 组检验，每组两侧各有两个二点集，四个交数都是一。],[The degree-seven test fixes a center and conditions on an alternating point. All 315 cases have two pairs per side with all four cross intersections equal to one.]))
#code("Trade.Four.group94_size · Four.meet94 · Four.disjoint94")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
