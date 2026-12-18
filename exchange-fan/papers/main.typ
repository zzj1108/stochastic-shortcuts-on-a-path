#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([四步路径的公共邻点与七点交集],[A common neighbor and a seven-point intersection])
  set document(title:if zh {"四步路径的公共邻点与七点交集"} else {"A common neighbor and a seven-point intersection"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XCII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 92 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 92]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，四步紧交换的两个回归点有一个可以从中间三项直接确定的公共邻点。首步新增与末步删除恰重合七点。],[In a hypothetical degree-57 Moore graph the two returning points of four tight steps have a common neighbor determined by the middle three sets. Exactly seven first-step additions are deleted at the final step.])

#sub([定位公共邻点],[Locating the common neighbor])
#b([记路径为 $A,B,C,D,E$。每项是 400 点独立集，每步新增 57 点且不立即折返。由 #prior("91")，首步删去而末步加回的两点中，$x$ 在 $C$ 中，$w$ 在 $C$ 外。记],[Write the walk as $A,B,C,D,E$. Each set is an independent 400-set, each step adds 57 points and immediate reversals are excluded. By #prior("91") the two returning points are $x$ inside $C$ and $w$ outside it. Put])

$ {y}=B inter (D without C). $
#boxy[#b([定理　$x$ 和 $w$ 在母图中的唯一公共邻点为 $y$。],[Theorem　The unique common neighbor of $x$ and $w$ in the ambient graph is $y$.])]
#b([两点同属 $A$，故不相邻。对从 $B$ 到 $A$ 和从 $D$ 到 $E$ 的交换应用 #prior("81")，两点的公共邻点必须同时属于 $B,D$。它邻接 $x$，故不能属于 $C$。由 #prior("74")，唯一候选就是 $y$。],[The points lie in $A$ and are nonadjacent. Apply #prior("81") to the moves from $B$ to $A$ and from $D$ to $E$. Their common neighbor lies in both $B,D$. Adjacency to $x$ excludes membership in $C$. By #prior("74") only $y$ remains.])

#b([因此固定 $B,C,D$ 后，所有首尾选择得到的 $w$ 都在 $N(y) without C$ 中。],[For fixed $B,C,D$ all endpoint choices therefore give a point $w$ in $N(y) without C$.])

#pagebreak()
#top([1],[把八点上界降至精确值],[From a cap of eight to an exact count])
#b([令 $P=B without A$。由 #prior("78")，$D$ 和 $E$ 在 $P$ 中分别有 43 点和 36 点。只要证明末步没有向 $P$ 加入新点，就能确定删除了七点。],[Put $P=B without A$. By #prior("78"), $D$ and $E$ contain 43 and 36 points of $P$ respectively. It suffices to show that the last move adds nothing in $P$.])

#b([设 $v in P inter (E without D)$。若 $v in C$，则 $v$ 是 $C inter (E without D)$ 的唯一点 $x$，但 $x$ 不在 $B$。],[Suppose $v in P inter (E without D)$. If $v in C$, then it is the unique point $x$ of $C inter (E without D)$, yet $x$ is absent from $B$.])

#b([若 $v$ 在 $C$ 外，则它同时被从 $B$ 到 $A,C$ 的两次交换删除。两者均新增 $x$，所以由 #prior("87")，$v$ 邻接 $x$。这违反了 $E$ 的独立性。于是],[If $v$ lies outside $C$, both moves from $B$ to $A,C$ delete it. Both add $x$, so by #prior("87") the point $v$ is adjacent to $x$. This contradicts independence of $E$. Consequently])

$ op("card")((B without A) inter (D without E))=43-36=7. $
#note(b([程序从 7 度模型的一个基点筛出 2520 条具有交替点的四步游走，逐条验证公共邻点，所得对应交数均为二。],[From one base in the degree-seven model the script finds 2520 four-step walks with an alternating point. It checks the common neighbor and finds the corresponding intersection size two throughout.]))
#code("Trade.Four.link92 · Four.seven92")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
