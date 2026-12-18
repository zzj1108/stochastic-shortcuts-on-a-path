#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([紧交换的公共邻点闭包],[Closure under common neighbors in tight exchanges])
  set document(title:if zh {"紧交换的公共邻点闭包"} else {"Closure under common neighbors in tight exchanges"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXXI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 81 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 81]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([设想一张 57 度摩尔图。在两次紧交换中，同时新增的任意两点，其唯一公共邻点必在两次交换中都被删去。这个结论也适用于没有共同端点的两次交换。],[In a hypothetical degree-57 Moore graph the unique common neighbor of two points added in both of two tight exchanges must be deleted in both. The exchanges need not share an endpoint.])

#sub([定向交换],[Oriented exchanges])
#b([以下集合都是母图的 400 点独立集。距离 $d(S,T)$ 计新增点数。对两次距离为 57 的交换 $S arrow.r T$ 和 $U arrow.r R$，记],[All sets below are independent 400-sets of the ambient graph. Distance counts additions. For two exchanges $S arrow.r T$ and $U arrow.r R$ of distance 57 write])

$ X=(T without S) inter (R without U), quad Y=(S without T) inter (U without R). $
#boxy[#b([若 $X$ 至少有两点，则 $Y$ 中有一点至少邻接 $X$ 的两点。若 $Y$ 恰有一点，则它邻接整个 $X$。],[If $X$ has at least two points, some point of $Y$ has at least two neighbors in $X$. If in addition $Y$ is a singleton, that point sees all of $X$.])]
#b([同时反向两次交换，$X,Y$ 互换，结论仍然成立。只反向其中一次，可研究一次新增而另一次删去的交叠。],[Reversing both exchanges interchanges $X,Y$. Reversing just one tests the overlap of an addition with a deletion.])

#sub([为何要保留点的位置],[Why positions matter])
#b([#prior("78") 的转移表约束交数。这里进一步确定了哪些母图邻接必须出现。若 $Y$ 只有一点且 $X$ 至少两点，因该点在 $T$ 外只有八个邻点属于 $T$，所以 $X$ 至多八点。],[The transition table of #prior("78") restricts counts. The new condition locates required ambient edges. When $Y$ is a singleton and $X$ has at least two points, its size is at most eight since the singleton lies outside $T$ and sees eight points in $T$.])

#pagebreak()
#top([1],[公共邻点的去向],[Locating the common neighbor])
#b([取 $X$ 中不同的 $x,y$。两者同属 $T$，故不相邻。母图中每对不相邻异点有唯一公共邻点 $z$。因为 $T$ 独立，$z$ 不在 $T$。],[Choose distinct $x,y$ in $X$. Both belong to $T$ and are nonadjacent. In the ambient graph they have a unique common neighbor $z$. Independence excludes $z$ from $T$.])

#b([若 $z$ 在 $S$ 外，由 #prior("73")，它在 $S$ 外的闭邻域中恰有一个 $T without S$ 的点。但 $x,y$ 都在其中，矛盾。所以 $z in S without T$。对另一次交换重复此论证便得 $z in Y$。],[If $z$ were outside $S$, by #prior("73") its closed neighborhood there would contain exactly one point of $T without S$. It contains both $x,y$. Thus $z in S without T$. Repeating for the second exchange puts $z$ in $Y$.])

#b([若 $Y$ 为单点集，对每个 $x$ 任选另一点配对。所有点对都必须使用同一个公共邻点，故结论成立。],[For singleton $Y$, pair each $x$ with any other point. All these pairs must use the same common neighbor, proving the claim.])

#sub([低度复算],[Smaller model])
#b([程序在 7 度霍夫曼–辛格尔顿图上取 1500 个有向交换，检查每对不同交换的闭包。下表给出共同新增至少两点的全部情况，按无序交换对计。],[The script checks closure for every pair of distinct oriented exchanges among 1500 in the degree-seven Hoffman–Singleton graph. Counts are unordered pairs with at least two shared additions.])

#tab((1.4fr,1fr,1fr,1fr,1fr),[#b([交数],[Sizes])],[(2,1)],[(2,2)],[(3,1)],[(3,3)],[#b([对数],[Pairs])],[63000],[126000],[10500],[78750])
#code("Trade.forced81 · closure81 · pencil81")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
