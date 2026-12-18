#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([紧交换的配对界与四环排除],[A matching bound excludes four-cycles of tight exchanges])
  set document(title:if zh {"紧交换的配对界与四环排除"} else {"A matching bound excludes four-cycles of tight exchanges"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 76 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 76]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，两个不同的 400 点独立集至多有一个共同的紧邻集。因此紧交换图没有四环。关键是两次交换的新增部分之间存在逐点配对。],[Two distinct independent 400-sets of a hypothetical degree-57 Moore graph have at most one common tight neighbor. Thus the tight exchange graph has no four-cycle. The key is a matching between two sets of additions.])

#sub([两个完美码],[Two perfect codes])
#b([记 $d(S,T)$ 为 $T without S$ 的大小。设 $T,U$ 不同，且到 $S$ 的距离都为 57。记 $X=T without S$，$Y=U without S$。由 #prior("74")，$X inter Y$ 仅含一点 $z$。],[Write $d(S,T)$ for the size of $T without S$. Let distinct $T,U$ both be at distance 57 from $S$. Write $X=T without S$ and $Y=U without S$. By #prior("74"), $X inter Y$ consists of one point $z$.])

#b([由 #prior("73")，每个 $X$ 中除 $z$ 外的点恰有一个邻点在 $Y$。该邻点不能是 $z$，因为 $X$ 独立。交换两边也成立，故余下的两组各 56 个点构成完美匹配。],[By #prior("73"), every point of $X$ except $z$ has exactly one neighbor in $Y$. That neighbor cannot be $z$ since $X$ is independent. The reverse holds too, giving a perfect matching between the two remaining sets of 56 points.])

#boxy[#b([配对界　对任意 400 点独立集 $R$，两侧交数之和至多为 58。],[Matching bound　For every independent 400-set $R$, the two intersection counts sum to at most 58.])]
$ op("card")(R inter X)+op("card")(R inter Y)<=56+2=58. $
#b([每条匹配边最多取一端，公共点最多计算两次。取 $R=T$ 即达等号。],[At most one end of each edge can be used and the common point is counted at most twice. Taking $R=T$ gives equality.])

#pagebreak()
#top([1],[共同紧邻集的唯一性],[Uniqueness of a common neighbor])
#b([假定 $R!=S$，且 $T,U$ 也是 $R$ 的紧邻集。以 $T$ 为基点，$S$ 与 $R$ 是两个不同的紧邻集。由 #prior("74") 的三集公式，$R$ 保留了 $T without S$ 中的 49 个点。以 $U$ 为基点再做一次。],[Suppose $R!=S$ and both $T,U$ are tight neighbors of $R$. Based at $T$, the two distinct tight neighbors are $S$ and $R$. By the triple formula of #prior("74"), $R$ retains 49 points of $T without S$. Repeat with base $U$.])

$ 98=49+49<=58. $
#b([矛盾。因此即使允许任意多的其他独立集，也不可能有第二个共同紧邻集。结合 #prior("75") 的二分性，任何简单环的长度至少为六。],[This contradiction excludes a second common tight neighbor regardless of other independent sets. Together with bipartiteness from #prior("75"), every simple cycle has length at least six.])

#sub([为什么需要具体参数],[Why the parameters matter])
#b([程序枚举 7 度霍夫曼–辛格尔顿图上每个基点的全部无序紧邻集对，共 10,500 组。每组都有五个共同紧邻集。表中最后一列为假定存在四环时的需求。],[For the degree-seven Hoffman–Singleton graph, the script tests 10,500 unordered neighbor pairs with specified base. Each has five common tight neighbors. The last column gives the demand of a four-cycle.])

#tab((1fr,1.4fr,1fr,1fr),[#b([度],[Degree])],[#b([配对数],[Pairs])],[#b([上界],[Cap])],[#b([需求],[Demand])],[7],[6],[8],[8],[57],[56],[58],[98])
#note(b([Lean 直接双计邻接关联，证明配对界与唯一性，无需显式选取匹配映射。],[Lean counts incidences directly to verify the bound and uniqueness without choosing a matching function.]))
#code("Trade.matching76 · unique76")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
