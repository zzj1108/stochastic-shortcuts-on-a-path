#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([极值独立集的交换矩],[Exchange moments of extremal independent sets])
  set document(title:if zh {"极值独立集的交换矩"} else {"Exchange moments of extremal independent sets"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 73 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 73]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([假设存在 57 度摩尔图。对其中两个 400 点独立集，外部顶点上偏离一次覆盖的平方和仅取决于交换距离。距离为 57 时，新增点构成外部诱导图的完美码。],[For two independent sets of size 400 in a hypothetical degree-57 Moore graph, the squared error of single coverage depends only on the exchange distance. At distance 57 the added vertices form a perfect code in the exterior graph.])

#sub([交换距离与覆盖误差],[Exchange distance and coverage error])
#b([设 $S,T$ 为上述独立集，$X=T without S$，$n=op("card")(X)$，亦即 $n=400-op("card")(S inter T)$。令 $f(z)$ 为 $z$ 在 $X$ 中的邻点数，$W$ 为两集之外的点。],[Let $S,T$ be the two sets, $X=T without S$ and $n=400-op("card")(S inter T)$ the size of $X$. Write $f(z)$ for the number of neighbors in $X$ and $W$ for the vertices outside both sets.])

#boxy[#b([定理　误差等于一个二次多项式。],[Theorem　The error is a quadratic in the exchange distance.])]
$ sum_(z in W) (f(z)-1)^2 = (n-57)(n-50). $
#b([由 #prior("65")，不同的两集要么距离为 57，要么距离至少为 100。所以误差零点 50 不会出现。距离为 57 时，每个 $W$ 中的点邻接唯一新增点。新增点自身互不相邻，故在 $S$ 外每个点的闭邻域恰含一个新增点。],[By #prior("65"), distinct sets have distance 57 or at least 100. This removes the algebraic root 50. At 57, every vertex of $W$ sees exactly one addition. Additions are independent, so every closed neighborhood in the graph outside $S$ contains exactly one addition.])

#note(b([若距离至少为 100，则误差至少为 2150。这里的误差按顶点累加，单点可能贡献多次。],[At distance at least 100 the error is at least 2150. One vertex may contribute more than one unit.]))
#pagebreak()
#top([1],[两次计数与核验],[Two counts and a check])
#b([母图有 3250 个点。由 #prior("55") 的等号条件，独立集外每个点恰有八个邻点在集中。因而每个新增点在 $S$ 外有 49 个邻点。沿用 #prior("65") 的矩公式，记 $O=V without S$。],[The ambient graph has 3250 vertices. By the equality case of #prior("55"), every outside vertex has eight neighbors in the independent set. Thus each addition has 49 neighbors outside $S$. With $O=V without S$, the moments of #prior("65") read])

$ sum_(z in O) f(z)=49n, quad sum_(z in O) f(z)^2=n^2-8n. $
#b([第二式也可直接看出。每对不同新增点有唯一公共邻点，故全图平方和为 $57n+n(n-1)$。在 $S$ 中，删去的 $n$ 点各贡献 64，其余贡献零。],[Indeed, distinct additions have one common neighbor, so the global square sum is $57n+n(n-1)$. Inside $S$ the $n$ deleted points contribute 64 each and the others zero.])

#b([因为 $X$ 上 $f=0$，两个求和都能缩到 $W$。常数项有 $2850-n$ 个，展开即得 $n^2-107n+2850$。Lean 在自然数中把负项移到等号左侧，并先证逐点减法不会截断。],[Both sums restrict to $W$ since $f=0$ on $X$. There are $2850-n$ constant terms, giving $n^2-107n+2850$. Lean moves negative terms to the left and proves that local natural subtraction is exact.])

#sub([低度模型],[A lower-degree test])
#b([在 7 度霍夫曼–辛格尔顿图上，程序枚举全部 100 个 15 点独立集，逐对重算 $(n-7)(n-5)$。下表按距离列出有序对数。],[On the degree-seven Hoffman–Singleton graph the script enumerates all 100 independent 15-sets and checks $(n-7)(n-5)$ directly. Counts are ordered.])

#tab((1.6fr,1fr,1fr,1fr,1fr,1fr),[$n$],[0],[7],[10],[12],[15],[#b([对数],[Pairs])],[100],[1500],[4200],[3500],[700])
#code("Trade.variance · Trade.perfect")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
