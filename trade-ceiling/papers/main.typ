#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([从中心还能继续延伸的紧交换],[Tight neighbors admitting a further step])
  set document(title:if zh {"从中心还能继续延伸的紧交换"} else {"Tight neighbors admitting a further step"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXXIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 89 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 89]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，从任一 400 点独立集出发，至多有 57 个紧邻集允许继续走第二步而不立即返回。证明先固定一个被删除的点，再对它的邻点计数。],[From any independent 400-set in a hypothetical degree-57 Moore graph, at most 57 tight neighbors allow a second step without immediate reversal. We first fix a deleted point and count incidences at its neighbors.])

#sub([指定删除一点],[Prescribing a deletion])
#b([固定 $C$，令 $x in C$。考虑任意一族 $t$ 个紧邻集 $B$，每个都是 400 点独立集，相对 $C$ 新增 57 点且不含 $x$。],[Fix $C$ and $x in C$. Take a family of $t$ tight neighbors $B$, each an independent 400-set adding 57 points relative to $C$ and omitting $x$.])

#boxy[#b([定理　删除指定点的紧邻集至多 57 个。若达到上界，$x$ 的每个邻点必须被新增恰好八次。],[Theorem　At most 57 tight neighbors delete the prescribed point. At equality every neighbor of $x$ must be added exactly eight times.])]
#b([每个 $B$ 含有 $x$ 的八个邻点。它们都在 $C$ 外，因为 $C$ 独立。对 $y in N(x)$，记 $f(y)$ 为新增 $y$ 的集合数。由 #prior("87")，$f(y)<=8$。],[Each $B$ contains eight neighbors of $x$. They are all outside $C$ by independence. For $y in N(x)$ let $f(y)$ count sets adding $y$. By #prior("87"), $f(y)<=8$.])

$ 8t=sum_(y in N(x)) f(y)<=57 dot 8. $
#b([取等需要右侧的 57 项全部取等。这里的计数仅需 $x$ 的邻域。],[Equality requires all 57 terms to attain their bounds. This count uses only the neighborhood of $x$.])

#pagebreak()
#top([1],[为何有共同删除点],[Why the deletion is shared])
#b([称紧邻集 $B$ 可延伸，若存在 $A!=C$ 与 $B$ 紧邻。假定至少有一个可延伸的 $D$，并固定一个后继 $E!=C$。由 #prior("74")，下面的点唯一。],[Call a neighbor $B$ extendible if some $A!=C$ is tight with $B$. Assume one extendible neighbor $D$ exists and fix a successor $E!=C$. The following point is unique by #prior("74").])

$ {x}=C inter (E without D). $
#b([显然 $D$ 删去了 $x$。对于任意不同于 $D$ 的可延伸邻集 $B$，取其后继 $A!=C$。这给出一条不立即折返的四步游走。],[Clearly $D$ deletes $x$. For any other extendible neighbor $B$, choose a successor $A!=C$. We now have four steps without immediate reversal.])

$ A arrow.r B arrow.r C arrow.r D arrow.r E. $
#b([由 #prior("88")，同一个 $x$ 属于 $C inter (A without B)$。因此所有可延伸邻集都删除 $x$，第一页的界适用。若一个也没有，结论直接成立。],[By #prior("88") the same $x$ belongs to $C inter (A without B)$. Thus every extendible neighbor deletes $x$ and the preceding bound applies. An empty family satisfies it trivially.])

#sub([模型与限制],[Model and limitations])
#b([7 度模型中枚举 1500 个集合与内部点的组合，每个点都被七个紧邻集删除。复算仅验证指定删除的计数。无须假设 7 度图也有四步重复性质。],[The degree-seven script checks 1500 pairs of a set and an internal point. Seven tight neighbors delete each prescribed point. This tests the deletion count alone without assuming the four-step repetition property at degree seven.])

#code("Trade.deletion89 · arms89")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
