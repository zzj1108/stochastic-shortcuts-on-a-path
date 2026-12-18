#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([从局部补块到第 57 个紧邻集],[From a local block to a 57th tight neighbor])
  set document(title:if zh {"从局部补块到第 57 个紧邻集"} else {"From a local block to a 57th tight neighbor"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XCIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 99 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 99]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([假设存在 57 度摩尔图。若一个 400 点独立集有 56 个不同紧邻集都删除同一点，则必有唯一的第 57 个紧邻集删除该点。证明在整个母图上恢复缺失集合的指示函数。],[In a hypothetical degree-57 Moore graph, if 56 distinct tight neighbors of an independent 400-set delete the same point, there is a unique 57th neighbor deleting it. We recover its indicator on the whole ambient graph.])

#sub([恢复公式],[Reconstruction formula])
#b([固定 400 点独立集 $C$ 与 $x in C$。族 $L$ 有 56 个不同的 400 点独立集，各从 $C$ 新增 57 点并删除 $x$。记 $m(z)$ 为包含 $z$ 的成员数，$N=N(x)$。用 $1_S$ 表示集合指示函数。],[Fix an independent 400-set $C$ and $x in C$. Let $L$ consist of 56 different independent 400-sets each adding 57 vertices to $C$ and omitting $x$. Write $m(z)$ for the number containing $z$ and $N=N(x)$. Denote indicators by $1_S$.])

#boxy[#b([定理　所求紧邻集的指示函数为 $f=g-m$，其中],[Theorem　The desired neighbor has indicator $f=g-m$, where])]
$ g=1+48 dot 1_C+7 dot 1_N-49 dot 1_({x}). $
#tab((1.7fr,1fr,1.5fr),[#b([区域],[Region])],[$g$],[#b([已有次数],[Existing count])],[$x$],[0],[0],[$C without {x}$],[49],[$<=49$],[$N$],[8],[7, 8],[$V without (C union N)$],[1],[0, 1])
#b([#prior("98") 只确定了 $N$ 上的局部补块。表中其余位置的上界保证全图残差非负。接下来利用邻接方程迫使它只能取零和一。],[The local block of #prior("98") determines the answer on $N$ alone. The other bounds ensure global nonnegativity. An adjacency equation will force the residual to be binary.])

#pagebreak()
#top([1],[为什么残差非负],[Why the residual is nonnegative])
#b([在 $x$ 处所有成员均缺席。在 $N$ 上由 #prior("98") 次数只有七或八。对 $z in C without {x}$，它与 $x$ 的唯一公共邻点 $y$ 属于 $N$，至少出现七次。由于 $y,z$ 相邻，没有成员能同时包含它们，故 $m(z)<=56-7=49$。],[All members omit $x$. On $N$ the multiplicities are seven or eight by #prior("98"). For $z in C without {x}$ the common neighbor $y$ of $z,x$ belongs to $N$ and appears at least seven times. No member contains both adjacent vertices $y,z$, hence $m(z)<=49$.])

#b([在 $C union N$ 之外，两个不同成员若共有一点，就违反 #prior("97") 的结论，因为共同新增点必在 $N$ 中。这完成表中各项。],[Outside $C union N$, two members cannot share a vertex by #prior("97"), since their common addition lies in $N$. This proves all entries of the table.])

#sub([母图邻接方程],[Ambient adjacency equation])
#b([令 $A$ 为邻接矩阵，$Q=A+8I$，$1$ 表示全一向量。每个 400 点独立集 $S$ 满足 $Q 1_S=8 dot 1$，因为集外每点恰有八个集内邻点。于是 $Q m=448 dot 1$。],[Let $A$ be adjacency, $Q=A+8I$, and $1$ the constant vector. Every independent 400-set $S$ satisfies $Q 1_S=8 dot 1$ since each exterior vertex sees eight points of $S$. Hence $Q m=448 dot 1$.])

#b([摩尔图的公共邻点条件给出 $A^2+A=56I+J$，其中 $J$ 全为一。记 $e=1_({x})$，代入得],[The common-neighbor condition gives $A^2+A=56I+J$ with all-ones matrix $J$. Put $e=1_({x})$. Substitution gives])

$ Q 1_N=56e+1+7 dot 1_N, quad Q e=1_N+8e, $
$ Q g=(65+384+7) dot 1=456 dot 1. $
#b([故 $Q f=8 dot 1$。],[Thus $Q f=8 dot 1$.])

#pagebreak()
#top([2],[恢复完整独立集],[Recovering the full independent set])
#b([在任意点 $z$ 上，刚才的方程读作],[At each vertex $z$ the equation reads])

$ 8f(z)+sum_(u in N(z)) f(u)=8. $
#b([非负整数性立即给出 $f(z)$ 只能取零或一。当它取一时，所有邻点都取零。因此其支集 $T$ 独立。对全部点求和，左边每个支集点计入 65 次，故],[Nonnegative integrality forces $f(z)$ to be zero or one. At a one, every neighbor has value zero, so its support $T$ is independent. Summing counts every support point 65 times. Thus])

$ 65 dot op("card")(T)=8 dot 3250, quad op("card")(T)=400. $
#b([在 $C$ 内求和，$g$ 的总和为 $49 dot 399$。原有每个成员保留 343 点，因此],[On $C$ the sum of $g$ is $49 dot 399$. Each existing member retains 343 points, so])

$ op("card")(T inter C)=49 dot 399-56 dot 343=343. $
#b([这说明 $T$ 紧邻 $C$ 且删除 $x$。其在 $N$ 中的部分是第 98 篇的补块，与每个已有块只交一点，故不在原族中。由 #prior("89")，删除 $x$ 的紧邻集至多 57 个，故补集唯一。],[Thus $T$ is tight with $C$ and omits $x$. Its block on $N$ meets each old block once by Paper 98, so it is new. Uniqueness follows from the cap of 57 neighbors deleting $x$ in #prior("89").])

#note(b([Lean 证明非负性、残差方程及新紧邻集存在性，唯一性使用已有上界。7 度复算逐个移除并恢复 10,500 个完整集合实例。],[Lean proves nonnegativity, the residual equation and existence of the new neighbor. Uniqueness uses the earlier cap. The degree-seven test removes and recovers 10,500 whole-set instances.]))
#code("Trade.Family97.le99 · res99 · complete99")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
