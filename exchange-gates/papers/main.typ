#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([两步延伸迫使所有紧邻集共同删除一点],[A two-step extension forces a common deletion])
  set document(title:if zh {"两步延伸迫使所有紧邻集共同删除一点"} else {"A two-step extension forces a common deletion"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XCV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 95 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 95]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，若从一个 400 点独立集出发能作两步不立即折返的紧交换，则它的全部紧邻集至多有 57 个。此前的 57 上界只计入可继续延伸的方向。],[If two tight steps without immediate reversal start at an independent 400-set in a hypothetical degree-57 Moore graph, it has at most 57 tight neighbors in total. The earlier bound of 57 counted extendible directions only.])

#sub([统一删除点],[A common deleted vertex])
#b([紧交换指单侧差集大小为 57。固定两步 $C,B,A$，其中 $C!=A$。由 #prior("74")，下面的集合只有一点。],[A tight step has one-sided difference size 57. Fix two steps $C,B,A$ with $C!=A$. By #prior("74") the following set is a singleton.])

$ {x}=C inter (A without B). $
#boxy[#b([定理　对任意与 $C$ 紧邻的 $D$，都有 $x in C without D$，无须 $D$ 还能向外延伸。],[Theorem　For every tight neighbor $D$ of $C$ we have $x in C without D$, including neighbors admitting no further outward step.])]
#b([若 $D=B$，结论直接来自定义。否则 $A,B,C,D$ 是三步不立即折返的游走。由 #prior("84")，前两步的交替点不在末项。由于],[For $D=B$ the definition suffices. Otherwise $A,B,C,D$ is a three-step walk without immediate reversal. By #prior("84") the alternating point of the first two steps is absent from the last set. Since])

$ A inter (C without B)=C inter (A without B), $
#b([这个交替点正是已固定的 $x$。这样只用原有的两步及一条任意的边就能确定所有邻集的共同删除点。],[the alternating point is exactly the fixed $x$. The original two steps and an arbitrary edge suffice to force the common deletion.])

#pagebreak()
#top([1],[从一个点限制全部方向],[Bounding all directions from one point])
#b([取任意 $t$ 个紧邻集。每个都删去 $x$，所以都含八个 $x$ 的邻点。这些点在 $C$ 外。由 #prior("87")，每个外点至多被八个紧邻集新增。双计得],[Take any $t$ tight neighbors. Each deletes $x$ and thus contains eight neighbors of $x$, all outside $C$. By #prior("87") each outside point is added by at most eight neighbors. Double counting gives])

$ 8t<=8 dot 57, quad t<=57. $
#b([这也就是 #prior("89") 的指定删除点界。取逆否命题，若某顶点度数至少 58，它的所有邻集都只能立即返回，故整个分量是星形。],[This is the fixed-deletion estimate of #prior("89"). Contrapositively, at degree at least 58 every neighbor can only return, so the component is a star.])

#tab((2fr,1fr,1fr),[#b([两步见证下],[With two steps])],[#prior("80")],[#b([本文],[Here])],[#b([总度数上界],[Total degree cap])],[363],[57])
#sub([为何保留前提],[Why the hypothesis matters])
#b([7 度模型中，程序检查 21,000 条定向两步游走。由两步指定的点只被十五个邻集中的七个删去。三步交替规律在该模型中并不普遍成立。],[The degree-seven script checks 21,000 oriented two-step walks. Only seven of fifteen neighbors delete the selected point. The three-step alternation rule need not hold in that model.])

#note(b([没有两步见证的顶点仍适用一般上界 400。],[The general bound of 400 still applies to vertices without a two-step witness.]))
#code("Trade.allDelete95 · degree95 · twoLayer95")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
