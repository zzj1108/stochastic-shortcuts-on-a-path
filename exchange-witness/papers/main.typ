#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([四步路径两端在中心之外的三个公共点],[Three shared exterior points at the ends of a four-step path])
  set document(title:if zh {"四步路径两端在中心之外的三个公共点"} else {"Three shared exterior points at the ends of a four-step path"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XCIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 93 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 93]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([假设存在 57 度摩尔图。在四步不立即折返的紧交换中，两端独立集共有 220 点，其中恰有三点位于中心独立集外。由此确定两端相对中心共同删除了 27 点。],[For four tight exchanges without immediate reversal in a hypothetical degree-57 Moore graph, exactly three of the 220 points common to the endpoints lie outside the central set. The two ends delete 27 common points relative to the center.])

#sub([按中心划分两端交集],[Splitting the endpoint intersection])
#b([令 $A,B,C,D,E$ 是依次相邻的 400 点独立集。每步新增 57 点，隔两步的两集不同。由 #prior("79")，从 $A$ 到 $C,E$ 的单侧差集大小分别为 105 和 180。],[Let $A,B,C,D,E$ be independent 400-sets, each step adding 57 points and sets two steps apart distinct. By #prior("79"), one-sided distances from $A$ to $C,E$ are 105 and 180.])

#boxy[#b([以 $C$ 为基准，端点的全部成员计数如下。],[Relative to $C$ the complete endpoint counts are as follows.])]
#tab((1.4fr,1fr,1fr,1fr,1fr),[ ],[$A inter E$],[$A without E$],[$E without A$],[#b([均无],[Neither])],[$C$],[217],[78],[78],[27],[$V without C$],[3],[102],[102],[2643])
#b([由 #prior("85")，有唯一一点 $x$ 属于 $A,C,E$ 而避开 $B,D$。以下先看 $D$ 已经含有的点，再看最后一步加入的点。],[By #prior("85") a unique point $x$ belongs to $A,C,E$ while avoiding $B,D$. First count points already in $D$, then those added in the last step.])

#note(b([表中外部有 2850 点，最后一列由各行总数扣除前三项得到。],[There are 2850 exterior vertices. The last column follows by subtraction from the row totals.]))
#pagebreak()
#top([1],[一个保留点与两个新增点],[One retained point and two arrivals])
#b([由 #prior("82") 的三步交数公式，$A inter (D without C)$ 只有一点。若它不属于 $E$，从 $D$ 到 $C,E$ 的两次交换就都删去了它。这两次交换都新增 $x$，故由 #prior("87") 它邻接 $x$，违反 $A$ 的独立性。],[By the three-step counts of #prior("82"), $A inter (D without C)$ is a singleton. If absent from $E$, its point would be deleted by both moves from $D$ to $C,E$. Both add $x$, so by #prior("87") it would be adjacent to $x$, violating independence of $A$.])

#b([另一方面，从 $A$ 看末步，距离从 147 变成 180。由 #prior("78")，$E without D$ 中恰有三个点属于 $A$。其中只有 $x$ 属于 $C$，因此另有两个外部点。],[Viewed from $A$, the last step takes distance 147 to 180. By #prior("78") precisely three points of $E without D$ lie in $A$. Only $x$ is in $C$, leaving two more exterior points.])

$ op("card")((A inter E) without C)=1+2=3. $
#b([于是三重交集大小为 $220-3=217$。两端分别保留中心的 295 点，故共同删除的点数是 $400-2 dot 295+217=27$。],[The triple intersection has size $220-3=217$. Each end retains 295 central vertices, so the common deletion count is $400-2 dot 295+217=27$.])

#note(b([7 度对照程序在一个基点检验 2520 条具有交替点的游走，外部交数也为三，内部共同删除数为七。],[At one base of the degree-seven model, 2520 walks with an alternating point also have three shared exterior vertices, with seven common deletions.]))
#code("Trade.Four.outside93 · Four.core93")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
