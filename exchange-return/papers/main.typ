#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([四步紧交换的两个回归点],[Two returning vertices along four tight exchanges])
  set document(title:if zh {"四步紧交换的两个回归点"} else {"Two returning vertices along four tight exchanges"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XCI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 91 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 91]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，四步不立即折返的紧交换恰有两个点在首步被删除、末步被加回。其中一个在中间重现，另一个只在首尾出现。],[In a hypothetical degree-57 Moore graph, exactly two points deleted at the first step return at the last step of a four-step tight walk without immediate reversal. One recurs midway and the other appears only at the ends.])

#sub([两个不同的出现模式],[Two distinct membership patterns])
#b([令 $A,B,C,D,E$ 为依次相邻的 400 点独立集。相邻表示单侧差集大小为 57，隔两步的集合不同。考察以下交集。],[Let $A,B,C,D,E$ be successive independent 400-sets. Consecutive sets differ by 57 additions, and sets two steps apart are distinct. Consider])

$ L=(A without B) inter (E without D), quad H=(B without A) inter (D without E). $
#boxy[#b([定理　$L$ 中每种模式恰出现一次。],[Theorem　Each pattern below occurs exactly once in $L$.])]
#tab((1.8fr,1fr,1fr,1fr,1fr,1fr),[#b([点],[Point])],[$A$],[$B$],[$C$],[$D$],[$E$],[$x$],[1],[0],[1],[0],[1],[$w$],[1],[0],[0],[0],[1])
#b([由 #prior("85")，$L$ 至少有两点，$H$ 至多有八点，且存在表中的 $x$。由 #prior("74")，$A inter (C without B)$ 只有一点，故 $L inter C$ 恰为单点集。],[By #prior("85"), $L$ has at least two points, $H$ has at most eight and $x$ exists. By #prior("74"), $A inter (C without B)$ is a singleton. Thus $x$ is the only member of $L inter C$.])

#b([剩下的问题是 $C$ 外还允许多少个回归点。],[It remains to bound the number of returning points outside $C$.])

#pagebreak()
#top([1],[两个邻域的交叠],[Overlap of two neighborhoods])
#b([取 $w in L without C$。它一直在 $B,C,D$ 之外。由 #prior("83")，每次紧交换只替换其八个集内邻点中的一个。两次交换后，至少六个原邻点仍在 $D$ 中。],[Take $w in L without C$. It lies outside $B,C,D$. By #prior("83"), each tight step replaces exactly one of its eight neighbors in the current set. At least six original neighbors remain in $D$ after two steps.])

#b([由于 $w$ 属于首尾两个独立集，这些邻点均在 $H$ 内。若另有不同的 $v in L without C$，两点在母图中至多有一个公共邻点，故用 $s$ 表示集合大小时有],[As $w$ belongs to the independent sets at both ends, these neighbors lie in $H$. A second vertex $v in L without C$ would share at most one neighbor with $w$. Writing $s$ for cardinality gives])

$ s(H)>=s(N(w) inter H)+s(N(v) inter H)-1>=11. $
#b([这与八点上界矛盾。故 $L without C$ 恰有一点。证明只限制可能出现的路径，没有给出四步实例。],[This contradicts the cap of eight. Hence exactly one point lies in $L without C$. The argument constrains a putative path without constructing one.])

#sub([低度检验],[Lower-degree check])
#b([程序从 7 度霍夫曼–辛格尔顿图的第一个 15 点独立集出发，枚举 41,160 条四步游走，排除立即折返。仅 2520 条同时出现表中的两种模式各一次。],[From the first independent 15-set of the degree-seven Hoffman–Singleton graph the script enumerates 41,160 four-step walks without immediate reversal. Only 2520 have exactly one of each pattern in the table.])

#code("Trade.Four.floor91 · Four.return91")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
