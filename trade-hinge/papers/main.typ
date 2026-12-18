#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([沿紧交换追踪母图邻点],[Tracking ambient neighbors along tight exchanges])
  set document(title:if zh {"沿紧交换追踪母图邻点"} else {"Tracking ambient neighbors along tight exchanges"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXXIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 83 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 83]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，只要一个顶点在紧交换前后都处于独立集外，它在集内的八个邻点恰好换掉一个。沿多步交换累积这个变化量，可以限制首尾重合的顶点数。],[In a hypothetical degree-57 Moore graph a vertex outside both ends of a tight exchange replaces exactly one of its eight neighbors in the set. Accumulating these changes limits how many vertices can recur at the ends of a walk.])

#sub([邻点集的变化],[Changes of neighbor sets])
#b([每个集合都是 400 点独立集。紧交换 $S arrow.r T$ 新增和删去各 57 点。对外点 $x$ 记 $L_S(x)=N(x) inter S$，其大小为八。令 $s$ 表示集合大小。],[Use independent 400-sets. A tight move from $S$ to $T$ adds and deletes 57 vertices each. For an outside vertex $x$, write $L_S(x)=N(x) inter S$, of size eight. Let $s$ denote cardinality.])

$ s(L_S(x) without L_T(x))=s(L_T(x) without L_S(x))=1. $
#b([由 #prior("73") 的完美码公式，$x$ 在新增点中恰有一个邻点。反向交换也成立。对任意固定点集 $P$，丢失的一个点至多使交数下降一。],[By the perfect code formula of #prior("73"), exactly one addition is adjacent to $x$. Reverse the exchange for deletions. For any fixed set $P$, losing one vertex reduces the intersection count by at most one.])

$ s(P inter L_S(x))<=s(P inter L_T(x))+1. $
#boxy[#b([沿连续 $k$ 步，若 $x$ 始终在外，则首尾两个邻点集至少重合 $8-k$ 点。],[Over $k$ steps with $x$ always outside, the initial and final neighbor sets share at least $8-k$ points.])]
#b([取 $P$ 为起始邻点集，逐步相加即得。中途进入独立集的顶点必须单独处理。],[Take the initial neighbor set as $P$ and add the inequalities. A vertex entering an intermediate set requires separate treatment.])

#pagebreak()
#top([1],[两个外点的限制],[A restriction for two outside vertices])
#b([考虑一串紧交换，首项为 $A$，末项为 $D$，中间部分从 $B$ 到 $C$ 共 $k$ 步。设 $x$ 属于首尾两项却避开所有中间项。],[Consider a tight walk starting at $A$ and ending at $D$, with $k$ intermediate steps from $B$ to $C$. Let $x$ belong to both ends and none of the intermediate sets.])

$ H=(B without A) inter (C without D). $
#b([由于 $A,D$ 都独立，$x$ 在 $B inter C$ 中的邻点全部位于 $H$。因此 $x$ 至少邻接 $H$ 中的 $8-k$ 个点。若另有不同的 $y$ 也满足条件，两者最多有一个公共邻点。],[By independence of $A,D$, every neighbor of $x$ in $B inter C$ belongs to $H$. Hence $x$ sees at least $8-k$ vertices of $H$. Another such vertex $y$ shares at most one neighbor with $x$.])

$ 2(8-k)<=s(N(x) inter H)+s(N(y) inter H)<=s(H)+1. $
#tab((2fr,1fr,1fr,1fr),[#b([中间步数],[Inner steps])],[1],[2],[3],[#b([所需最小点数],[Required size])],[13],[11],[9])
#sub([核验范围],[Verification scope])
#b([Lean 验证单步变化、交数递推和双点计数。上表由相加得到。程序核验 7 度图上的 42,000 组有向紧交换和外点，每次三个邻点保留两个。],[Lean verifies the one-step change, intersection recurrence and two-vertex bound. Summation gives the table. For 42,000 oriented exchanges with an outside vertex in the degree-seven model, two of three neighbors persist.])

#code("Trade.change83 · loss83 · collision83 · overlap83")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
