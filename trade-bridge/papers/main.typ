#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([紧交换森林的分量规模上界],[A size bound for components of the tight exchange forest])
  set document(title:if zh {"紧交换森林的分量规模上界"} else {"A size bound for components of the tight exchange forest"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XC  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 90 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 90]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([假设存在 57 度摩尔图。以其中的 400 点独立集为顶点，每次交换 57 点时连边。该图的每个连通分量至多含 763 个独立集。],[For a hypothetical degree-57 Moore graph, join two independent 400-sets when one adds 57 points to the other while deleting as many. Each connected component of this exchange graph contains at most 763 sets.])

#sub([定理与计数对象],[The theorem and the objects counted])
#b([以单侧差集大小为距离。距离 57 的两集称为紧邻集。分量规模计不同独立集的个数。母图有 3250 个顶点。],[Use the one-sided difference size as distance. Two sets at distance 57 are tight neighbors. Component size counts distinct independent sets. The ambient graph has 3250 vertices.])

#boxy[#b([若有限族 $M$ 对取紧邻集封闭，且其中任意两项可经紧交换相连，则其大小至多为 763。],[A finite family $M$ closed under taking tight neighbors, with every pair connected by a tight walk, has size at most 763.])]
#b([#prior("80") 利用直径五和统一度数界得到 262,814。改进有两个来源。#prior("86") 把直径降至四。#prior("88") 和 #prior("89") 分别限制每个方向的大小以及能到达第二层的方向数。],[The bound 262,814 in #prior("80") used diameter five and a uniform degree cap. Two improvements matter. #prior("86") lowers the diameter to four. The results of #prior("88") and #prior("89") control the size of each outward group and the number of groups reaching a second layer.])

$ 1+363+57 dot 7=763. $
#b([只有一个方向能延伸时，七点上界的前提不成立，须另证。],[When only one direction extends, the seven-point estimate loses its premise and needs a separate argument.])

#pagebreak()
#top([1],[找到一个两步中心],[Finding a center of radius at most two])
#b([空族直接满足结论。设 $M$ 非空。先找 $C in M$，使得从它出发不存在三步不立即折返的游走。不立即折返指连续三项的首尾不同。],[The empty case is immediate. For nonempty $M$, seek a member $C$ from which no three-step walk without immediate reversal starts. Avoiding immediate reversal means the first and last of each consecutive triple are distinct.])

#b([假设每个成员都能开始这样的三步。任选一条，取第二项 $B$。它有两个不同的邻集。由封闭性，从 $B$ 又有三步，记作],[Suppose every member starts such a walk. Take the second vertex $B$ of one of them. It has two distinct neighbors. By closure we can start another three steps at $B$, say])

$ B arrow.r P arrow.r Q arrow.r R. $
#b([在原来的两个邻集中选一个不同于 $P$ 的 $X$，接到左边。现在 $P$ 的两侧各有两步。再从 $P$ 开始三步，首步最多与一侧重合。把另一侧反向接上，就得到五步不立即折返的游走，违反 #prior("86")。],[Prepend an original neighbor $X$ distinct from $P$. There are now two steps on either side of $P$. Start three steps at $P$. Their first step can agree with at most one side. Prepending the other side toward $P$ gives five steps without immediate reversal, contradicting #prior("86").])

#b([所以所求的 $C$ 存在。从 $C$ 到任意成员的最短路都不立即折返，故长度至多为二。Lean 对游走长度归纳。若已走到第二层，下一步只能折返，否则就从中心产生三步。],[Thus such a $C$ exists. A shortest path from it to any member avoids immediate reversal and has length at most two. Lean uses induction on walks. At the second layer any step except a reversal would yield three steps from the center.])

#code("Trade.center90 · Trade.component90")
#pagebreak()
#top([2],[分层求和与单方向例外],[Layer count and the single-direction case])
#b([记 $L$ 为中心的紧邻集族，$K$ 为其中可向外继续走一步的成员。对 $B in K$，记 $f(B)$ 为其在 $M$ 中除中心以外的邻集。中心、第一层和各 $f(B)$ 的并覆盖 $M$。],[Let $L$ be the neighbors of the center and $K$ those allowing a further outward step. For $B in K$ let $f(B)$ contain its neighbors in $M$ except the center. These groups together with the center and first layer cover $M$.])

#tab((1.4fr,1fr,1.4fr,1fr),[#b([延伸数],[Extending])],[#b([一层],[First])],[#b([二层上界],[Second])],[#b([合计],[Total])],[0],[400],[0],[401],[1],[363],[399],[763],[$>=2$],[363],[$57 dot 7$],[763])
#b([没有延伸时，用 #prior("80") 的度数界 400。有延伸时，中心已有两步见证，度数至多 363。若只有一个延伸方向，该邻集的度数至多 400，扣除中心后余下至多 399。],[With no extension, apply the degree bound 400 of #prior("80"). Any extension gives a two-step witness and lowers the central bound to 363. With just one direction its neighbor has degree at most 400, leaving at most 399 after excluding the center.])

#b([若至少两个方向能延伸，对每个 $B$ 选另一个方向作见证。由 #prior("88")，每组至多七项。由 #prior("89")，组数至多 57。表中各行即得。],[With at least two directions, choose another one as a witness for each $B$. By #prior("88") each group has at most seven members. By #prior("89") there are at most 57 groups. This proves the table.])

#note(b([Lean 核验中心存在、分层界及完整分量定理。程序枚举放宽后的层数约束。763 是否可达仍未知，结论不决定母图的存在性。],[Lean checks the center, layer bounds and full component theorem. The script enumerates relaxed layer constraints. Attainment at 763 and existence of the ambient graph remain open.]))
#code("Trade.layers90 · Trade.radius90 · Trade.component90")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
