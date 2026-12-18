#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([不折返的紧交换至多五步],[At most five tight exchanges without immediate reversal])
  set document(title:if zh {"不折返的紧交换至多五步"} else {"At most five tight exchanges without immediate reversal"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 79 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 79]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([假设存在 57 度摩尔图。其 400 点独立集之间的紧交换，只要不立即折返，最多能连续进行五次。紧交换图的每个连通分量都是直径至多为五的树。],[In a hypothetical degree-57 Moore graph, a walk of tight exchanges between independent 400-sets has at most five steps if it never immediately reverses. Each component of the tight exchange graph is a tree of diameter at most five.])

#sub([游走与精确距离],[Walks and exact distances])
#b([每一步删去 57 点并新增 57 点。若任意连续三项中首尾不同，称游走不立即折返。记 $R$ 为起点，$d$ 为当前集合与 $R$ 的单侧差集大小。],[Each step deletes and adds 57 points. A walk has no immediate reversal when the first and last entries of each consecutive triple differ. Let $R$ be its starting set and $d$ the one-sided difference from $R$.])

#boxy[#b([定理　每个实际出现的步数都对应下列唯一的距离与交集大小。],[Theorem　Every attained step number has the following unique distance and intersection size.])]
#tab((1.8fr,1fr,1fr,1fr,1fr,1fr,1fr),[#b([步数],[Steps])],[0],[1],[2],[3],[4],[5],[$d$],[0],[57],[105],[147],[180],[207],[#b([交集],[Overlap])],[400],[343],[295],[253],[220],[193])
#b([没有正长度的不立即折返闭游走，因此没有简单环。每条最短路都不立即折返，故分量直径也受同一上界限制。该结论允许孤点，亦未断言存在长度五的路。],[No positive walk without immediate reversal is closed, so simple cycles are impossible. Every shortest path avoids immediate reversal, giving the same diameter bound. Isolated vertices are allowed and a path of length five is not asserted to exist.])

#note(b([这里的树结构描述的是独立集之间的关系，母图中的边仍按原定义。],[The tree structure concerns relations among independent sets. Edges of the ambient graph retain their original meaning.]))
#pagebreak()
#top([1],[为何下一步只能向外],[Why the next step goes outward])
#b([在当前集合 $B$，对每个紧邻集 $A$，令 $q(A)$ 为 $R$ 中落在 $A without B$ 的点数。若 $A,C$ 是不同紧邻集，由 #prior("76") 的配对界得],[At the current set $B$, assign each tight neighbor $A$ the number $q(A)$ of points of $R$ in $A without B$. For distinct neighbors $A,C$, the matching bound of #prior("76") gives])

$ q(A)+q(C)<=58. $
#b([由 #prior("78")，任何使距离下降的邻集都具有下表中的高交数。远离基点的邻集则具有低交数。],[By #prior("78"), every inward neighbor has the large count shown below. Outward neighbors have the small count.])

#tab((1.4fr,1fr,1fr,1fr,1fr,1fr),[$d$],[57],[105],[147],[180],[207],[#b([向内],[Inward])],[57],[49],[43],[36],[31],[#b([向外],[Outward])],[1],[1],[3],[4],[–])
#b([首步之后，前一个集合是向内邻集。由于 $31+31>58$，每个位置至多有一个向内邻集。如果不立即返回，就只能向外，此时在新位置上，刚离开的集合又是唯一的向内邻集。归纳到 207 后不再有向外选项。],[After the first step the preceding set is inward. Since $31+31>58$, there is at most one inward neighbor. Avoiding reversal forces an outward step. At the new position the previous set is again the unique inward neighbor. Induction ends at 207 where there is no outward option.])

#note(b([Lean 对不立即折返的游走归纳，证明路径表、长度界和端点互异。程序从整数条件重算每一步，并给出 7 度对照图中的四环。],[Lean proves the profile, length bound and distinct endpoints by induction on walks without immediate reversal. The script recomputes each step from the inequalities and exhibits a four-cycle at degree seven.]))
#code("Trade.Reduced · profile79 · forest79")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
