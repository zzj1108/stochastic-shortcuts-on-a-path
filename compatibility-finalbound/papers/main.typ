#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([坐标条件下的 408 与 441 两层上界],[Bounds of 408 and 441 under a coordinate hypothesis])
  set document(title:if zh {"坐标条件下的 408 与 441 两层上界"} else {"Bounds of 408 and 441 under a coordinate hypothesis"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXX  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 19 日],[WORKING MANUSCRIPT   /   19 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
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
  #sans(b([组合数学  /  网络优化   ·   第 120 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 120]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([在明确的局部坐标假设下，中心有 57 个紧邻集时，半径二分量至多有 408 个成员。所有满足相应假设的紧交换连通分量至多有 441 个成员。],[Under a local chart hypothesis a radius-two component with 57 neighbors at its center has at most 408 members. The corresponding bound for general connected tight-exchange components is 441.])

#sub([对象与假设],[Objects and assumptions])

#b([在假设的 57 度摩尔图中，以 400 点独立集为顶点，恰好替换 57 点时连边。取一个非空连通分量 $M$，由 #prior("100") 所用的中心定理，存在中心 $C$，所有成员到它至多两步。],[In a hypothetical degree-57 Moore graph join independent 400-sets when exactly 57 points change. In a nonempty component $M$ the center lemma used in #prior("100") gives a center $C$ within two steps of every member.])

#b([记 $L$ 为中心的全部紧邻集。若有 57 个且都删去 $x$，要求对应平面满足 #prior("119") 的坐标条件，即每个不共点三元组有 #prior("116") 的局部坐标且 $O != Q$。分量定理对每个可能中心作此要求。],[Write $L$ for all tight neighbors of the center. When 57 neighbors omit the same $x$, require the charts of #prior("119") for every nonconcurrent triple, as in #prior("116") with $O != Q$. The component theorem imposes this for every possible center.])

#b([若有第二层，取任一不回退的两步路径。由 #prior("95")，它放回的唯一中心点被所有紧邻集删去。],[If the second layer exists, any nonreturning two-step walk restores one center point omitted by all first neighbors, by #prior("95").])

#pagebreak()
#top([2],[饱和与一般上界],[Saturated and general bounds])

#b([当中心度为 57 时，#prior("103") 说明其他中心点仅被删八次。因此每条两步路径都放回同一个 $x$，所有第二层成员都是 #prior("107") 意义下的分支。],[At degree 57 every other center point is omitted only eight times by #prior("103"). Every two-step extension thus restores the same $x$ and is an arm in the sense of #prior("107").])

#b([由 #prior("96") 的边界定理，每条基线至多有七个分支。按 #prior("119")，至多八条能有七个。即使只对第二层使用并集上界，仍有],[By the edge bound of #prior("96") each base has at most seven arms. At most eight have seven by #prior("119"). Even a union bound gives])

$ abs(M) <= 1+57+57 dot 6+8=408. $

#b([若超过 441，第 100 篇的半径二定理强制中心度为 57，随即与上式矛盾。空分量或无第二层时也满足相应上界。],[Above 441 the radius-two theorem of Paper 100 forces degree 57 at the center, contradicting this bound. Empty sets and missing second layers cause no exception.])

#b([坐标条件尚未从母图公理推出。去掉它时，本系列仍保留第 100 篇的 457 上界。],[The chart condition has not been derived from the graph axioms here. Without it the earlier bound of 457 remains available.])

#sub([核验范围],[Verification scope])
#code("recover120 · layers120 · radius120 · component120")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
