#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([满基线的共点性与八线界],[Concurrency and an eight-line bound for full bases])
  set document(title:if zh {"满基线的共点性与八线界"} else {"Concurrency and an eight-line bound for full bases"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 119 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 119]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([若每个不共点三元组都具备规定的七元域局部坐标，所有满基线都属于同一线束，因而至多八条。],[If every nonconcurrent triple admits the specified local chart over the field of seven elements, all full bases lie in one pencil. There are at most eight.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([坐标假设的量词],[Quantifying the chart assumption])

#b([有七个不同分支的基线称为满基线。对 $L$ 中每个由不同且不共点的基线组成的有序三元组，假设存在满足 #prior("116") 各条件且 $O != Q$ 的坐标数据。不同三元组可用不同坐标。],[A full base has seven distinct arms. For each ordered triple of distinct nonconcurrent bases in $L$, assume the chart data of #prior("116") with $O != Q$. Different triples may use different charts.])

#b([这一假设只用于调用 #prior("118") 的三角形排除定理。计数部分仅使用射影平面公理。],[The assumption is used only to invoke the triangle exclusion of #prior("118"). The count itself uses plane incidence.])

#pagebreak()
#top([2],[由局部禁形得到线束],[From a forbidden triangle to a pencil])

#b([若满基线少于两条，上界直接成立。否则固定两条满基线 $B,E$，记其唯一交点为 $p$。若另一条满基线 $H$ 不过 $p$，则三线没有公共点，坐标假设适用。],[With fewer than two full bases the bound is immediate. Otherwise fix two full bases $B,E$ meeting at $p$. If another full base $H$ misses $p$, the triple has no common point and admits the assumed chart.])

#b([第 118 篇排除了这种情形。因此每条满基线都经过同一个 $p$。由 #prior("101")，有],[Paper 118 rules this out. Thus every full base passes through the same point $p$. By #prior("101"),])

$ abs({B in L : B " full"}) <= abs({B in L : p in B}) = 8. $

#b([程序在标准七阶射影平面上检查了 1596 对不同直线的线束大小。这个复算不证明八条满基线能同时在母图中实现。],[The program checks pencil sizes for all 1,596 line pairs in the standard plane of order seven. This does not establish simultaneous realization of eight full bases in the graph.])

#sub([核验范围],[Verification scope])
#code("pencil119 · cap119")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
