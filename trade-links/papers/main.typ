#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([四步路径内侧顶点的度数界],[Degree bounds at the inner vertices of a four-step path])
  set document(title:if zh {"四步路径内侧顶点的度数界"} else {"Degree bounds at the inner vertices of a four-step path"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXXVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 88 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 88]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图的紧交换森林中，四步路径上紧靠中心的两个顶点各自至多有八个邻集。这一上界包括通向中心的那一步。],[In the tight exchange forest of a hypothetical degree-57 Moore graph, each of the two vertices immediately beside the center of a four-step path has degree at most eight. The edge toward the center is included.])

#sub([固定另一侧],[Fixing the other side])
#b([顶点为 400 点独立集，新增 57 点时连边。固定一段三步路径 $B,C,D,E$，即依次紧邻，且 $B!=D,C!=E$。在 $B$ 的另一侧选任意紧邻集 $A!=C$。],[Vertices are independent 400-sets and edges add 57 points. Fix three consecutive steps $B,C,D,E$ with $B!=D,C!=E$. Choose any tight neighbor $A$ of $B$ other than $C$.])

#boxy[#b([固定的三步已经决定唯一一点 $x$。每个可选的 $A$ 都必须包含它。],[The three fixed steps determine a single vertex $x$ that every eligible $A$ must contain.])]
$ {x}=C inter (E without D)=C inter (A without B). $
#b([第一个集合为单点集由 #prior("74") 得到。对每个 $A$，五项满足 #prior("85") 的条件，故两个单点集相等。这使得 $x$ 与 $A$ 的选择无关。],[The first set is a singleton by #prior("74"). For each $A$, the five sets satisfy #prior("85"), identifying the two singletons. Thus $x$ is independent of the choice of $A$.])

#note(b([只有 $B$ 确有其他紧邻集时才需要推得 $x$ 在 $B$ 外。若没有，度数已经是一。],[We need to infer absence of $x$ from $B$ only if another neighbor exists. Otherwise the degree is already one.]))
#pagebreak()
#top([1],[为什么只剩七个位置],[Why seven places remain])
#b([假设至少有一个可选的 $A$。上式说明 $x$ 在 $C$ 内且在 $B$ 外。于是从 $B$ 看，所有紧邻集都新增同一个点 $x$，其中也包括 $C$。],[Assume at least one eligible $A$ exists. The identity places $x$ in $C$ and outside $B$. Consequently every tight neighbor of $B$ adds $x$, including $C$ itself.])

#b([由 #prior("87")，所有新增 $x$ 的目标集合合计至多八个。去掉 $C$ 后至多七个。对四步路径反向应用，就得到另一侧相同的度数限制。],[By #prior("87") there are at most eight targets adding $x$. Removing $C$ leaves at most seven. Reversing a four-step path gives the same degree restriction on the other side.])

#tab((1.8fr,1fr,1fr),[#b([位置],[Position])],[#b([总度数],[Degree])],[#b([向外],[Outward])],[$B$],[$<=8$],[$<=7$],[$D$],[$<=8$],[$<=7$])
#b([该论证要求另一侧有两步可走。它不限制中心 $C$ 的总度数为八，因为从中心向外未必新增同一点。],[The argument needs two steps on the opposite side. It does not bound the central degree by eight, since steps from the center need not add a common point.])

#sub([检验这一前提],[Testing the premise])
#b([7 度模型的 1500 条有向边中，每条边反向延伸的十四个选择按重复点分为七组，每组两个。这里没有把不同组强行视为同一组。],[For each of 1500 oriented edges of the degree-seven model the fourteen alternative neighbors split into seven groups of two by repeated vertex. That model does not force a single group.])

#code("Trade.common88 · inner88")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
