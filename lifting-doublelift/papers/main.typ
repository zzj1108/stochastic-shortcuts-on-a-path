#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([两条缺线的同时提升与 441 取等的排除],[Simultaneous lifting rules out equality at 441])
  set document(title:if zh {"两条缺线的同时提升与 441 取等的排除"} else {"Simultaneous lifting rules out equality at 441"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXLVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 19 日],[WORKING MANUSCRIPT   /   19 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(12.6pt,13.1pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(0.80em,0.63em),justify:true,spacing:0.86em)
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
  #sans(b([组合数学  /  网络优化   ·   第 147 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 147]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在假设的 57 度直径二摩尔图中，以 400 点独立集为顶点，两个集合各有 57 个点在对方之外时相邻。第 140 篇证明若连通分量达到 441，则可选中心 C，其全部 55 个邻集共同删去 x。],[In a hypothetical degree-57 Moore graph of diameter two, join independent 400-sets if each has 57 points outside the other. Paper 140 shows that a component of size 441 would admit a center C with exactly 55 neighbors, all omitting a point x of C.])
#sub([主要结论],[Result])
#b([任意共同删点的 55 个紧邻集都能同时补入两个新的紧邻集，分别实现第 140 篇的两条缺线。因此紧交换图不存在大小为 441 的连通分量。],[Any family of 55 tight neighbors with a common deletion admits two distinct new tight neighbors realizing the two missing traces of Paper 140. Consequently no component of the tight exchange graph has size 441.])
#boxy(align(center,[$ 55 + 2 = 57 $]))
#note(b([前置结果],[Background]) + [  ] + prior("140") + [ · ] + prior("141") + [ · ] + prior("146"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([先处理指定的八点集 P。若它与每条旧线恰交一次，且含一个重数七的点 y，那么其余七点不与 y 同在旧线上。第 141 篇给出候选集大小为八，故候选集就是 P。第 146 篇据此产生原图中的完整独立集。],[First prescribe an eight-point set P meeting every old line exactly once and containing a sevenfold point y. None of its other points lies on an old line through y. The candidate of Paper 141 has size eight and hence equals P. Paper 146 now supplies a full independent set in the original graph.])
#boxy(align(center,[$ P_1 = U union {o} quad P_2 = T union {o} $]))
#b([第 140 篇把十四个七次点分为两个不交的七点集 U 和 T。分别加上唯一六次点 o 后，两条线都满足上述条件。它们在同一旧族上分别提升，迹不同保证新邻集不同。若连通分量大小为 441，新邻集必须也在分量中，违反中心只有 55 个邻集的结论。],[Paper 140 splits the fourteen sevenfold points into disjoint seven-sets U and T. Adjoining the unique sixfold point o gives two traces satisfying the criterion. Both lifts use the same original family. Distinct traces force distinct new neighbors. In a component of size 441 these neighbors must also belong to the component, contradicting the required center degree.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([DoubleLiftMain.lean]). #b([关键定理],[Key declarations]) #code([prescribed147, double147, no441_147]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
