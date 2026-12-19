#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([七行剩余量的非负性与刚性],[Nonnegativity and rigidity of the seven-row residual])
  set document(title:if zh {"七行剩余量的非负性与刚性"} else {"Nonnegativity and rigidity of the seven-row residual"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 122 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 122]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([对七个共同加入同一外点的紧邻集，八行平衡权逐点支配已知重数。减法后的剩余量只能取零或一。],[For seven tight neighbors adding a common vertex, the eight-row weight dominates the known multiplicities pointwise. The residual takes only zero and one.])

#sub([逐点比较],[A pointwise comparison])

#b([在假设的 57 度摩尔图中，取 400 点独立集 $B$ 和 $x in.not B$。取七个不同的 400 点独立集，各替换 $B$ 的 57 点且都含 $x$。记出现重数为 $m$。沿用 #prior("121") 的记号],[Fix an independent 400-set $B$ and $x in.not B$ in a hypothetical degree-57 Moore graph. Take seven distinct independent 400-sets each replacing 57 points of $B$ and containing $x$. Write $m$ for multiplicity. As in #prior("121"), set])

$ P=N(x) inter B, quad Q=7 bold(1)_(B without P)+abs(N(dot) inter P). $

#b([邻接 $x$ 的点都被排除。在 $B$ 的其余位置，七行至多贡献七次。在 $x$ 处，权值为八而已知重数为七。],[All neighbors of $x$ are excluded. At remaining positions of $B$ there are at most seven contributions. At $x$ the weight is eight and the multiplicity seven.])

#pagebreak()
#top([2],[外部位置与整数性],[Exterior positions and integrality])

#b([取 $z$ 在 $B$ 外且不同于 $x$。若它出现过，则它和 $x$ 是同一次紧交换的新增点。由 #prior("81")，两者的公共邻点属于 $B$，故在 $P$ 内。因此 $Q(z)$ 至少为一。],[Take $z$ outside $B$ and distinct from $x$. If present, it and $x$ are additions in the same tight exchange. By #prior("81") their common neighbor belongs to $B$, hence to $P$. Thus $Q(z)$ is at least one.])

#b([若出现两次，两行在 $B$ 外共享两个顶点，违反 #prior("84")。因此 $m$ 逐点不超过 $Q$，自然数减法没有截断。],[Two occurrences would give two shared additions, contrary to #prior("84"). Thus $m$ never exceeds $Q$ and natural subtraction is exact.])

#b([令 $R=Q-m$。从八行平衡式减去七个独立集的邻接方程，得],[Put $R=Q-m$. Subtracting seven independent-set equations from the eight-row balance gives])

$ sum_(w in N(z)) R(w)+8R(z)=64-7 dot 8=8. $

#b([所有项非负，故 $R(z)$ 只能为零或一。],[All terms are nonnegative, forcing a binary residual.])

#sub([核验范围],[Verification scope])
#code("le122 · row122")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
