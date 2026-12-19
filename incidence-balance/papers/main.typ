#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([共同加入一点的八行平衡式],[An eight-row balance law for a common addition])
  set document(title:if zh {"共同加入一点的八行平衡式"} else {"An eight-row balance law for a common addition"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 121 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 121]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([固定一个外点，考虑所有把它加入的紧交换。我们给出一个整数权函数，它的总质量和逐点邻域方程都与八个独立集的叠加相同。],[Fix an exterior vertex and consider tight exchanges adding it. An integer weight has the mass and neighborhood equations of the sum of eight independent sets.])

#sub([问题与构造],[Problem and construction])

#b([在假设的 57 度摩尔图中，固定 400 点独立集 $B$ 和外点 $x$。每个外点邻接八个集内点。令 $P=N(x) inter B$，记 $h(z)=abs(N(z) inter P)$。定义],[In a hypothetical degree-57 Moore graph fix an independent 400-set $B$ and an outside vertex $x$. Each exterior vertex sees eight members. Put $P=N(x) inter B$ and $h(z)=abs(N(z) inter P)$. Define])

$ Q(z)=7 bold(1)_(B without P)(z)+h(z). $

#b([这个构造的动机是 #prior("87") 的八行上界。每个把 $x$ 加入的紧邻集都避开 $P$，不同邻集在 $B$ 之外只可能共享 $x$。],[The motivation is the eight-row bound of #prior("87"). Tight neighbors adding $x$ avoid $P$ and distinct such neighbors can share only $x$ outside $B$.])

#b([对第一项求和得到 $7(400-8)$。第二项按 $P$ 的八个点计数，每点贡献 57。因此总质量为 3200。],[The first term sums to $7(400-8)$. Each of the eight points of $P$ contributes 57 to the second. Total mass is 3200.])

#pagebreak()
#top([2],[逐点平衡式],[Pointwise balance])

#b([记邻接求和算子为 $T$。摩尔图中相邻点无公共邻点，非邻的不同点有唯一公共邻点，故二步行走计数给出],[Write $T$ for adjacency summation. Adjacent vertices have no common neighbor and distinct nonadjacent vertices have one. Counting walks of length two gives])

$ (T^2+T) bold(1)_P=56 bold(1)_P+8 bold(1). $

#b([由于 $h=T bold(1)_P$，把权函数写成两项，再应用上式和独立集的外点计数。],[Since $h=T bold(1)_P$, split the weight as follows and apply the walk identity and the exterior count.])

$ Q=7 bold(1)_B + (T-7I) bold(1)_P, $

$ (T+8I)Q = 7 dot 8 bold(1) + 8 bold(1)=64 bold(1). $

#b([这个方程尚未给出八个集合的实际分解。它给出一个检验办法，若减去七行后处处非负，则剩余整数权最多为一。],[The equation alone does not decompose the weight into eight sets. It supplies a test. If subtracting seven rows leaves nonnegative integers, each remaining entry is at most one.])

#sub([核验范围],[Verification scope])
#code("balance121 · mass121")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
