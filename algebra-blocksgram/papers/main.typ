#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([中心邻域矩阵与 56 倍内积],[The central Gram matrix and the factor 56])
  set document(title:if zh {"中心邻域矩阵与 56 倍内积"} else {"The central Gram matrix and the factor 56"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXXII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 182 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 182]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在假设的 57 度摩尔图中固定 400 点独立集 C，外部点集记为 X。以 C 为行，X 为列，若两点相邻则置一，否则置零，所得矩阵记为 N。以 A 表示外部图的邻接矩阵。],[In a hypothetical degree-57 Moore graph fix an independent 400-set C with exterior X. Let N have rows indexed by C and columns by X, with a one for adjacency and zero otherwise. Let A denote exterior adjacency.])
#sub([主要结论],[Result])
#b([中心行的 Gram 矩阵与外部图的具体选取无关。去掉常向量方向后，行组合的平方长度恰为系数平方长度的 56 倍。特别地，400 行线性无关。],[The central Gram matrix is independent of the exterior realization. For coefficients summing to zero, the squared length of the row combination is 56 times the squared coefficient norm. In particular all 400 rows are independent.])
#boxy(align(center,[$ N N^T = 56 I + J $]))
#note(b([前置结果],[Background]) + [  ] + prior("169") + [ · ] + prior("181"))
#note([#link("https://upcommons.upc.edu/server/api/core/bitstreams/d914c5d2-c2e2-430b-aa8a-8cd8b484deff/content#page=12")[A survey on the missing Moore graph, Thm. 5.5 (Fiol and Garriga).] #b([外部图的交数与谱已有文献结果。],[The exterior intersection array and spectrum are known.])])
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([这里及后文的 J 表示相应尺寸的全一矩阵。每个中心点的 57 个邻点都在外部，故对角元为 57。不同中心点不相邻，它们恰有一个公共邻点，亦在外部。因此每个非对角元为一。],[Throughout, J denotes an all-ones matrix of the indicated shape. All 57 neighbors of a center point are exterior, giving the diagonal. Distinct center points are nonadjacent and have one common neighbor, necessarily exterior. Every off-diagonal entry is one.])
#boxy(align(center,[$ norm(N^T u)^2 = 56 norm(u)^2 + (sum_i u_i)^2 $]))
#b([用实向量左右乘上式即得长度公式。非零系数总给出正值。Lean 核验有理数矩阵恒等式及其点积计数，实向量结论由显示的二次型直接推出。],[Multiplication on both sides by the coefficient vector gives the formula, positive for every nonzero vector. Lean checks the rational matrix identity and incidence dot products. The real-vector statements follow from the displayed quadratic form.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([BlocksGramMain.lean]). #b([关键定理],[Key declarations]) #code([trans182, dot182, gram182]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
