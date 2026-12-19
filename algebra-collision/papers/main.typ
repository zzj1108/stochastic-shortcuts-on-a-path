#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([外部邻接唯一确定列 Gram 矩阵],[Exterior adjacency determines the column Gram matrix])
  set document(title:if zh {"外部邻接唯一确定列 Gram 矩阵"} else {"Exterior adjacency determines the column Gram matrix"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXXIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 184 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 184]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([固定一个 400 点独立集 C，记关联矩阵为 N，外部邻接为 A。不同的补全可能使用不同的中心行。怎样从外部边直接恢复每对标签在中心共有多少邻点？],[Fix an independent 400-set C with incidence N and exterior adjacency A. Different completions may have different center rows. How much of their common-neighbor information is visible from exterior edges alone?])
#sub([主要结论],[Result])
#b([列 Gram 矩阵由 A 唯一决定。所有保留同一外部图的补全，任意两列的内积完全相同。这里没有假定中心行已经对齐。],[The column Gram matrix is determined by A. For all completions retaining this exterior, every pair of columns has the same inner product. No alignment of center rows is assumed.])
#boxy(align(center,[$ K = N^T N = 56 I + J - A - A^2 $]))
#note(b([前置结果],[Background]) + [  ] + prior("172") + [ · ] + prior("182") + [ · ] + prior("183"))
#note([#link("https://upcommons.upc.edu/server/api/core/bitstreams/d914c5d2-c2e2-430b-aa8a-8cd8b484deff/content#page=12")[A survey on the missing Moore graph, Thm. 5.5 (Fiol and Garriga).] #b([外部图的交数与谱已有文献结果。],[The exterior intersection array and spectrum are known.])])
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([对不同外部点，两步路径按中间点在 C 或在外部分类，分别由 K 与 A 的平方计数。另有直接边的贡献。摩尔条件要求这三项总和为一。],[For distinct exterior points partition the two-step routes by whether the intermediate vertex is central or exterior. The two counts are given by K and the square of A. Adding the direct edge gives one by the Moore condition.])
#boxy(align(center,[$ K_(i i) + (A^2)_(i i) = 8 + 49 = 57 $]))
#b([对角元计数原图的度数。邻接矩阵没有自环，故无额外项。把对角与非对角情形合并即得公式。外部图能识别列内积，但仅此还不能恢复唯一的零一分解。],[On the diagonal the two counts recover the original degree. Adjacency has zero diagonal. Combining the cases proves the formula. Recovering these inner products does not itself give a unique binary factorization.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([CollisionMain.lean]). #b([关键定理],[Key declarations]) #code([entry184, square184, collision184]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
