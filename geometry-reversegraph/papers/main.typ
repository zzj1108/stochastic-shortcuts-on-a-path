#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([保留外部图的点面替换],[Replacing points by planes while retaining the exterior graph])
  set document(title:if zh {"保留外部图的点面替换"} else {"Replacing points by planes while retaining the exterior graph"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 170 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 170]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([设 C 为饱和中心，按第 169 篇用原点 i 编号删点平面。记对应的加入集为 Aᵢ。我们仍使用原顶点集，在同一批位置上把原来的点解释为平面。],[Let C be saturated and use its points i to index deletion planes as in Paper 169. Denote the corresponding addition set by Aᵢ. Keep the vertex set and reinterpret the old point positions as planes.])
#sub([主要结论],[Result])
#b([把编号 i 的邻域替换为 Aᵢ，反向关联同步更新，保留所有外部边。这给出无自环的无向图。原来的 400 个位置仍组成独立集，外部诱导子图逐边不变。],[Replace the neighborhood of index i by Aᵢ, update reverse incidence and keep all exterior edges. This gives a simple undirected graph. The 400 positions are still independent and the induced exterior graph is unchanged edge by edge.])
#boxy(align(center,[$ N'(i) = A_i quad (i in C) $]))
#note(b([前置结果],[Background]) + [  ] + prior("161") + [ · ] + prior("169"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([对外部点 y，先保留它所有的外部邻点，再加入所有满足下式的编号。因为 Aᵢ 只含外部点，中心内没有边，混合边的两个方向由同一成员条件决定。],[For an exterior vertex y keep all its exterior neighbors and add precisely the indices in the following relation. Each Aᵢ is exterior, so no center edge arises. Both orientations of a mixed edge are governed by the same membership test.])
#boxy(align(center,[$ i in N'(y) <=> y in A_i quad (i in C) $]))
#b([外部点之间的对称性与无自环性继承自原图。这个构造无需选定点与平面的特殊对应。度数与公共邻点数还须另证。附带程序核对抽象模型中一批混合边的两个方向。],[Symmetry and absence of loops on the exterior follow from the original graph. No distinguished correspondence between points and planes is required. Degrees and common neighbors still need proof. The check compares the two orientations on sample incidences.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([ReverseGraphMain.lean]). #b([关键定理],[Key declarations]) #code([flip170, retain170, independent170]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
