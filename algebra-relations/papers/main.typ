#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([第三层的 42 条路径与外部交数],[Forty-two paths to the third layer and the intersection array])
  set document(title:if zh {"第三层的 42 条路径与外部交数"} else {"Forty-two paths to the third layer and the intersection array"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXXVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 186 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 186]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([沿用第 185 篇的四个关系矩阵 I、A、M、F。第二层大小为 2352，剩余层大小为 448。此处从逐项乘法证明剩余层正好是距离三层。],[Use the four relation matrices I, A, M and F of Paper 185. The second layer has 2352 vertices and the residual layer has 448. We identify the latter as precisely the third distance layer using entrywise products.])
#sub([主要结论],[Result])
#b([每个剩余点有 42 条来自起点的三步路径，任一对外部点距离至多三。所得交数列与文献中已知的距离正则图参数一致。],[Every residual vertex receives 42 length-three paths from the root. Exterior distances are at most three. The resulting intersection array agrees with the known distance-regular parameters.])
#boxy(align(center,[$ M A = 48 A + 40 M + 42 F $]))
#note(b([前置结果],[Background]) + [  ] + prior("181") + [ · ] + prior("184") + [ · ] + prior("185"))
#note([#link("https://upcommons.upc.edu/server/api/core/bitstreams/d914c5d2-c2e2-430b-aa8a-8cd8b484deff/content#page=12")[A survey on the missing Moore graph, Thm. 5.5 (Fiol and Garriga).] #b([外部图的交数与谱已有文献结果。],[The exterior intersection array and spectrum are known.])])
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([将四个关系之和右乘 A，总和是 49 倍全一矩阵。依次扣去单位关系、邻接关系和剩余关系的贡献，便得到上式。由 M 的定义再乘一次得到三步游走公式。],[Multiply the partition of all pairs by A on the right. The total is 49 times the all-ones matrix. Remove the contributions of the identity, adjacency and residual relations. The definition of M then yields the three-step walk equation.])
#boxy(align(center,[$ A^3 = 97 A + 40 M + 42 F $]))
#b([剩余点没有更短路径，故抵达它的三步游走都是最短路径。结合第 185 篇即得逐层向外的交数 49、48、8，向内的交数 1、1、42。Lean 验证两条矩阵等式。],[No shorter route reaches a residual vertex, so all these walks are shortest paths. Paper 185 now gives outward counts 49, 48, 8 and inward counts 1, 1, 42. Lean verifies the two displayed matrix identities.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([RelationsMain.lean]). #b([关键定理],[Key declarations]) #code([midStep186, cubic186]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
