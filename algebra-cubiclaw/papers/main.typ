#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([剩余关系的邻接递推],[Adjacency recurrence for the residual relation])
  set document(title:if zh {"剩余关系的邻接递推"} else {"Adjacency recurrence for the residual relation"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXXV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 185 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 185]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([用 A 表示外部图邻接，K 表示第 184 篇的列 Gram 矩阵。记 M 为外部两步关系，F 为有共同中心邻点的异点关系。两者均去掉对角元。],[Write A for exterior adjacency and K for the column Gram matrix of Paper 184. Let M describe distinct pairs connected in two exterior steps. Let F record distinct pairs with a common center neighbor. Both omit the diagonal.])
#sub([主要结论],[Result])
#b([每个外部点对的四种关系互斥且穷尽。若终点在第二层，它有八个邻点属于起点的剩余层。若终点也在剩余层，该数为七。],[The four relations partition all exterior pairs. An endpoint in the second layer has eight neighbors in the residual layer of the root. An endpoint in the residual layer has seven such neighbors.])
#boxy(align(center,[$ M = A^2 - 49 I, quad F = K - 8 I, quad I + A + M + F = J $]))
#note(b([前置结果],[Background]) + [  ] + prior("181") + [ · ] + prior("183") + [ · ] + prior("184"))
#note([#link("https://upcommons.upc.edu/server/api/core/bitstreams/d914c5d2-c2e2-430b-aa8a-8cd8b484deff/content#page=12")[A survey on the missing Moore graph, Thm. 5.5 (Fiol and Garriga).] #b([外部图的交数与谱已有文献结果。],[The exterior intersection array and spectrum are known.])])
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([由第 184 篇，两个非对角计数均为零或一，恰好补足直接边以外的关系。用关联矩阵的转置左乘第 183 篇传递式，得到 K 与 A 的乘积。],[By Paper 184 both off-diagonal counts are zero or one and account for precisely the missing relations beyond adjacency. Multiply the transfer equation of Paper 183 on the left by the transpose of the incidence matrix.])
#boxy(align(center,[$ K A = 8 J - K, quad F A = 8 M + 7 F $]))
#b([从第一式扣去八倍邻接并代入分拆式。矩阵乘积逐项计数，系数即为目标邻点数。全程无需外部点的坐标。],[Subtract eight times adjacency from the first product and use the partition identity. Interpreting the resulting product entrywise gives the two counts without any coordinates on exterior vertices.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([CubicLawMain.lean]). #b([关键定理],[Key declarations]) #code([partition185, transport185, farStep185]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
