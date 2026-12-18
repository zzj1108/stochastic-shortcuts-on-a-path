#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三步紧交换的外侧交数],[Outer differences along three tight exchanges])
  set document(title:if zh {"三步紧交换的外侧交数"} else {"Outer differences along three tight exchanges"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXXII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 82 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 82]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，连续三次紧交换且不立即折返时，第一次删去与最后一次新增的部分恰交于一点。方向相反的交数介于六和七之间。],[For three tight exchanges without immediate reversal in a hypothetical degree-57 Moore graph, the first deletion meets the final addition in exactly one vertex. The opposite intersection has size six or seven.])

#sub([交换与记号],[Notation for the exchanges])
#b([令 $A,B,C,D$ 为依次紧邻的 400 点独立集，即每一步新增 57 点。要求 $A!=C,B!=D$。定义四个交数，表格中的字母指交集大小。],[Let $A,B,C,D$ be successive independent 400-sets, adding 57 points per step, with $A!=C,B!=D$. Letters in the table denote intersection sizes.])

#tab((1fr,1fr,1fr),[∩],[$C without D$],[$D without C$],[$B without A$],[$a$],[$z$],[$A without B$],[$w$],[$b$])
#boxy[#b([定理　$b=w=1$，且 $a=6+z$，其中 $z$ 只能为零或一。],[Theorem　$b=w=1$ and $a=6+z$ with $z$ either zero or one.])]
#b([由 #prior("79")，从 $A$ 到 $C,D$ 的距离依次为 105 和 147。从 $B$ 到 $C,D$ 是 57 和 105。把这四个距离代入 #prior("74") 的交数公式。],[By #prior("79"), distances from $A$ to $C,D$ are 105 and 147. From $B$ they are 57 and 105. Substitute into the census of #prior("74").])

#tab((1fr,1fr,1fr),[∩],[$C$],[$D$],[$B without A$],[49],[43],[$A without B$],[1],[1])
#note(b([第一个表格中的列互斥，第二个表格中的列包含共同部分。],[The first table has disjoint columns. The second includes their common part.]))
#pagebreak()
#top([1],[差分和闭包],[Differences and closure])
#b([在第二张表中按行相减，$C inter D$ 的贡献同时消去。对于任意集合 $H$，下式中的竖向计数由集合大小函数 $s$ 给出。],[Subtract along each row of the second table to cancel contributions from $C inter D$. Writing $s$ for cardinality, the identity for any set $H$ is])

$ s(H inter (C without D))+s(H inter D) $
$ =s(H inter (D without C))+s(H inter C). $
#b([因此 $a-z=6$ 且 $w=b$。由第二行知 $w<=1$。用 $C$ 作基点，$B,D$ 是两个不同紧邻集，所以 $B inter (D without C)$ 只有一点，故 $z<=1$。],[Thus $a-z=6$ and $w=b$. The second row gives $w<=1$. Based at $C$, the distinct neighbors $B,D$ have just one point in $B inter (D without C)$, so $z<=1$.])

#b([现在把末次交换反向。$A$ 到 $B$ 与 $D$ 到 $C$ 有至少六个共同新增点。由 #prior("81")，必有共同删去的点，即 $b>=1$，从而 $b=w=1$。],[Now reverse the final exchange. The moves from $A$ to $B$ and $D$ to $C$ share at least six additions. By #prior("81") they share a deletion. Hence $b>=1$ and $b=w=1$.])

#sub([模型检验],[Model check])
#b([7 度模型共有 294,000 条定向三步不折返游走。程序逐条核验差分恒等式。84,000 条的首尾仍紧邻，说明必须区分两种度数的距离表。],[The degree-seven model has 294,000 oriented three-step walks without immediate reversal. The script checks the difference identity on each. Endpoints remain tight in 84,000 cases, so the distance tables must be distinguished.])

#code("Trade.balance82 · Three.tables · Three.cells")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
