#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([紧交换决定的三集交叠公式],[Triple intersections across a tight exchange])
  set document(title:if zh {"紧交换决定的三集交叠公式"} else {"Triple intersections across a tight exchange"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 74 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 74]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，把两个 400 点独立集相差 57 点的情形称为紧交换。任一第三集与交换两侧的距离决定了三集各区域的大小。],[Call a change of 57 points between independent 400-sets in a hypothetical degree-57 Moore graph a tight exchange. Distances from a third such set to the two ends determine every region of the triple.])

#sub([四个区域],[Four regions])
#b([距离 $d(S,T)$ 是新增点数。固定 $d(S,T)=57$，用第三集 $R$ 切分顶点。记 $c,p,w$ 分别为 $R$ 落在下列三个区域中的点数。],[Distance $d(S,T)$ counts additions. Fix $d(S,T)=57$ and intersect each of the following three regions with a third set $R$. Denote the resulting counts by $c,p,w$.])

#tab((1fr,1fr,1fr),[$T without S$],[$S without T$],[$V without (S union T)$],[$c$],[$p$],[$w$])
#boxy[#b([定理　存在非负整数 $l$ 满足以下关系。],[Theorem　There is a nonnegative integer $l$ with])]
$ c+p+l=57, quad w=8l, $
$ n=d(S,R)=8l+c, quad n'=d(T,R)=8l+p. $
#b([所以 $n+n'=57+15l$。先由距离和解出 $l$，再分别作差得 $c,p$。三重交集有 $400-c-p-w=343-7l$ 个点。其余区域由各区总数 $57,57,2793,343$ 分别相减恢复。],[Thus $n+n'=57+15l$. The sum determines $l$, then subtraction gives $c,p$. The triple intersection has size $400-c-p-w=343-7l$. Subtract from the four region totals $57,57,2793,343$ to recover all remaining counts.])

#note(b([特别地，第三集在并集之外的点数是八的倍数。],[In particular the number of points of the third set outside the union is divisible by eight.]))
#pagebreak()
#top([1],[交换两侧的边计数],[Counting across the exchange])
#b([令 $X=T without S$。按 $X$ 端计数，从 $X$ 到 $R$ 的邻接关联数为 $8(57-c)$，因为 $R$ 外每个点恰有八个邻点在 $R$ 中，内部没有边。],[Put $X=T without S$. Count incidences from $X$ to $R$ at their $X$ end. Each vertex outside $R$ has eight neighbors in $R$ and vertices inside have none. This gives $8(57-c)$.])

#b([按 $R$ 端计数，落在 $S without T$ 中的点各有八个邻点在 $X$，这是因为它们不邻接 $S$ 中的点。由 #prior("73")，两集之外的点各贡献一。$T$ 内的点贡献零。],[At the $R$ end each point of $S without T$ sees eight points of $X$, since it avoids all of $S$. By #prior("73"), each point outside both sets contributes one. Points in $T$ contribute zero.])

$ 8(57-c)=8p+w, quad n+7c+8p=456. $
#sub([两个不同的紧邻集],[Two distinct tight neighbors])
#b([设 $n=57$ 且 $R!=T$。此时 $n'=15l$。由 #prior("65")，它等于 57 或至少为 100，故 $l>=7$。另一方面 $8l<=57$，故 $l=7$。],[Suppose $n=57$ and $R!=T$. Now $n'=15l$. By #prior("65") this is 57 or at least 100, forcing $l>=7$. Since $8l<=57$, we have $l=7$.])

#tab((1fr,1fr,1fr,1fr,1.4fr),[$c$],[$p$],[$w$],[$n'$],[#b([交集],[Overlap])],[1],[49],[56],[105],[295])
#b([两次新增只重合一点，删去的集合重合八点。7 度类比中，程序遍历 150,000 个有序三元组，检验 $w=3(7-c-p)$，两紧邻集给出 $(c,p)=(1,4)$。],[The additions share one point and the deletions eight. The degree-seven test checks $w=3(7-c-p)$ on 150,000 ordered triples, with $(c,p)=(1,4)$ for distinct tight neighbors.])

#code("Trade.transport · census · wedge")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
