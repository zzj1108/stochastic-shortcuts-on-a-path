#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([共同删除点邻域中的八点块],[Eight-point blocks around a common deletion])
  set document(title:if zh {"共同删除点邻域中的八点块"} else {"Eight-point blocks around a common deletion"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XCVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 97 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 97]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，若一族紧邻集都删去基准独立集的同一点，则这族集合在该点的邻域内给出八点块。任意两块恰交于一点，每块上的出现次数之和都相同。],[In a hypothetical degree-57 Moore graph a family of tight neighbors deleting a common point cuts out blocks of eight in its neighborhood. Any two blocks meet once and the sum of multiplicities is constant on every block.])

#sub([从 3250 点限制到 57 点],[Restricting from 3250 to 57 vertices])
#b([固定 400 点独立集 $C$ 和 $x in C$。族 $L$ 有 $t$ 个不同的 400 点独立集，每个从 $C$ 新增 57 点且不含 $x$。令],[Fix an independent 400-set $C$ and $x in C$. The family $L$ consists of $t$ distinct independent 400-sets each adding 57 points to $C$ and omitting $x$. Put])

$ P_B=B inter N(x), quad m(y)=op("card"){B in L:y in B}. $
#b([每块有八点，因为 $x$ 在 $B$ 外。由 #prior("74")，不同成员 $B,D$ 在 $C$ 外恰有一个公共点 $y$。由 #prior("87")，共同删除的点恰为 $N(y) inter C$，所以 $y$ 邻接 $x$。],[Each block has size eight since $x$ lies outside $B$. By #prior("74"), distinct $B,D$ share just one point $y$ outside $C$. Their common deletions are exactly $N(y) inter C$ by #prior("87"), so $y$ is adjacent to $x$.])

#boxy[#b([两个成员在 $C$ 外的唯一公共点就是两块的唯一交点。],[The unique common exterior point of the two members is precisely the intersection of their blocks.])]
#b([反向包含来自 $C$ 独立，故 $N(x)$ 与 $C$ 不相交。],[The reverse inclusion follows because independence makes $N(x)$ disjoint from $C$.])

#pagebreak()
#top([1],[逐块和整体计数],[Block sums and total counts])
#b([对 $y in N(x)$，每次出现都算一次新增。由 #prior("87") 同一点至多出现八次。交换点与块的求和顺序得到],[For $y in N(x)$ each occurrence is an addition, so #prior("87") gives multiplicity at most eight. Interchanging point and block sums gives])

$ sum_(y in N(x))m(y)=8t, quad 0<=m(y)<=8. $
#b([固定一个成员 $B$。它自己贡献八，其余每个成员由交点唯一性贡献一。因此],[Fix a member $B$. It contributes eight to its own block while each other member contributes one by uniqueness. Hence])

$ sum_(y in P_B)m(y)=8+(t-1)=t+7. $
#b([若令 $r(y)=8-m(y)$，则一个块上的缺额和恰等于 $57-t$。当 $t=56$ 时，每块恰有一个点次数为七，另七点次数均为八。这个论证本身尚未排除未被任何块覆盖的点。],[Set $r(y)=8-m(y)$. Each block has deficit sum $57-t$. For $t=56$ each block has one point of multiplicity seven and seven of multiplicity eight. This argument alone does not rule out uncovered points.])

#sub([检验范围],[Scope of the check])
#b([7 度模型中取 1500 个基点与内点组合，对各自七个候选按枚举次序取所有非空前缀，核验总和 $3t$ 与逐块和 $t+2$。],[For 1500 base and internal point pairs in the degree-seven model, all nonempty prefixes of seven candidates in enumeration order give total $3t$ and block sum $t+2$.])

#code("Trade.meet97 · Family97.row · Family97.mass · Family97.cap")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
