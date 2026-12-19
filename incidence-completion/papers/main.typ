#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([共同加入族的第八行补全定理],[Completing a common-addition family to eight rows])
  set document(title:if zh {"共同加入族的第八行补全定理"} else {"Completing a common-addition family to eight rows"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 123 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 123]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([若七个不同紧邻集都把同一外点加入基集，则必有第八个这样的紧邻集。构造直接取整数剩余量的支撑集，不需要坐标。],[Seven distinct tight neighbors adding the same external point force an eighth. The construction uses the support of an integer residual and requires no coordinates.])

#sub([从权值到独立集],[From weights to an independent set])

#b([在假设的 57 度摩尔图中，设 $B$ 为 400 点独立集。七个独立集各从 $B$ 替换 57 点且都加入 $x$。如 #prior("122")，令 $P=N(x) inter B$，$m$ 为七行重数。],[In a hypothetical degree-57 Moore graph let $B$ be an independent 400-set. Seven distinct independent sets each replace 57 points of $B$ and add $x$. As in #prior("122"), write $P=N(x) inter B$ and let $m$ count the seven rows.])

$ R(z)=7 bold(1)_(B without P)(z)+abs(N(z) inter P)-m(z). $

#b([已知 $R$ 为零一函数。取 $A$ 为其支撑集。若 $R(z)=1$，邻点权值和为零，故 $A$ 独立。总质量为 $3200-7 dot 400=400$。在 $x$ 处恰余 $8-7=1$。],[The residual is binary. Take its support $A$. At a point of weight one the neighboring weights sum to zero, so $A$ is independent. The total is $3200-7 dot 400=400$. At $x$ the residual is $8-7=1$.])

#pagebreak()
#top([2],[交换距离与新颖性],[Distance and distinctness])

#b([在 $B$ 内，所有点都不邻接 $P$ 的点，故原始权值之和为 $7(400-8)$。七个已知集合各与 $B$ 交于 343 点。因此],[Inside $B$ no vertex sees a member of $P$, so the original weight sums to $7(400-8)$. Each known set meets $B$ in 343 points. Hence])

$ abs(A inter B)=7(400-8)-7 dot 343=343. $

#b([这说明新集合恰替换 57 点。从新增点中任选一个不同于 $x$ 的点 $z$。它与 $x$ 至多有一个公共邻点，因此原始权值至多为一。],[Thus the new set replaces exactly 57 points. Choose an addition $z$ different from $x$. It shares at most one common neighbor with $x$, so the original weight there is at most one.])

#b([因剩余量已为一，已知七行均不含 $z$。因此 $A$ 确实是新行。结合 #prior("87") 的八行上界，可知补全唯一。],[The residual already uses that unit. No known row contains $z$, proving distinctness. Uniqueness then follows from the eight-row bound in #prior("87").])

#sub([核验范围],[Verification scope])
#code("complete123")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
