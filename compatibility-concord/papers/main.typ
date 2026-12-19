#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([连接线上的六个相同标记],[Six matching marks on the joining line])
  set document(title:if zh {"连接线上的六个相同标记"} else {"Six matching marks on the joining line"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 112 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 112]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([两条不同基线的分支在连接线上有六个共同的线外标记。这里的六个点同时避开两条基线。],[Arms on distinct bases have six matching off-base marks on their joining line. These six labels avoid both bases.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([什么是标记],[What a mark records])

#b([对线外点 $v$，由 #prior("108")，下列七元类恰有一个成员不在分支 $A$ 内。称它为该分支在 $v$ 的标记。],[For a point $v$ off the base, exactly one member of the following group of seven is absent from $A$ by #prior("108"). Call it the mark at $v$.])

$ K_v = (C inter N(v)) without {x}. $

#b([取基线 $B,E$，分支 $A,F$。设交点为 $p$，如 #prior("111") 所述，连接两个错排对 $p$ 的逆像，得直线 $D$。],[Take bases $B,E$ with arms $A,F$. For their intersection $p$, join the two inverse images of $p$ as in #prior("111") to obtain $D$.])

#pagebreak()
#top([2],[共同邻点给出共同标记],[A common witness for both omissions])

#b([两分支在 $D$ 的纤维中选取同一个点 $z$。对每个 $v in D$，由 #prior("105")，在 $K_v$ 中有唯一一点与 $z$ 相邻。因 $z$ 同时属于两个独立集，这一点在两集中都缺失。],[Both arms select the same vertex $z$ in the fiber of $D$. For every $v in D$, the transversal property of #prior("105") gives a unique neighbor of $z$ in $K_v$. Since both independent sets contain $z$, both omit that neighbor.])

#b([当 $v$ 避开两基线时，唯一性把这个共同缺失点识别为双方标记。直线 $D$ 含八个点。它与两条基线分别交于两个不同的逆像，故],[Away from the bases, uniqueness identifies this common omission with both marks. The eight-point line $D$ meets the bases in the two distinct inverse images. Thus])

$ abs(D without (B union E)) = 8-2 = 6. $

#b([在两个交点处，并非双方都有线外标记，因此不将它们计入。此计数尚未排除其他位置的一致。],[At either intersection one of the two off-base marks is undefined. The count leaves open whether agreement occurs elsewhere.])

#sub([核验范围],[Verification scope])
#code("transfer112 · six112")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
