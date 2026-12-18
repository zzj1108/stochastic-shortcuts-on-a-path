#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([平行类与选点的公共邻点],[Parallel classes and common neighbors of selections])
  set document(title:if zh {"平行类与选点的公共邻点"} else {"Parallel classes and common neighbors of selections"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 109 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 109]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15.4pt,15pt))
#set par(leading:b(1.16em,0.91em))
  #sub([摘要],[Abstract])
#b([以第一条线为无穷远线。其余直线属于同一平行类，当且仅当它们的选点有相同的平面邻点。],[Take the first line as the line at infinity. Two remaining lines have the same direction exactly when their selections have the same plane neighbor.])

#sub([构型与记号],[Configuration])

#b([设有限简单图每点度数为 57，相邻点无公共邻点，不同非邻点有唯一公共邻点。取 400 点独立集 $C$ 和 $x in C$。族 $L$ 含 57 个不含 $x$ 的 400 点独立集，每个都替换 $C$ 的 57 点，称为紧邻集。],[In a finite simple 57-regular graph, adjacent vertices have no common neighbor and distinct nonadjacent vertices have one. Fix an independent 400-set $C$ and $x in C$. Let $L$ consist of 57 independent 400-sets omitting $x$, each replacing 57 points of $C$. We call such exchanges tight.])

#b([由 #prior("101")，$P=N(x)$ 上的迹 $ell_B=P inter B$ 构成七阶射影平面。下文用成员名指代对应直线。],[By #prior("101"), the traces $ell_B=P inter B$ on $P=N(x)$ form a plane of order seven. We also refer to a line by the name of its member.])

#b([取 $B in L$。再做一次紧交换，到达含 $x$ 的独立集 $A != C$。记 $F_D=D without (C union P)$。],[Fix $B in L$ and make a second tight exchange to an independent set $A != C$ containing $x$. Write $F_D=D without (C union P)$.])

#b([由 #prior("107")，每条其他直线 $D$ 有唯一选点 $w_D in A inter F_D$。记基线交点为 $y_D$，选点的唯一平面邻点为 $r_D$，它位于基线上。我们证明],[By #prior("107") each other line $D$ has one selection $w_D in A inter F_D$. Write $y_D$ for its intersection with the base line and $r_D$ for the unique plane neighbor of its selection, also on the base line. We prove])

$ y_D = y_E quad arrow.l.r.double quad r_D = r_E. $

#pagebreak()
#top([2],[两类交点],[Two possible intersections])

#b([同一条线的情形由唯一性直接得到。设两线不同。若方向相同，两个选点同为第二次交换的新增点，故由 #prior("81")，其唯一公共邻点 $u$ 属于 $B$。],[The same-line case follows by uniqueness. Suppose the lines are distinct with the same direction. Their selections are additions of the second exchange. By #prior("81") their unique common neighbor $u$ belongs to $B$.])

#b([若 $u in C$，则 $u != x$。因 $u$ 与两选点相邻，两条线对应的成员都删去它。由 #prior("103")，其组标号就是两线交点，故在基线上。这迫使 $B$ 也删去 $u$，矛盾。于是 $u in B without C$。紧覆盖说明每个选点在此集合中只有一个邻点，故二者的平面邻点均为 $u$。],[If $u in C$, then $u != x$. Both members omit it by adjacency. By #prior("103") its group label is their intersection, on the base line. This forces $B$ to omit $u$ as well, a contradiction. Thus $u in B without C$. Tight coverage gives each selection just one neighbor there, so both plane neighbors equal $u$.])

#b([若方向不同，则交点在基线之外。由 #prior("108")，该点的标记是两选点在 $C$ 内的公共邻点。两者不可能再共享一个平面邻点，因为 $P$ 与 $C$ 不交。],[Different directions give an intersection off the base line. Its mark from #prior("108") is a common neighbor in $C$. A further common neighbor in the disjoint plane would violate uniqueness.])

#sub([核验范围],[Verification scope])
#code("parallel109")

#note(b([Lean 4.19 核验上述条件定理。Python 穷举霍夫曼–辛格尔顿图中的 1,500 组小参数类比，仅作交叉检查。],[Lean 4.19 checks the conditional results above. Python independently tests 1,500 smaller configurations in the Hoffman–Singleton graph as a cross-check.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
