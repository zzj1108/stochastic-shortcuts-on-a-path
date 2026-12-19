#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([两条基线之间的无坐标投影定理],[A coordinate-free projection theorem for two bases])
  set document(title:if zh {"两条基线之间的无坐标投影定理"} else {"A coordinate-free projection theorem for two bases"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 125 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 125]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([在三条不共点的基线上，如果两个指定逆像从第三条线上的一点互相投影，换成共同目标后的逆像仍互相投影。只需第三条线上一个指定映射。],[On three nonconcurrent bases, suppose two inverse images correspond under projection from a point of the third base. They still correspond after changing to a common target. One prescribed entry on the third base suffices.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([投影的设置],[The projection])

#b([设 $B,H$ 交于 $q$，横截线 $E$ 分别交它们于 $p,j$。取 $v in E$ 异于两交点，且 $E$ 有分支把 $v$ 送到 $p$。选 $B,H$ 上的分支 $A,K$，取],[Let $B,H$ meet at $q$, and let $E$ meet them at $p,j$. Choose $v$ on $E$ away from the intersections and an arm there sending $v$ to $p$. For arms $A,K$ on $B,H$ put])

$ y=f_A^(-1)(p), quad k=f_K^(-1)(j), $

$ i=f_A^(-1)(q), quad z=f_K^(-1)(q). $

#b([若 $y,k,v$ 在同一条直线 $D$ 上，则 $i,z,v$ 共线。允许 $y=k=q$。],[If $y,k,v$ lie on one line $D$, then $i,z,v$ are collinear. The input $y=k=q$ is allowed.])

#pagebreak()
#top([2],[两条连接线的交点],[Where two joins meet])

#b([设 $J$ 过 $i,z$。若 $J=D$ 则已证。否则记交点为 $w$。两线在 $B$ 上的交点不同，因为 $p != q$。同理它们在 $H$ 上交点不同。故 $w$ 避开这两条基线。],[Let $J$ join $i,z$. If it equals $D$ we are done. Otherwise let $w$ be their intersection. Their intersections with $B$ differ since $p != q$, and similarly on $H$. Thus $w$ avoids both bases.])

#b([若 $w$ 在 $E$ 上，它就是 $v$。否则在 $w$ 处应用 #prior("114")。设 $E$ 上所选分支对 $j$ 的逆像为 $u$。第三条连接线必须经过 $u,k,w$，由 $k,w$ 定线，它只能是 $D$。],[If $w$ is on $E$, it equals $v$. Otherwise apply #prior("114") at $w$. Let $u$ be the inverse image of $j$ on the chosen arm of $E$. The third join contains $u,k,w$ and is forced by $k,w$ to equal $D$.])

#b([于是 $u=v$，但该分支不能把同一输入送到两个不同目标。这个矛盾完成证明。],[Hence $u=v$, impossible since one input cannot have two distinct outputs.])

#sub([核验范围],[Verification scope])
#code("move125")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
