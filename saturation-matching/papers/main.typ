#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([纤维之间的部分匹配与 48 条目标线],[Partial matchings and 48 target lines])
  set document(title:if zh {"纤维之间的部分匹配与 48 条目标线"} else {"Partial matchings and 48 target lines"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 106 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 106]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15.4pt,15pt))
#set par(leading:b(1.16em,0.91em))
  #sub([摘要],[Abstract])
#b([每个外部顶点恰在 48 条其他直线的纤维中各有一个邻点。给定两条不同的线，纤维之间的边构成部分匹配。],[Every exterior vertex has one neighbor in each of 48 other fibers. Edges between any two distinct fibers form a partial matching.])

#sub([构型与记号],[Configuration])

#b([设有限简单图每点度数为 57，相邻点无公共邻点，不同非邻点有唯一公共邻点。取 400 点独立集 $C$ 和 $x in C$。族 $L$ 含 57 个不含 $x$ 的 400 点独立集，每个都替换 $C$ 的 57 点，称为紧邻集。],[In a finite simple 57-regular graph, adjacent vertices have no common neighbor and distinct nonadjacent vertices have one. Fix an independent 400-set $C$ and $x in C$. Let $L$ consist of 57 independent 400-sets omitting $x$, each replacing 57 points of $C$. We call such exchanges tight.])

#b([由 #prior("101")，$P=N(x)$ 上的迹 $ell_B=P inter B$ 构成七阶射影平面。下文用成员名指代对应直线。],[By #prior("101"), the traces $ell_B=P inter B$ on $P=N(x)$ form a plane of order seven. We also refer to a line by the name of its member.])

#sub([可达性判据],[Which fibers are reachable?])

#b([按 #prior("104")，取 $z in F_B=B without (C union P)$，记 $x,z$ 的唯一公共邻点为 $y$。若 $D != B$，则],[As in #prior("104"), let $z in F_B=B without (C union P)$ and write $y$ for the unique common neighbor of $x,z$. For $D != B$ we have])

$ abs(N(z) inter F_D) = cases(0 & "if" y in ell_D, 1 & "if" y in.not ell_D). $

#b([这将是否有边的问题化为点线关联问题。尚需确定有边时的具体端点。],[This reduces the presence of an edge to incidence. The identity of its endpoint still requires further information.])

#pagebreak()
#top([2],[匹配与计数],[Matching and counting])

#b([由 #prior("102") 的唯一归属，$z$ 不在 $D$，也不在 $C$。紧交换覆盖恒等式给出它在 $D without C$ 中的唯一邻点。若 $y$ 在目标线上，这个名额由 $y$ 占据。否则该邻点不可能属于平面，只能在目标纤维中。],[Unique ownership from #prior("102") puts $z$ outside $D$ and $C$. Tight coverage gives one neighbor in $D without C$. If $y$ is on the target line, it occupies this place. Otherwise the neighbor cannot lie on the plane and must lie in the target fiber.])

#b([交换两条线的角色，同一论证说明另一侧每点也至多出现一次，给出部分匹配。过 $y$ 的八条线均不可达。源线不经过 $y$，却因独立性也须排除。因此目标线数为],[Reversing the two roles gives degree at most one on the other side as well. The eight lines through $y$ are excluded. The source line misses $y$ but is excluded by independence. The target count is therefore])

$ 57-8-1=48. $

#b([作为推论，每对纤维有 42 条边。目标线的八点中恰有七点不在源线上，按坐标双射，这七点恰排除 49 个源点中的七个。],[As a corollary each pair of fibers supports 42 edges. Seven points of the target line miss the source line, excluding exactly seven of the 49 source vertices by the coordinate bijection.])

#sub([核验范围],[Verification scope])
#code("route106 · match106 · count106")

#note(b([Lean 4.19 核验上述条件定理。Python 穷举霍夫曼–辛格尔顿图中的 1,500 组小参数类比，仅作交叉检查。],[Lean 4.19 checks the conditional results above. Python independently tests 1,500 smaller configurations in the Hoffman–Singleton graph as a cross-check.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
