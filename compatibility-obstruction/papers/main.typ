#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([四点插值排除满分支三角形],[Four-point interpolation excludes a full triangle in coordinates])
  set document(title:if zh {"四点插值排除满分支三角形"} else {"Four-point interpolation excludes a full triangle in coordinates"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 118 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 118]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([在七元域局部坐标假设下，三条不共点的基线不能各有七个分支。证明用四个测试点消去共同响应，并单独处理零因子。],[Under the local chart over the field of seven elements, three nonconcurrent bases cannot all have seven arms. Four test points eliminate the common response, including the zero-factor case.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([两个必要条件],[Two necessary conditions])

#b([反设三线均满。采用 #prior("116") 的局部坐标，且 $O != Q$。据 #prior("117")，存在 $m != 1$ 和 $u != v$，使每个 $k$ 都有同一个 $f$ 满足],[Suppose all three bases are full. Assume the chart of #prior("116") with $O != Q$. By #prior("117") there exist $m != 1$ and $u != v$ such that for each $k$ one response $f$ satisfies])

$ u+k != 0 quad arrow.r.double quad 1-m=f(u+k), $

$ a=v+k(1-a) quad arrow.r.double quad 1-a-m=f a $

#b([其中第二式对所有 $a != 0,1$ 成立。以下均在七元域计算。],[The second implication holds for every $a$ other than zero and one. All arithmetic below is modulo seven.])

#pagebreak()
#top([2],[消元与插值],[Elimination and interpolation])

#b([令 $k=(a-v)/(1-a)$，定义],[Put $k=(a-v)/(1-a)$ and define])

$ N=a-v+u(1-a)=(u+k)(1-a), $

$ T(a)=N ((1-a-m)N-(1-m)a(1-a)). $

#b([若 $u+k=0$，外因子使多项式为零。否则用两式消去 $f$，括号内为零。故 $T$ 在 $2,3,4,5$ 处都为零。],[If $u+k=0$, the outer factor vanishes. Otherwise the two equations cancel the inner difference. Thus $T$ vanishes at $2,3,4,5$.])

#b([三次以下多项式在这四点的插值恒等式可直接展开核验。],[For degree at most three, direct expansion verifies])

$ T(0)=10T(2)-20T(3)+15T(4)-4T(5)=0. $

#b([但 $T(0)=(1-m)(u-v)^2 != 0$，矛盾。结论只排除具备所述坐标的满分支三角形，不涉及母图存在性的判定。],[Yet $T(0)=(1-m)(u-v)^2 != 0$, a contradiction. This excludes a full triangle with the stated chart. Existence of the ambient graph is undecided here.])

#sub([核验范围],[Verification scope])
#code("root118 · impossible118 · triangle118")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
