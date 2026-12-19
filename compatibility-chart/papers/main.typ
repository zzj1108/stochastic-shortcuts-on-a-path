#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三基线共点条件的七元域表达],[A seven-element coordinate test for three bases])
  set document(title:if zh {"三基线共点条件的七元域表达"} else {"A seven-element coordinate test for three bases"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 116 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 116]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([选取三条不共点基线，给出将共点定理写成七元域方程所需的局部坐标条件。该条件是明确的附加假设。],[For three nonconcurrent bases we give local coordinate conditions turning concurrence into equations over the field of seven elements. The chart is an explicit additional hypothesis.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([三条坐标轴],[Three coordinate axes])

#b([在标准齐次坐标模型中取 $B,E,H$ 分别为 $X,Y,Z$ 等于零的线。记 $O=B inter E$，$P_0=E inter H$，$Q=B inter H$，各交集视作点。依次列出各分支对两个交点的逆像，参数均模七。],[In the standard homogeneous model take $B,E,H$ to be the lines where $X,Y,Z$ respectively vanish. Write $O=B inter E$, $P_0=E inter H$, $Q=B inter H$ as points. List each arm's inverse images for the indicated targets, modulo seven.])

$ B: (O,Q) mapsto ((0,1,1),(0,m,1)) $

$ E: (O,P_0) mapsto ((1,0,i),(n,0,1)) $

$ H: (P_0,Q) mapsto ((k,1,0),(1,f,0)) $

#pagebreak()
#top([2],[局部坐标检验],[A local chart test])

#b([第一行固定一个指定输入。另两行的首输入各遍历除目标外的七点。三行的第二输入都允许覆盖除相应目标外的七点。],[The first row fixes one prescribed input. The leading inputs in the other rows run through the seven points other than the target. Each second input can represent every point except its own target.])

#b([取 $a,b$ 非零。点 $(a,b,1)$ 避开三轴。将前两条连接线的关联条件代入 #prior("114")，得],[For nonzero $a,b$, the point $(a,b,1)$ avoids all three axes. Applying #prior("114") to incidence with the first two joins gives])

$ b+i a=1, quad a=n+k b quad arrow.r.double quad b=m+f a. $

#b([三个等式分别来自相应两点与测试点的三阶行列式为零。程序在标准平面上核对 3780 个行列式。形式证明以 Chart116 的坐标覆盖及关联条件为前提。],[Each equation is a zero determinant for two endpoints and the test point. The program checks 3,780 determinants in the standard plane. The formal proof assumes the coverage and incidence rules of Chart116.])

#b([本文未证明任意抽象平面都有这样的坐标。后续只对满足该假设的构型使用方程。],[No coordinatization theorem for arbitrary abstract planes is assumed proved here. The equations will be used only under the stated chart hypothesis.])

#sub([核验范围],[Verification scope])
#code("test116")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
