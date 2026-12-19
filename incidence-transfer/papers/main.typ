#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([中心投影对分支配对的传递],[Transporting arm matchings by perspectivity])
  set document(title:if zh {"中心投影对分支配对的传递"} else {"Transporting arm matchings by perspectivity"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 128 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 128]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([假设至少五十条满基线。从一个至多经过三条未满线的点向另一条满基线投影，能把源线上的每个分支配对完整传过去。],[Assume at least fifty full bases. Projection to a full base from a point on at most three nonfull lines carries each source arm matching to a target arm matching.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([匹配的选择],[Choosing the matching])

#b([设 $B,H$ 交于 $q$，投影中心 $v$ 在两线外。记投影为 $f$。过 $v$ 与源点的直线唯一，故投影是单射，也是双射，并固定 $q$。],[Let $B,H$ meet at $q$ and project from $v$ off both lines. Write $f$ for projection. Uniqueness of the line joining the center to a point gives injectivity, hence bijectivity, and $q$ is fixed.])

#b([给定源线配对 $M$，在满基线 $H$ 上取配对 $N$ 使 $N(q)=f(M(q))$。这是 #prior("115") 的指定映射。由 #prior("127")，两配对均为无固定点的对合。],[For a source matching $M$ choose the matching $N$ on the full target satisfying $N(q)=f(M(q))$ by #prior("115"). Both are fixed-point-free involutions by #prior("127").])

#pagebreak()
#top([2],[误差至少涉及四点],[A discrepancy needs four points])

#b([取 $p != q$，若直线 $v p$ 满，令 $y=M(p)$。在目标线上另选一行，把 $f(y)$ 送到 $f(p)$。以 $v p$ 为横截线应用 #prior("125")，得这行在 $q$ 处的配对点正是 $f(M(q))$。故它只能是 $N$。],[For $p != q$ with full line $v p$, let $y=M(p)$. Choose a target row sending $f(y)$ to $f(p)$. Using $v p$ as transversal in #prior("125") shows this row pairs $q$ with $f(M(q))$. Thus it is $N$.])

#b([所以不满足下式的点至多三个，各自决定一条不同的未满线。],[Each failure of the following equation gives a distinct nonfull line, so there are at most three.])

$ N(f(p))=f(M(p)). $

#b([若一点不满足，则其源配对点也不满足。目标配对点的原像是第三个点，它和自己的源配对点也不满足。这四点互异，矛盾。],[At a failure its source partner also fails. The preimage of its target partner is a third failure, as is that point's source partner. These four distinct failures contradict the bound.])

#b([小参数复算只检查投影双射，配对传递由形式证明核验。],[The smaller test checks projection bijections only. The formal proof verifies the transport statement.])

#sub([核验范围],[Verification scope])
#code("ray128 · transport128 · good128")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
