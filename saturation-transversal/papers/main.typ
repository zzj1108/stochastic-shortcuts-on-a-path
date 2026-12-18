#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([每条直线上的横截设计],[A transversal design over every line])
  set document(title:if zh {"每条直线上的横截设计"} else {"A transversal design over every line"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 105 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 105]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15.4pt,15pt))
#set par(leading:b(1.16em,0.91em))
  #sub([摘要],[Abstract])
#b([每条直线对应一个横截设计。八个七元类是组，49 个外部顶点的中心邻域是区组，每对异组点恰同现一次。],[Each line supports a transversal design. Eight groups of seven meet 49 blocks given by exterior neighborhoods in the center. Every cross-group pair occurs once.])

#sub([构型与记号],[Configuration])

#b([设有限简单图每点度数为 57，相邻点无公共邻点，不同非邻点有唯一公共邻点。取 400 点独立集 $C$ 和 $x in C$。族 $L$ 含 57 个不含 $x$ 的 400 点独立集，每个都替换 $C$ 的 57 点，称为紧邻集。],[In a finite simple 57-regular graph, adjacent vertices have no common neighbor and distinct nonadjacent vertices have one. Fix an independent 400-set $C$ and $x in C$. Let $L$ consist of 57 independent 400-sets omitting $x$, each replacing 57 points of $C$. We call such exchanges tight.])

#b([由 #prior("101")，$P=N(x)$ 上的迹 $ell_B=P inter B$ 构成七阶射影平面。下文用成员名指代对应直线。],[By #prior("101"), the traces $ell_B=P inter B$ on $P=N(x)$ form a plane of order seven. We also refer to a line by the name of its member.])

#sub([组和区组],[Groups and blocks])

#b([固定直线 $B$。沿用 #prior("103") 的组和 #prior("102") 的纤维，定义],[Fix a line $B$. Using the groups of #prior("103") and fibers of #prior("102"), put])

$ K_y = (N(y) inter C) without {x}, quad F_B = B without (C union P). $

#b([取线上八点所标记的组。对 $z in F_B$，令区组为 $N(z) inter C$。外点规则保证每个区组大小为八。],[Use the groups indexed by the eight points on the line. For each $z in F_B$ take the block $N(z) inter C$. The outside-neighbor rule gives eight elements per block.])

#pagebreak()
#top([2],[两次应用交换闭包],[Applying closure in both directions])

#b([若 $y$ 在线上，则 $y,z$ 同属新增部分。由 #prior("81")，它们的唯一公共邻点在所删的中心点中。它不可能是 $x$，因为 $z$ 在平面外。故每个区组在每组中恰有一点。],[For $y$ on the line, both $y$ and $z$ are additions. By #prior("81") their unique common neighbor lies among the removed center points. It cannot be $x$ because $z$ lies off the plane. Thus each block meets each group once.])

#b([反向取不同线上点 $y,j$ 和对应组中的 $u,v$。按删点判据，二者都被删。对逆交换应用闭包，其公共邻点 $z$ 必在新增部分。],[Conversely take distinct points $y,j$ on the line and representatives $u,v$ in their groups. Both are deleted. Applying closure to the reverse exchange puts their common neighbor $z$ among the additions.])

#b([若 $z$ 在平面中，则分别考察点对 $(x,u)$ 和 $(x,v)$，得到 $z=y=j$，矛盾。故 $z$ 在纤维中，且由公共邻点唯一性确定。这验证了横截设计的两条关联公理。],[If $z$ were on the plane, the pairs $(x,u)$ and $(x,v)$ would force $z=y=j$. Thus $z$ is in the fiber and is unique. This proves both incidence axioms of the transversal design.])

#sub([核验范围],[Verification scope])
#code("hit105 · pair105")

#note(b([Lean 4.19 核验上述条件定理。Python 穷举霍夫曼–辛格尔顿图中的 1,500 组小参数类比，仅作交叉检查。],[Lean 4.19 checks the conditional results above. Python independently tests 1,500 smaller configurations in the Hoffman–Singleton graph as a cross-check.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
