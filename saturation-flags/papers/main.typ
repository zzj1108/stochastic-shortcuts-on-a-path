#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([外部顶点的非关联点线坐标],[Exterior vertices as nonincident point-line pairs])
  set document(title:if zh {"外部顶点的非关联点线坐标"} else {"Exterior vertices as nonincident point-line pairs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 104 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 104]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15.4pt,15pt))
#set par(leading:b(1.16em,0.91em))
  #sub([摘要],[Abstract])
#b([每个外部顶点都由一条直线和一个不在其上的平面点唯一确定。反过来，每个这样的点线对恰好出现一次。],[Every exterior vertex is determined by a line and a plane point off that line. Each such pair occurs exactly once.])

#sub([构型与记号],[Configuration])

#b([设有限简单图每点度数为 57，相邻点无公共邻点，不同非邻点有唯一公共邻点。取 400 点独立集 $C$ 和 $x in C$。族 $L$ 含 57 个不含 $x$ 的 400 点独立集，每个都替换 $C$ 的 57 点，称为紧邻集。],[In a finite simple 57-regular graph, adjacent vertices have no common neighbor and distinct nonadjacent vertices have one. Fix an independent 400-set $C$ and $x in C$. Let $L$ consist of 57 independent 400-sets omitting $x$, each replacing 57 points of $C$. We call such exchanges tight.])

#b([由 #prior("101")，$P=N(x)$ 上的迹 $ell_B=P inter B$ 构成七阶射影平面。下文用成员名指代对应直线。],[By #prior("101"), the traces $ell_B=P inter B$ on $P=N(x)$ form a plane of order seven. We also refer to a line by the name of its member.])

#sub([第一坐标与第二坐标],[Two coordinates])

#b([由 #prior("102")，每个外部点 $z$ 属于唯一的纤维 $F_B=B without (C union P)$。又因 $z$ 与 $x$ 不相邻，两者有唯一公共邻点，记为 $p(z)$。],[By #prior("102") each exterior vertex $z$ belongs to a unique fiber $F_B=B without (C union P)$. Since $z$ is nonadjacent to $x$, they have a unique common neighbor, written $p(z)$.])

$ z mapsto (B,p(z)), quad p(z) in P without ell_B. $

#b([最后的限制来自独立性。若第二坐标也在 $B$ 中，它与 $z$ 就给出一条内部边。],[The restriction follows from independence. If the second coordinate were in $B$, it would form an internal edge with $z$.])

#pagebreak()
#top([2],[反向构造],[Recovering the vertex])

#b([固定直线 $B$ 和线外点 $y$。它既不属于 $C$ 也不属于 $B$。紧交换的覆盖恒等式（Lean 中的 perfect）说明，对任意 $v$ 不属于 $C$，有],[Fix $B$ and a point $y$ off the line. It lies outside both $C$ and $B$. The tight exchange identity (perfect in Lean) gives, for every $v$ outside $C$,])

$ abs(N(v) inter (B without C)) + bold(1)_(v in B) = 1. $

#b([代入 $y$ 得唯一新增邻点 $z$。若它属于 $P$，则 $x,y,z$ 构成三角形。因此它在 $F_B$ 中，而公共邻点的唯一性给出 $p(z)=y$。],[Substitution gives one added neighbor $z$ of $y$. Membership in $P$ would make $x,y,z$ a triangle. Thus $z$ lies in $F_B$, and uniqueness of the common neighbor gives $p(z)=y$.])

#b([这也解释了纤维的大小。每条线对应 $57-8=49$ 个允许的第二坐标。此坐标尚未决定不同纤维之间的边。],[This explains the fiber size. Each line allows $57-8=49$ second coordinates. The coordinates alone leave the edges between fibers to be determined.])

#sub([核验范围],[Verification scope])
#code("parent104 · flag104 · coords104")

#note(b([Lean 4.19 核验上述条件定理。Python 穷举霍夫曼–辛格尔顿图中的 1,500 组小参数类比，仅作交叉检查。],[Lean 4.19 checks the conditional results above. Python independently tests 1,500 smaller configurations in the Hoffman–Singleton graph as a cross-check.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
