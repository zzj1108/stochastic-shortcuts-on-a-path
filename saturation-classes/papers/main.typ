#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([删点模式的七元等价类],[Seven-point classes of identical deletions])
  set document(title:if zh {"删点模式的七元等价类"} else {"Seven-point classes of identical deletions"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 103 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 103]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15.4pt,15pt))
#set par(leading:b(1.16em,0.91em))
  #sub([摘要],[Abstract])
#b([除共同删点外，中心集的其余 399 点按删点模式分成 57 个七元类。每点恰被八个成员删去。],[The 399 remaining center points split into 57 classes of seven by deletion pattern. Each point is omitted by exactly eight members.])

#sub([构型与记号],[Configuration])

#b([设有限简单图每点度数为 57，相邻点无公共邻点，不同非邻点有唯一公共邻点。取 400 点独立集 $C$ 和 $x in C$。族 $L$ 含 57 个不含 $x$ 的 400 点独立集，每个都替换 $C$ 的 57 点，称为紧邻集。],[In a finite simple 57-regular graph, adjacent vertices have no common neighbor and distinct nonadjacent vertices have one. Fix an independent 400-set $C$ and $x in C$. Let $L$ consist of 57 independent 400-sets omitting $x$, each replacing 57 points of $C$. We call such exchanges tight.])

#b([由 #prior("101")，$P=N(x)$ 上的迹 $ell_B=P inter B$ 构成七阶射影平面。下文用成员名指代对应直线。],[By #prior("101"), the traces $ell_B=P inter B$ on $P=N(x)$ form a plane of order seven. We also refer to a line by the name of its member.])

#sub([用公共邻点分组],[Grouping by common neighbor])

#b([对平面点 $y$ 定义],[For each plane point $y$ define])

$ K_y = (N(y) inter C) without {x}. $

#b([外点 $y$ 在 $C$ 内有八个邻点，其中一个是 $x$。另一方面，每个 $u in C$ 且 $u != x$ 与 $x$ 有唯一公共邻点。故这些七元类分拆了余下的中心点。],[The external point $y$ sees eight vertices of $C$, including $x$. Conversely every $u in C$ distinct from $x$ has a unique common neighbor with $x$. The seven-element classes thus partition the remaining center.])

#pagebreak()
#top([2],[删点判据],[The deletion criterion])

#b([固定 $u in K_y$ 和成员 $B$。删点模式可完全从平面读出。],[Fix $u in K_y$ and a member $B$. The plane determines the entire deletion pattern.])

$ u in.not B quad arrow.l.r.double quad y in ell_B. $

#b([若 $y$ 在直线上，则 $B$ 的独立性排除 $u$。反过来，若 $u$ 被删去，则对逆交换 $B$ 到 $C$，$u$ 与 $x$ 都是新增点。由 #prior("81")，它们的公共邻点必须属于逆交换所删的部分，故 $y in B$。],[If the line contains $y$, independence excludes $u$ from $B$. Conversely, if $u$ is omitted, the reverse exchange from $B$ to $C$ adds both $u$ and $x$. By #prior("81") their common neighbor belongs to the removed part of that reverse exchange. Hence $y in B$.])

#b([每点有八条过点线，故每类被删八次。不同平面点只共享一条过点线，因此模式不同。作为计数核对，一次交换共删除 $1+8 dot 7=57$ 点。],[Eight lines pass through each point, hence eight omissions per class. Distinct points share only one line, so their patterns differ. As a check, each exchange removes $1+8 dot 7=57$ points.])

#sub([核验范围],[Verification scope])
#code("size103 · class103 · del103 · freq103")

#note(b([Lean 4.19 核验上述条件定理。Python 穷举霍夫曼–辛格尔顿图中的 1,500 组小参数类比，仅作交叉检查。],[Lean 4.19 checks the conditional results above. Python independently tests 1,500 smaller configurations in the Hoffman–Singleton graph as a cross-check.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
