#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([第二次紧交换的逐纤维选点],[One selection per other fiber in a second exchange])
  set document(title:if zh {"第二次紧交换的逐纤维选点"} else {"One selection per other fiber in a second exchange"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 107 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 107]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15.4pt,15pt))
#set par(leading:b(1.16em,0.91em))
  #sub([摘要],[Abstract])
#b([若第二次紧交换放回共同删点，则它从其余 56 条线的纤维中各选一点。所有选点的平面邻点都落在第一条线上。],[A second tight exchange restoring the common deletion selects one vertex from each of the other 56 fibers. All selected vertices have their plane neighbors on the first line.])

#sub([构型与记号],[Configuration])

#b([设有限简单图每点度数为 57，相邻点无公共邻点，不同非邻点有唯一公共邻点。取 400 点独立集 $C$ 和 $x in C$。族 $L$ 含 57 个不含 $x$ 的 400 点独立集，每个都替换 $C$ 的 57 点，称为紧邻集。],[In a finite simple 57-regular graph, adjacent vertices have no common neighbor and distinct nonadjacent vertices have one. Fix an independent 400-set $C$ and $x in C$. Let $L$ consist of 57 independent 400-sets omitting $x$, each replacing 57 points of $C$. We call such exchanges tight.])

#b([由 #prior("101")，$P=N(x)$ 上的迹 $ell_B=P inter B$ 构成七阶射影平面。下文用成员名指代对应直线。],[By #prior("101"), the traces $ell_B=P inter B$ on $P=N(x)$ form a plane of order seven. We also refer to a line by the name of its member.])

#b([取 $B in L$。再做一次紧交换，到达含 $x$ 的独立集 $A != C$。记 $F_D=D without (C union P)$。],[Fix $B in L$ and make a second tight exchange to an independent set $A != C$ containing $x$. Write $F_D=D without (C union P)$.])

#sub([选点公式],[The selection formula])

#b([对每个 $D != B$，考察三步路径 $A,B,C,D$。两个不回退条件正是 $A != C$ 和 $B != D$。将 #prior("82") 的三步计数表用于反向路径得到],[For each $D != B$, consider the walk $A,B,C,D$. The two nonreturn conditions are precisely $A != C$ and $B != D$. Applying the table of #prior("82") to the reversed walk gives])

$ abs(A inter (D without C)) = 1. $

#pagebreak()
#top([2],[选点的位置],[Locating the selections])

#b([因 $x in A$，独立性排除了 $P$ 中所有点。因此上式唯一的点 $w_D$ 属于 $F_D$。由 #prior("102") 的纤维分拆，它不在 $B$ 中，且不同的线给出不同的选点。],[Since $x in A$, independence excludes every point of $P$. The unique vertex $w_D$ above lies in $F_D$. By the partition of #prior("102") it is outside $B$, and different lines give different selections.])

#b([这 56 点连同 $x$ 已填满全部新增位置。也可直接用 #prior("84") 的单点结论。新增点中只有 $x$ 能属于 $C$，其余点按纤维归属必在别的线上。],[These 56 vertices and $x$ exhaust the additions. Alternatively, the singleton theorem of #prior("84") permits only $x$ to return from $C$. Every other addition has an exterior owner different from $B$.])

#b([记 $p(w_D)$ 为它和 $x$ 的唯一公共邻点。两者都是第二次交换新增的点，故由 #prior("81")，该邻点在 $B$ 内。它又因独立性不在 $D$ 内。],[Let $p(w_D)$ be its unique common neighbor with $x$. Both vertices are additions in the second step. Closure from #prior("81") puts that neighbor in $B$. Independence excludes it from $D$.])

$ p(w_D) in ell_B without ell_D. $

#sub([核验范围],[Verification scope])
#code("pick107 · base107 · exhaust107")

#note(b([Lean 4.19 核验上述条件定理。Python 穷举霍夫曼–辛格尔顿图中的 1,500 组小参数类比，仅作交叉检查。],[Lean 4.19 checks the conditional results above. Python independently tests 1,500 smaller configurations in the Hoffman–Singleton graph as a cross-check.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
