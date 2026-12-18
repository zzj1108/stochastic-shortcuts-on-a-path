#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([延伸分支诱导的八点错排与拉丁方],[Eight-point derangements and Latin squares from extensions])
  set document(title:if zh {"延伸分支诱导的八点错排与拉丁方"} else {"Eight-point derangements and Latin squares from extensions"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 110 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 110]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15.4pt,15pt))
#set par(leading:b(1.16em,0.91em))
  #sub([摘要],[Abstract])
#b([每个恢复共同删点的延伸分支都在基线上诱导一个错排。七个不同分支若同时存在，加入恒等行便得到八阶拉丁方。],[Each extension restoring the common deletion induces a derangement of the base line. If seven distinct extensions coexist, adjoining the identity row gives a Latin square of order eight.])

#sub([构型与记号],[Configuration])

#b([设有限简单图每点度数为 57，相邻点无公共邻点，不同非邻点有唯一公共邻点。取 400 点独立集 $C$ 和 $x in C$。族 $L$ 含 57 个不含 $x$ 的 400 点独立集，每个都替换 $C$ 的 57 点，称为紧邻集。],[In a finite simple 57-regular graph, adjacent vertices have no common neighbor and distinct nonadjacent vertices have one. Fix an independent 400-set $C$ and $x in C$. Let $L$ consist of 57 independent 400-sets omitting $x$, each replacing 57 points of $C$. We call such exchanges tight.])

#b([由 #prior("101")，$P=N(x)$ 上的迹 $ell_B=P inter B$ 构成七阶射影平面。下文用成员名指代对应直线。],[By #prior("101"), the traces $ell_B=P inter B$ on $P=N(x)$ form a plane of order seven. We also refer to a line by the name of its member.])

#b([取 $B in L$。再做一次紧交换，到达含 $x$ 的独立集 $A != C$。记 $F_D=D without (C union P)$。],[Fix $B in L$ and make a second tight exchange to an independent set $A != C$ containing $x$. Write $F_D=D without (C union P)$.])

#sub([方向到邻点],[From directions to neighbors])

#b([给定基线点 $y$，取过它且不同于基线的 $D$。由 #prior("107") 取唯一选点 $w_D in F_D inter A$，定义],[For a base point $y$, choose any other line $D$ through it. Take the unique selection $w_D in F_D inter A$ of #prior("107") and define])

$ f_A(y) = p(w_D), quad {p(w_D)} = N(w_D) inter P. $

#b([该值在基线上，却不在 $D$ 上，故不等于 $y$。由 #prior("109")，同方向给出相同值，不同方向给出不同值。因此定义无歧义，且八点上的单射必为双射。],[The value lies on the base line but off $D$, so it differs from $y$. By #prior("109"), equal directions give equal values and distinct directions give distinct values. This defines an injection on eight points, hence a bijection.])

#pagebreak()
#top([2],[不同分支的分离],[Separating extensions])

#b([固定同一个 $B$ 和两个不同延伸 $A,A'$。在同一方向取同一条线 $D$。两分支选点必不同。否则 $A$ 与 $A'$ 在 $B$ 之外同时共享 $x$ 和该选点，与 #prior("84") 的单点定理矛盾。],[Fix the same $B$ and two distinct extensions $A,A'$. Use the same line $D$ for a given direction. The selections differ, since a shared selection and $x$ would give two shared vertices outside $B$, violating #prior("84").])

#b([这两个点都属于 $D without C$。由 #prior("81")，它们的公共邻点属于 $C$。若两个函数在此方向上取值相同，便又产生一个位于平面中的公共邻点，矛盾。],[Both selections lie in $D without C$. Closure from #prior("81") puts their common neighbor in $C$. Equal function values would give another common neighbor on the plane, a contradiction.])

#b([因此每列至多能有七个不同的非对角值。若有七个分支，以 $C$ 代表恒等行，则每列恰好出现八个符号，每行也都是置换。此结论没有证明七个分支可同时实现。],[Each column allows at most seven distinct off-diagonal values. With seven extensions and $C$ indexing the identity row, every column contains all eight symbols and each row is a permutation. Simultaneous realization of seven extensions remains open here.])

#sub([核验范围],[Verification scope])
#code("law110 · derange110 · separate110 · latin110")

#note(b([Lean 4.19 核验上述条件定理。Python 穷举霍夫曼–辛格尔顿图中的 1,500 组小参数类比，仅作交叉检查。],[Lean 4.19 checks the conditional results above. Python independently tests 1,500 smaller configurations in the Hoffman–Singleton graph as a cross-check.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
