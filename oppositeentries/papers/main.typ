#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([异号邻点与 32 对失配的排除],[Opposite signs on adjacent vertices exclude 32 failed matchings])
  set document(title:if zh {"异号邻点与 32 对失配的排除"} else {"Opposite signs on adjacent vertices exclude 32 failed matchings"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 71 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 71]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([假设存在 57 度直径二摩尔图。将每个第二层分支等分成两块时，至少有 33 对分支之间的匹配不能保持分块。证明利用失配矩阵同一列中相邻顶点上的异号值。],[For any root of a hypothetical degree-57 Moore graph, bisecting each second-layer branch forces at least 33 failed matchings. We use adjacent vertices with opposite signs in a column of the discrepancy matrix.])

#sub([从 32 到 33],[From 32 to 33])
#b([固定根 $r$，第二层分成 57 个分支，每支 56 个点，异支间为完美匹配。每支等分为 $b$ 块，$1<b<56$。若匹配未将整块映成整块，则连接这两个分支。记非孤立分支数为 $s$，失配边数为 $e$，分支 $a$ 的度为 $g_a$。],[Fix a root $r$. Its 57 branches of size 56 are joined pairwise by perfect matchings. Partition each branch into $b$ equal blocks, $1<b<56$. Join branches whose matching fails to map whole blocks to whole blocks. Write $s$ for the number of nonisolated branches, $e$ for their edge count and $g_a$ for the degree at $a$.])

#boxy[#b([定理　每条失配边 $a c$ 至少有一端满足下式。],[Theorem　At least one endpoint of each failed pair $a c$ satisfies the following bound, written for endpoint $a$.])]
$ (s-3) g_a >= 54. $
#b([由 #prior("70")，若 $e=32$，则只能有两块，且 $s=16$，每个非孤立分支的度为 4。此时两端都只有 $(16-3)4=52$，矛盾。因此所有非平凡等分块都满足 $e>=33$。],[By #prior("70"), equality at 32 requires two blocks, $s=16$ and all positive degrees four. Both endpoints would give only $(16-3)4=52$. Thus $e>=33$ for every proper nontrivial equal partition.])

#tab((1.5fr,1fr,1fr,1fr),[#b([两块时],[Bisections])],[#prior("60")],[#prior("70")],[#b([本文],[Here])],[$e >=$],[14],[32],[33])
#note(b([结论排除的是来自摩尔图的这一失配模式。一般的 16 点 4 正则图当然存在。],[This excludes the specified mismatch pattern in a Moore graph. Ordinary four-regular graphs on sixteen vertices exist.]))
#pagebreak()
#top([1],[异号必出现在某个方向],[Opposite signs in one direction])
#b([母图是有限简单无向的 57 正则图，相邻点无公共邻点，非相邻异点有唯一公共邻点。令 $A$ 为邻接矩阵，$J$ 为全一矩阵，则 $A^2+A=56I+J$。记 $B(x),C(x)$ 为所在分支和块，第二层外取空。沿用 #prior("60") 的指示矩阵与交换子。],[The ambient graph is finite, simple, undirected and 57-regular. Adjacent vertices have no common neighbor, distinct nonneighbors exactly one. For adjacency $A$ and all-ones matrix $J$, we have $A^2+A=56I+J$. Write $B(x),C(x)$ for the branch and block of $x$, both empty outside layer two. Use the matrices of #prior("60").])

$ P_(x y)=b[y in C(x)]-[y in B(x)], quad D=A P-P A. $
#b([$P$ 对称，在每支内行和为零。因此 $D$ 反对称，$J D=0$，且 $A D+D A=-D$。若 $y$ 在分支 $a$，$x$ 在异支 $c$，匹配为 $pi:a arrow.r c$，则],[The matrix $P$ is symmetric and its rows sum to zero on each branch. Hence $D$ is skew, $J D=0$ and $A D+D A=-D$. For $y$ in branch $a$ and $x$ in a different branch $c$, let $pi$ match $a$ to $c$. Then])

$ D_(x y)/b = [x in pi(C(y))]-[x in C(pi(y))]. $
#b([支内和第二层外为零。因此失配对应于非零矩形，每个非零值为 $plus.minus b$。选 $D_(x y)!=0$，由反对称性得],[Entries within branches or off layer two vanish. A failure is a nonzero rectangle, with nonzero entries $plus.minus b$. For $D_(x y)!=0$, skew-symmetry gives])

$ D_(x y)(A D)_(x y)+D_(y x)(A D)_(y x)=-D_(x y)^2. $
#boxy[#b([至少一项为负。必要时互换 $x,y$，在第 $y$ 列 $f$ 中，必有 $x$ 的邻点 $z$ 满足 $f(z)=-f(x)!=0$。],[At least one product is negative. After a possible swap, column $f$ indexed by $y$ has a neighbor $z$ of $x$ with $f(z)=-f(x)!=0$.])]
#pagebreak()
#top([2],[消去一条边的两端],[Cancellation along an edge])
#b([设 $T$ 为 $a$ 的失配邻支，$g=abs(T)$，$S$ 为非孤立分支集。$f$ 支持在 $T$ 上。令 $u=A f$。由 $A D=-D-D A$，$u$ 支持在 $S$ 上。$x,z$ 在 $T$ 的两个不同分支。由 $A u=56f-u$ 得],[Let $T$ be the failed partners of $a$, $g=abs(T)$, and $S$ all nonisolated branches. The column $f$ is supported on $T$. Put $u=A f$. By $A D=-D-D A$, $u$ is supported on $S$. The vertices $x,z$ lie in distinct branches of $T$. Since $A u=56f-u$,])

$ sum_(v in N(x) without {z}) u(v)=56 f(x)-u(x)-u(z). $
#b([互换 $x,z$ 后相减，右边绝对值为 $112b$。左边的每个和只需计其余 $s-2$ 支的匹配点。其中 $g-2$ 支属于 $T$，这些点的邻域不含本支，故 $abs(u(v))<=(g-1)b$。其余各支用 $g b$。],[Swap $x,z$ and subtract. The right side has magnitude $112b$. Each sum needs only the mates in the remaining $s-2$ branches. In the $g-2$ branches belonging to $T$, the neighborhood misses its own branch, giving $abs(u(v))<=(g-1)b$. Use $g b$ elsewhere.])

$ 112b <= 2 b ((g-2)(g-1)+(s-g)g). $
#b([约去 $2b$ 并整理即得 $54<=(s-3)g$。],[Cancel $2b$ and rearrange to obtain $54<=(s-3)g$.])

#sub([核验范围],[Verification])
#b([Lean 从母图证明方向选择、单侧计数与排除定理。独立程序在 7 度霍夫曼–辛格尔顿图的 300 组分块上检验对应界 $4<=(s-3)g$，检查 84,120 个带方向的异号见证。],[Lean derives the direction choice, one-sided count and exclusion from the graph. On 300 selected partitions of the degree-seven Hoffman–Singleton graph, the program tests $4<=(s-3)g$ on 84,120 oriented witnesses.])

#code("Split.axis · half · opposite_bound · edge_choice · thirty_three")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
