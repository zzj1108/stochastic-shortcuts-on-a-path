#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([57 度摩尔图的分块平均与失配下界],[Averaging over blocks and mismatch bounds in degree-57 Moore graphs])
  set document(title:if zh {"57 度摩尔图的分块平均与失配下界"} else {"Averaging over blocks and mismatch bounds in degree-57 Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 61 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 61]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([假设存在 57 度直径二摩尔图。固定一个根，把每个第二层分支均分成两块。分支间的完美匹配有多少个不能把整块映成整块？#prior("60") 给出至少 14 个。我们在同一源块上同时计数，把下界提高到 23。对四块，原来的 23 提高到 27。],[Suppose a diameter-two Moore graph of degree 57 exists. Fix a root and bisect every second-layer branch. How many of the perfect matchings between branches must fail to send whole blocks to whole blocks? #prior("60") gives at least 14. Counting over a common source block raises this bound to 23. With four blocks the lower bound rises from 23 to 27.])
#sub([记号与定理],[Notation and theorem])
#b([每个分支分为 $b$ 块，每块 $d$ 点，$b d=56$ 且 $1<b<56$。以分支为顶点，将不保持分块的分支对连边。记边数为 $e$，非孤立点数为 $s$。令 $q=floor(d/b)$。],[Give each branch $b$ blocks of size $d$, where $b d=56$ and $1<b<56$. Join branches if the matching between them fails to preserve the partition. Let $e$ count edges and $s$ count nonisolated branches. Put $q=floor(d/b)$.])
#boxy[#b([定理　对失配图中每个正度数 $g$ 均有],[Theorem　For every positive degree $g$ in the mismatch graph,])
$ d (57-s) <= (g-1) H, quad H=d^2-(2q+1)d+b q(q+1). $]
#tab((1.8fr,1fr,1fr,1fr,1fr,1fr,1fr),[$b$],[2],[4],[7],[8],[14],[28],[$d$],[28],[14],[8],[7],[4],[2],[$H$],[392],[146],[54],[42],[12],[2],[$e >=$],[23],[27],[29],[29],[29],[29],[$s<57$#linebreak()$e >=$],[23],[27],[40],[45],[54],[56])
#b([最后一行要求至少一个分支的所有匹配都保持分块。七块情形下，该行原下界为 36。表格只使用本篇不等式和已知的 $s>=9$。],[The last row assumes some branch is compatible with every other one. For seven blocks its earlier bound was 36. The table uses the displayed inequality together with the known $s>=9$.])
#note(b([每对分支只计一次。下界未必可取到。],[Each unordered pair counts once. Attainment is not established.]))
#pagebreak()
#set text(size:b(14.7pt,14.5pt))
#set par(leading:b(1.05em,0.87em))
#top([1],[同一源块中的所有列],[All columns in a single source block])
#b([设 $G$ 为有限简单无向的 57 正则图。相邻点没有公共邻点，不相邻的异点有唯一公共邻点。固定根 $r$。由 #prior("51")，第二层分为 57 个分支 $B_a=N(a) without {r}$，其中 $a in N(r)$。每支独立，分支间有完美匹配。],[Let $G$ be finite, simple, undirected and 57-regular. Adjacent vertices have no common neighbor and distinct nonneighbors have exactly one. Around $r$, the 57 sets $B_a=N(a) without {r}$ with $a in N(r)$ partition the second layer into independent branches joined pairwise by perfect matchings, as in #prior("51").])
#b([令 $B(x),C(x)$ 分别是 $x$ 的分支和块，第二层外均为空。用邻接矩阵 $A$ 定义],[Let $B(x)$ and $C(x)$ denote the branch and block of $x$, both empty off the second layer. With adjacency matrix $A$, define])
$ P_(x y)= b[y in C(x)]-[y in B(x)], quad D=A P-P A. $
#b([由 #prior("60")，$D$ 反对称，支内和第二层外的条目为零。由于 $A^2+A=56I+J$，$P$ 的行列和为零，展开得 $A D+D A=-D$。因此 $D$ 的零行也是 $A D$ 的零行。],[By #prior("60"), $D$ is skew-symmetric with zero entries within a branch or off the second layer. Since $A^2+A=56I+J$ and the row and column sums of $P$ vanish, expansion gives $A D+D A=-D$. Thus zero rows of $D$ are zero rows of $A D$.])
#sub([固定一个失配方向],[Fixing a failed matching])
#b([取非孤立分支 $a$ 和它的一个失配邻支 $c$，选 $B_a$ 中一个块 $U$，其在 $B_c$ 中的匹配像跨越至少两块。这样的块必存在，因为所有块等大。对任意异支 $i$，记匹配为 $pi_i$，置 $W_i=pi_i(U)$。对于 $y in U$、$x in B_i$，直接代入得],[Take a nonisolated branch $a$ and a failed partner $c$. Choose a block $U$ of $B_a$ whose image in $B_c$ meets at least two blocks. This is possible since block sizes agree. For any other branch $i$ write $pi_i$ for its matching from $B_a$ and set $W_i=pi_i(U)$. For $y in U$ and $x in B_i$ substitution gives])
$ D_(x y)/b = [x in W_i] - [x in C(pi_i(y))]. $
#boxy[#b([关键在于每个 $y in U$ 都在同一支 $B_c$ 有正值点。否则 $W_c$ 被一个大小为 $d$ 的块包含，必等于该块。],[Crucially, every $y in U$ has a positive entry in the same branch $B_c$. Otherwise $W_c$ lies in a block of size $d$ and equals it.])]
#pagebreak()
#top([2],[从孤立分支到平方和],[From isolated branches to a sum of squares])
#b([记 $T$ 为 $a$ 的失配邻支集，$abs(T)=g$。固定 $y in U$，在 $B_c$ 中取正值点 $z$。第 $y$ 列的非零项只能出现在 $T$ 各支。每个孤立分支都含有 $z$ 的唯一匹配点 $v$。该点对应 $D$ 的零行，故其邻点的列值之和 $(A D)_(v y)=0$。],[Let $T$ be the failed partners of $a$, with $abs(T)=g$. Fix $y in U$ and a positive entry $z$ in $B_c$. The column at $y$ is supported on branches of $T$. Every isolated branch contains a unique mate $v$ of $z$. Its row of $D$ vanishes, so the sum of column values on its neighbors is $(A D)_(v y)=0$.])
#b([于是 $v$ 有负值邻点，且不在 $B_c$，因为它在那里的唯一邻点是 $z$。两个孤立分支不能使用同一个负值点，否则它与 $z$ 有两个公共邻点。第 1 节的公式遂给出],[So $v$ has a negative neighbor outside $B_c$, where its sole neighbor is $z$. Two isolated branches cannot use the same negative vertex, since it and $z$ would have two common neighbors. Section 1 now gives])
$ 57-s <= sum_(i in T without {c}) abs(C(pi_i(y)) without W_i). $
#sub([将同一支上的代价相加],[The total cost on one target branch])
#b([固定 $i$，令 $n_j$ 是 $W_i$ 与第 $j$ 块的交集大小。该块有 $n_j$ 个原像点，各自贡献 $d-n_j$。于是],[Fix $i$. Write $n_j$ for the intersection of $W_i$ with block $j$, counted by size. The block has $n_j$ preimages in $U$, each contributing $d-n_j$. Thus])
$ sum_(y in U) abs(C(pi_i(y)) without W_i) = sum_(j=1)^b n_j(d-n_j) = d^2 - sum_(j=1)^b n_j^2. $
#b([对任意整数 $q$，有 $(n_j-q)(n_j-q-1)>=0$。利用 $sum n_j=d$ 求和，得到平方和至少为 $(2q+1)d-b q(q+1)$。取 $q=floor(d/b)$ 时，尽量均匀的分配恰好取等。],[For any integer $q$, $(n_j-q)(n_j-q-1)>=0$. Summing with $sum n_j=d$ bounds the sum of squares below by $(2q+1)d-b q(q+1)$. For $q=floor(d/b)$, the most even distribution attains this local bound.])
#boxy[#b([对全部 $d$ 列求和，至多 $g-1$ 支各贡献 $H$，故 $d(57-s)<=(g-1)H$。],[Sum over all $d$ columns. At most $g-1$ branches contribute, each at most $H$, proving $d(57-s)<=(g-1)H$.])]
#b([例如 $b=2$ 时，一支的损失至多 $2 dot 14^2=392$，平均每列至多 14，原逐列上界是 27。],[For $b=2$ the cost per branch is at most $2 dot 14^2=392$, averaging 14 per column. The old pointwise bound was 27.])
#pagebreak()
#set text(size:b(14.2pt,14.0pt))
#set par(leading:b(0.98em,0.80em))
#top([3],[总对数与复算],[Pair counts and verification])
#b([由 #prior("60")，至少有九个非孤立分支。若最小正度为 $m$，则 $2e>=s m$，且 $m<s$。因此对每个 $m$ 取下列最小允许支数，舍去超过 57 的值。若有孤立分支，则上限改为 56。],[By #prior("60") at least nine branches are nonisolated. For minimum positive degree $m$ we have $2e>=s m$ and $m<s$. For each $m$, take the smallest allowed support below and discard values exceeding 57, or 56 if an isolated branch exists.])
$ s_m=max(9, m+1, 57-floor(((m-1) H)/d)). $
#b([下表给出使 $m s_m$ 最小的一组参数。只需检验 $m=1,dots,12$，其余乘积至少为 117。将乘积减半再向上取整。],[The table gives minimizers of $m s_m$. Testing $m=1,dots,12$ suffices since larger products are at least 117. Halve the product and round up.])
#tab((1.88fr,1fr,1fr,1fr,1fr,1fr,1fr),[$b$],[2],[4],[7],[8],[14],[28],[$s_m$],[9],[9],[57],[57],[57],[57],[$m$],[5],[6],[1],[1],[1],[1],[$s_m$ ($s<57$)],[9],[9],[10],[10],[54],[56],[$m$ ($s<57$)],[5],[6],[8],[9],[2],[2])
#sub([核验范围],[Scope])
#b([Lean 4.19.0 中，#code("Split.average") 对目标支内的点求和，无须给各块编号。#code("Split.pos_each") 验证公共正值分支，#code("Moore.localized") 给出逐列单射。#code("Split.averaged_degree") 和 #code("Split.improved") 分别核验主不等式及改进的数值界。其余界沿用 #prior("60")。],[In Lean 4.19.0, #code("Split.average") sums over vertices without labeling blocks. #code("Split.pos_each") gives a common positive branch and #code("Moore.localized") the column injection. #code("Split.averaged_degree") and #code("Split.improved") verify the main inequality and improved numerical bounds. Remaining bounds come from #prior("60").])
#b([独立程序用动态规划遍历交数的平方和，并在 7 度霍夫曼–辛格尔顿图的 8,750 个基准分支生成实例上完成 378,000 次分块检验。57 度部分只复算整数条件。],[An independent program enumerates squared intersection sums by dynamic programming. On 8,750 transported partitions of the degree-seven Hoffman–Singleton graph it performs 378,000 split-block tests. The degree-57 computation covers integer constraints only.])
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
