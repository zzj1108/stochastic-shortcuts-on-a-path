#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([57 度摩尔图中九个活跃分支的排除],[Excluding nine active branches in degree-57 Moore graphs])
  set document(title:if zh {"57 度摩尔图中九个活跃分支的排除"} else {"Excluding nine active branches in degree-57 Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 63 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 63]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #set par(leading:b(1.07em,0.75em))
  #sub([摘要],[Abstract])
#b([假设存在一张 57 度直径二摩尔图。#prior("60") 从一个特征向量推出，根的第二层中至少有九个分支涉及分块失配。我们同时考察同一矩阵的行与列。若恰有九个活跃分支，则列向量沿边变号，行向量的特征方程又迫使矩阵对称。这与失配矛盾。],[Suppose a diameter-two Moore graph of degree 57 exists. A single eigenvector in #prior("60") places partition failures in at least nine branches of the second layer. We use both rows and columns of one matrix. At equality its columns reverse sign across edges. Its row equations then force symmetry, contradicting the failures.])
#sub([活跃分支],[Active branches])
#b([固定根 $r$，令 $B_a=N(a) without {r}$，其中 $a in N(r)$。这些分支各有 56 个点，两两之间有完美匹配。每支等分为 $b$ 块，每块 $d$ 个点，$b d=56$ 且 $1<b<56$。若某个匹配未将一侧的分块映成另一侧的分块，称这对分支失配。],[Fix a root $r$ and form the branches $B_a=N(a) without {r}$ for $a in N(r)$. Each has 56 vertices. A perfect matching joins each pair. Split each branch into $b$ blocks of size $d$, with $b d=56$ and $1<b<56$. A pair fails if its matching does not carry the partition on one side to that on the other.])
#boxy[#b([定理　称参与至少一次失配的分支为活跃分支。记其指标集为 $S$，支数为 $s=abs(S)$，失配的无序对数为 $e$。则],[Theorem　A branch is active if it belongs to a failed pair. Let $S$ index the active branches, $s=abs(S)$ and $e$ count unordered failed pairs. Then])
$ s >= 10, quad e >= 25, quad b >= 4 space arrow.r.double space e >= 29. $]
#b([把支数下界代入 #prior("61") 的平均度数不等式，便得到失配对数的下界。若 $b=4$ 且有不活跃分支，则 $e>=30$。],[Applying the branch bound to the averaged inequality of #prior("61") gives the pair bounds. If $b=4$ and some branch is inactive, then $e>=30$.])
#tab((1.85fr,1fr,1fr,1fr,1fr,1fr,1fr),[$b$],[2],[4],[7],[8],[14],[28],[$s >=$],[10],[10],[10],[10],[16],[30],[$e >=$],[25],[29],[29],[29],[29],[29],[$s<57$#linebreak()$e >=$],[25],[30],[40],[45],[54],[56])
#note(b([结论适用于任意根及任意上述等分。本文未判定该图的存在性，也未证明下界可以达到。],[The conclusions hold for every root and every such refinement. Existence of the graph and attainment of the bounds remain outside the result.]))
#pagebreak()
#set text(size:b(14.1pt,14.1pt))
#set par(leading:b(1.11em,0.86em))
#top([1],[一个矩阵的两个特征方程],[Two equations for one matrix])
#b([设 $A$ 为图的邻接矩阵，$J$ 为全一矩阵。相邻点无公共邻点，不相邻的异点恰有一个公共邻点，故 $A^2+A=56I+J$。由这些局部条件，各支独立且不交，覆盖第二层，异支之间有完美匹配，见 #prior("51")。],[Write $A$ for the adjacency matrix and $J$ for the all-ones matrix. Adjacent vertices have no common neighbor and distinct nonneighbors have one, giving $A^2+A=56I+J$. These conditions yield disjoint independent branches partitioning the second layer, with perfect matchings between them as in #prior("51").])

#b([用 $B(x)$ 和 $C(x)$ 表示 $x$ 所在分支和块，第二层之外两者均为空。定义],[Let $B(x)$ and $C(x)$ denote the branch and block of $x$, both empty off the second layer. Define])
$ P_(x y)=b[y in C(x)]-[y in B(x)], quad D=A P-P A, quad K=A D-7D. $
#sub([为何存在失配],[Why some pair fails])
#b([这里方括号为指示函数。分支内没有边，故 $"tr"(A P)=0$。又有 $"tr"(P)=3192(b-1)$。矩阵 $P$ 对称，各行和为零，同一块内各行相同，因此 $P^2=56P$。],[Brackets denote indicators. Since each branch is independent, $"tr"(A P)=0$. Also $"tr"(P)=3192(b-1)$. The symmetric matrix $P$ has zero row sums and equal rows within each block, giving $P^2=56P$.])

#b([由 #prior("59")，$D!=0$。简言之，若 $A P=P A$，则 $P^2=56P$ 及 $P J=J P=0$ 使 $(A+8I)P \/ 840$ 幂等。由于 $"tr"(A P)=0$，其迹为 $152(b-1) \/ 5$，对 $b=2,4,7,8,14,28$ 都非整数，矛盾。],[By #prior("59"), $D!=0$. Indeed, if $A P=P A$, then $P^2=56P$ and $P J=J P=0$ make $(A+8I)P \/ 840$ idempotent. Since $"tr"(A P)=0$, its trace is $152(b-1) \/ 5$, nonintegral for each $b=2,4,7,8,14,28$, a contradiction.])
#sub([交换子的行与列],[Rows and columns of the commutator])
#b([矩阵 $D$ 反对称。由 $A^2+A=56I+J$ 得 $A D+D A=-D$，又有 $J D=0$。将这两式代入 $K$ 及其转置即得],[The matrix $D$ is skew-symmetric. Expanding with $A^2+A=56I+J$ gives $A D+D A=-D$, and $J D=0$. Substituting into $K$ and its transpose yields])
#boxy[$ K^T=K+15D, quad A K=-8K, quad K A=7K. $]
#b([具体地，$K^T=-D A+7D$，$A^2D=56D-A D$，所以 $A K^T=-8K+15A D=7K^T$。],[Indeed $K^T=-D A+7D$ and $A^2D=56D-A D$, so $A K^T=-8K+15A D=7K^T$.])
#b([为看清支集，取 $y in B_a$，设 $pi$ 为第 $a$ 支到异支 $B_c$ 的匹配。对 $x in B_c$ 直接计算得],[To see the support, take $y in B_a$. For the matching $pi$ from $B_a$ to another branch $B_c$ and $x in B_c$, direct evaluation gives])
$ D_(x y) = b ([x in pi(C(y))]-[x in C(pi(y))]). $
#b([由 #prior("60")，$D$ 在同支矩形上为零，非零元只出现在失配对之间。若 $D$ 的某行全零，$D A$ 同一行也为零，从而 $A D$ 和 $K$ 亦然。故 $K$ 的两指标均限于活跃分支，且同支矩形对称。],[By #prior("60"), $D$ vanishes on each same-branch square and is supported on failed pairs. A zero row of $D$ vanishes in $D A$, hence in $A D$ and $K$. The transpose formula restricts both indices of $K$ to active branches and gives symmetry within each branch.])
#pagebreak()
#top([2],[把同支对称性传到异支],[Extending symmetry across branches])
#b([由 #prior("60")，$s>=9$。假设 $s=9$，令 $H$ 为九支诱导的 8 正则图。$K$ 的每列 $f$ 在 $H$ 外为零，在 $H$ 内满足邻点值之和为 $-8 f(x)$。于是 $H$ 每条边 $x y$ 都有 $f(y)=-f(x)$。],[By #prior("60"), $s>=9$. Suppose $s=9$. The nine branches induce an 8-regular graph $H$. Each column $f$ of $K$ vanishes outside $H$ and has neighbor sum $-8 f(x)$ in $H$. Thus $f(y)=-f(x)$ on every edge $x y$ of $H$.])

#b([证明时只在违反变号的边的端点中选取 $abs(f(x))$ 最大的点。任一邻点 $z$ 或已满足变号，或也是候选端点，故 $abs(f(z))<=abs(f(x))$。八个邻点的平均值等于区间端点 $-f(x)$，它们只能都等于此值，矛盾。],[To see this, maximize $abs(f(x))$ over endpoints of violating edges if any exist. Each neighbor $z$ either obeys the rule or is another candidate, so $abs(f(z))<=abs(f(x))$. The eight values average to the endpoint $-f(x)$ of their allowed interval. All must equal it, a contradiction.])
#sub([单列能给出什么],[What one column gives])
#b([若一列在某个连通分量上非零，变号使该分量为二分图。两支间的匹配把正值点双射到另一支的负值点。再经过第三支，可知每支正负点数都等于同一整数 $t$。从一正点出发，两步到达 $8 dot 7$ 个不同的其他正点，否则产生四圈。所以 $9t>=57$，即 $t>=7$。],[A component meeting the support of a column is bipartite. Matchings biject positive vertices in one branch with negative ones in another. Using a third branch shows that every branch has the same count $t$ of each sign in that component. From one positive vertex, two steps reach $8 dot 7$ other positive vertices, all distinct since four-cycles are forbidden. Thus $9t>=57$ and $t>=7$.])
#sub([比较两个邻点和],[Comparing two neighbor sums])
#b([取 $x in B_a,y in B_c$，其中 $a,c in S$ 且 $a!=c$。记它们在第 $i$ 支的匹配点为 $x_i,y_i$，分别要求 $i!=a,i!=c$。若 $i in S without {a,c}$，对第一指标变号两次，中间使用同支对称性，得到],[Take $x in B_a,y in B_c$ with distinct $a,c in S$. Denote their mates in branch $i$ by $x_i,y_i$ when $i!=a,i!=c$, respectively. For $i in S without {a,c}$, reverse the first index twice with a same-branch transposition in between. This gives])
$ K_(y x_i)=-K_(y_i x_i)=-K_(x_i y_i)=K_(x y_i). $
#b([只剩两个特殊项。由同支对称性和一次变号得],[For the two exceptional terms, symmetry followed by one sign reversal gives])
$ K_(y x_c)=K_(x_c y)=-K_(x y), quad K_(x y_a)=-K_(y x). $
#b([由 $K A=7K$，从两个邻点和中分别去掉特殊项可得],[Using $K A=7K$ and removing these terms from the two sums gives])
#boxy[$ 7K_(y x)+K_(x y)=sum_(i in S without {a,c}) K_(y x_i)=7K_(x y)+K_(y x). $]
#b([故 $6(K_(y x)-K_(x y))=0$，从而 $K$ 整体对称。第 1 节的转置公式给出 $D=0$，矛盾。于是 $s>=10$。],[Hence $6(K_(y x)-K_(x y))=0$. Now $K$ is symmetric everywhere, so the transpose formula gives $D=0$, a contradiction. Thus $s>=10$.])
#pagebreak()
#top([3],[把十支下界代入失配计数],[Counting failed pairs])
#b([以分支为顶点，失配为边。记最小正度为 $m$。每条边计入两端，故 $2e>=s m$。由 #prior("60") 有 $s>=b+2$。再用 #prior("61") 的逐块平均不等式，对任意非负整数 $q$ 均有],[Make a graph on the branches, with one edge for each failed pair. If $m$ is its minimum positive degree, counting both ends gives $2e>=s m$. By #prior("60"), $s>=b+2$. The block average from #prior("61") gives the following inequality for each nonnegative integer $q$.])
$ (57-s)d <= (m-1)(d^2-(2q+1)d+b q(q+1)). $
#b([这里的系数来自一个块的像。设该像在目标分支的各块中分别有 $n_1,dots,n_b$ 个点，和为 $d$。像中有序点对落在不同块的个数是 $d^2-sum_i n_i^2$。由 $(n_i-q)(n_i-q-1)>=0$，这个数至多为上式右侧括号内的量。],[The factor in parentheses comes from one block image. Let $n_1,dots,n_b$ count its vertices in each target block, with sum $d$. Exactly $d^2-sum_i n_i^2$ ordered pairs in the image land in different blocks. Summing $(n_i-q)(n_i-q-1)>=0$ bounds this number by that factor.])

#b([取 $q=floor(d/b)$。当 $b=2,4$ 时，$d$ 分别为 28 和 14，故上式分别化为],[Take $q=floor(d/b)$. For $b=2,4$ the respective block sizes are 28 and 14. The two inequalities become])
$ 57-s <= 14(m-1), quad 7(57-s) <= 73(m-1). $
#sub([两种小分块数],[Two small block counts])
#b([对 $b=2$，若 $m>=5$，则 $s m>=50$。若 $m=1,2,3,4$，则 $s$ 分别至少为 $57,43,29,15$，各乘以 $m$ 都不小于 50。故 $e>=25$。],[For $b=2$, if $m>=5$ then $s m>=50$. For $m=1,2,3,4$ the respective lower bounds on $s$ are $57,43,29,15$. In each case $s m>=50$. Hence $e>=25$.])

#b([对 $b=4$，若 $m>=6$，则 $s m>=60$。下表列出其余五种情况。只有 $m=1$ 的一列容许 $s m<60$，而此时 $s=57$。],[For $b=4$, if $m>=6$ then $s m>=60$. The table handles the remaining cases. Only $m=1$ allows $s m<60$, and it requires $s=57$.])
#tab((1.2fr,1fr,1fr,1fr,1fr,1fr),[$m$],[1],[2],[3],[4],[5],[$s >=$],[57],[47],[37],[26],[16],[$s m >=$],[57],[94],[111],[104],[80])
#boxy[#b([因此 $b=4$ 时 $e>=ceil(57/2)=29$，若 $s<57$ 则 $e>=30$。例如，从一个基准分支沿直接匹配复制分块时，基准分支不活跃，适用后者。],[Thus $b=4$ gives $e>=ceil(57/2)=29$, rising to $e>=30$ if $s<57$. The latter holds when all partitions are transported directly from one base branch, which is then inactive.])]
#b([对 $b>=7$，首页表内的失配对数下界沿用 #prior("60") 和 #prior("61")。用同一不等式枚举 $10<=s<=57$ 及 $1<=m<s$ 也得到表中结果。],[For $b>=7$ the pair bounds on page one are from #prior("60") and #prior("61"). Enumerating $10<=s<=57$ and $1<=m<s$ with the averaged inequality recovers the table.])
#pagebreak()
#top([4],[独立检验与证明范围],[Independent checks and scope])
#b([对霍夫曼–辛格尔顿图，在每个根上任选四支，得到 $50 dot 35=1750$ 个诱导子图。独立程序检查它们都连通、二分且为 3 正则。将二部上的值分别设为 $1,-1$，其余点设为零，每个所得向量 $f$ 均满足全图的 $A f=-3f$。这说明单列的变号现象确实可以出现。],[For each root in the Hoffman–Singleton graph choose any four branches. The checker finds all $50 dot 35=1750$ induced graphs connected, bipartite and cubic. Assigning $1,-1$ on the two sides and zero elsewhere always gives $A f=-3f$ in the full graph. Thus the single-column sign rule really can occur.])
#sub([为何右侧特征值有用],[Why the right eigenvalue matters])
#b([在上述各子图内，给四支分别赋权 $-3,-1,1,3$，记点 $y$ 所在支的权为 $w(y)$。令 $T_(x y)=f(x)f(y)w(y)$，子图邻接矩阵为 $L$。则 $T$ 同支对称、异支不对称，每列沿边变号。因四个权之和为零，$T L=T$。],[In each induced graph give the branches weights $-3,-1,1,3$ and let $w(y)$ be the weight of the branch of $y$. Put $T_(x y)=f(x)f(y)w(y)$, and let $L$ be the induced adjacency matrix. This matrix $T$ is symmetric within branches and asymmetric across them. Columns reverse sign along edges. The weights sum to zero, so $T L=T$.])

#b([在右侧特征值为 $1$ 时，第 2 节最后的系数由 $6$ 变为 $0$。程序核对了 756,000 个有序异支点对的求和恒等式。另对每个根各取一组二等分和三等分，核对实际交换子的矩阵恒等式。],[With right eigenvalue $1$ the final coefficient in Section 2 drops from $6$ to $0$. The checker tests the sum identity on 756,000 ordered cross-branch vertex pairs. It also tests the actual commutator identities on one two-block and one three-block split per root.])
#sub([Lean 4.19.0 与相关工作],[Lean 4.19.0 and context])
#tab((1fr,1.35fr),[#b([结论],[Result])],[Shortcuts.Horizon],[#b([逐边变号],[Sign reversal])],[#code("Moore.sign_reversal")],[#b([异支对称],[Cross-branch symmetry])],[#code("Split.K_cross")],[#b([活跃支数与失配对数],[Branch and pair bounds])],[#code("Split.ten_rooted")])
#b([单列的分量计数和 7 度检验未形式化。],[The component count and degree-seven tests are outside Lean.])
#block({
  set text(size:11.6pt)
  set par(justify:false,leading:0.6em)
  b([完全图覆盖的定义与单列变号的经典无符号拉普拉斯证明分别见以下文献。这里另需比较两个方向的邻点和。],[For complete graph covers and the classical signless Laplacian proof of sign reversal, see the respective references below. We additionally compare neighbor sums in both directions.])
  [

G. Coutinho, C. Godsil, M. Shirazi & H. Zhan. #link("https://arxiv.org/abs/1504.00085")[Equiangular Lines and Covers of the Complete Graph], §3.

A. E. Brouwer & W. H. Haemers. #link("https://aeb.win.tue.nl/2WF02/spectra.pdf")[Spectra of Graphs], Proposition 1.3.9.]
})
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
