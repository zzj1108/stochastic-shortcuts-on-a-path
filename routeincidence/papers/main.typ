#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([分支路线表中的平衡回路与分块缺额],[Balanced circuits and block deficits in branch route tables])
  set document(title:if zh {"分支路线表中的平衡回路与分块缺额"} else {"Balanced circuits and block deficits in branch route tables"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 62 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 62]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([假设存在 57 度直径二摩尔图。在任意根的第二层，把每支等分成若干块。若直接匹配把一个块送入 $t$ 个不同的目标块，则至少有 $t-1$ 个第三分支与起点支或终点支之间的匹配也失效。证明利用路线拉丁方的两行，把同块两点的像按目标块归类，得到平衡有向图。],[Assume a diameter-two Moore graph of degree 57 exists. Partition each second-layer branch at any root into equal blocks. If the direct matching sends one block into $t$ distinct target blocks, at least $t-1$ third branches also have a failed matching to one of the two endpoint branches. We prove this by grouping the symbols from two rows of a route Latin square by target block.])
#sub([路线表与失效匹配],[Route tables and failed matchings])
#b([设有限简单无向图中各点度数为 57，相邻点没有公共邻点，非邻接异点恰有一个公共邻点。固定根 $r$。由 #prior("51")，各支 $B_a=N(a) without {r}$（$a in N(r)$）大小为 56，异支间的匹配记为 $M_(a c)$。固定 $a ≠ c$，记 $I=N(r) without {a}$。],[In a finite simple 57-regular graph suppose adjacent vertices have no common neighbor and distinct nonneighbors have exactly one. Fix a root $r$. By #prior("51"), the branches $B_a=N(a) without {r}$ for $a in N(r)$ have size 56 and are joined pairwise by matchings $M_(a c)$. Fix $a ≠ c$ and set $I=N(r) without {a}$.])
$ f_c=M_(a c), quad f_i=M_(i c) ∘ M_(a i) quad (i in I without {c}). $
#b([表的行是 $x in B_a$，列是 $i in I$，表项是 $f_i(x) in B_c$。每行、每列都恰好列出一次 $B_c$。每支分为 $b$ 个大小为 $d$ 的块，$b d=56$，$1<b<56$。记 $C(x)$ 为 $x$ 所在的块。],[Rows are indexed by $x in B_a$, columns by $i in I$ and entries by $f_i(x) in B_c$. Each row and column lists $B_c$ exactly once. Each branch has $b$ blocks of size $d$, with $b d=56$ and $1<b<56$. Write $C(x)$ for the block of $x$.])
#boxy[#b([若匹配把某个同块点对送到异块，称它失效。由于两侧块等大，这一性质与匹配方向无关。],[A matching fails if it sends two points in the same block to different blocks. Equal block sizes make failure independent of direction.])]
#sub([为何每行无重复],[Why each row has no repeats])
#b([若 $x in B_a$ 与 $y in B_c$ 相邻，只能用直接匹配。否则它们的唯一公共邻点在某个第三分支，唯一决定路线编号。每列都是双射，因为它是一个匹配或两个匹配的复合。],[For $x in B_a$ and $y in B_c$, adjacency permits only the direct matching. Otherwise their unique common neighbor lies in a third branch and determines the route index. Each column is a bijection because it is a matching or a composition of two matchings.])
#note(b([第 2、3 页的计数适用于一般拉丁方。第 4 页再使用摩尔图的匹配结构。],[The counts on pages 2–3 hold for general Latin squares. Page 4 uses the Moore graph matchings.]))
#pagebreak()
#set text(size:b(14.3pt,14.1pt))
#set par(leading:b(1.0em,0.86em))
#top([1],[删去整块路线后还剩多少次命中],[Counting hits after removing full routes])
#b([固定块 $U ⊆ B_a$ 与 $W ⊆ B_c$，大小同为 $d$。令 $h_i=abs(f_i(U) ∩ W)$。若 $h_i=d$ 则称为整块命中，若 $0<h_i<d$ 则称为部分命中。设整块命中有 $F$ 条，部分命中的编号集合为 $H$，定义缺额 $q=d-F$。],[Fix blocks $U ⊆ B_a$ and $W ⊆ B_c$, each of size $d$. Let $h_i=abs(f_i(U) ∩ W)$. A hit is full if $h_i=d$ and partial if $0<h_i<d$. Let $F$ count full hits and let $H$ index the partial hits. Define the deficit $q=d-F$.])
#boxy[$ sum_(i in I) h_i=d^2, quad sum_(i in H) h_i=d q. $]
#b([证明　把 $U times W$ 的点对 $(x,y)$ 放入唯一满足 $f_i(x)=y$ 的列。每个 $x in U$ 与 $W$ 中的 $d$ 个点各配对一次，故总数为 $d^2$。每条整块路线都是从 $U$ 到 $W$ 的双射。删去它们后，左右两侧每个点都恰好剩下 $q$ 个配对。这也证明第二个等式。],[Proof. Assign each pair $(x,y) in U times W$ to the unique column with $f_i(x)=y$. Each $x$ pairs once with each of the $d$ points in $W$, giving $d^2$ pairs. Every full route is a bijection from $U$ to $W$. After their removal each point on either side belongs to exactly $q$ remaining pairs. Summing over $U$ proves the second identity.])
#sub([部分命中不能只发生一次],[Partial hits cannot occur in isolation])
#b([若 $H$ 非空，则 $q>0$。任选一条部分命中的路线，再取一个未被它送入 $W$ 的 $x in U$。此点仍须经 $q$ 条其他部分路线命中 $W$。故],[If $H$ is nonempty then $q>0$. Pick a partial route and an $x in U$ that it misses, meaning that its image is outside $W$. This $x$ still needs $q$ other partial routes into $W$. Hence])
$ q+1 <= abs(H) <= d q. $
#b([当 $d=2$ 时，每条部分路线只贡献一对，故 $abs(H)=2q in {0,2,4}$。若恰有两条，则 $q=1$，二者在 $U$ 中命中不同的点，在 $W$ 中也到达不同的点。],[When $d=2$, each partial route contributes one pair, so $abs(H)=2q in {0,2,4}$. If exactly two routes hit partially, then $q=1$. They use different source points and different target points.])
#sub([没有整块命中时],[When there are no full hits])
#b([每条部分路线至多贡献 $d-1$ 对点，故 $(d-1)abs(H) >= d q$。特别地，若 $F=0$，则 $q=d$。此时 $d+1$ 条路线至多贡献 $(d-1)(d+1)=d^2-1$ 对点，少了一对。因此至少需要 $d+2$ 条部分路线。],[Each partial route contributes at most $d-1$ pairs, so $(d-1)abs(H) >= d q$. In particular, if $F=0$ then $q=d$. Even $d+1$ partial routes would contribute at most $(d-1)(d+1)=d^2-1$ pairs, one short of the total. At least $d+2$ partial routes are necessary.])
#note(b([这里的偶数性针对指定的块对。一个源块被分散的路线总数未必为偶数。],[Evenness concerns a fixed pair of blocks. The number of routes splitting a source block need not be even.]))
#pagebreak()
#top([2],[两行给出的平衡有向图],[A balanced digraph from two rows])
#b([固定同一源块中的异点 $x,u$。每列在目标块之间给出一条带编号的弧，允许自环和重弧。],[Fix distinct $x,u$ in a common source block. Each column gives a labeled arc between target blocks. Loops and parallel arcs are allowed.])
$ A_i=C(f_i(x)) arrow.r C(f_i(u))=D_i. $
#b([每个目标块在两行各出现 $d$ 次，因而入度和出度均为 $d$。若 $S$ 是任意一组目标块，令 $L_x(S)$ 和 $L_u(S)$ 分别为两行中取值落在 $S$ 的列集。它们大小同为 $d abs(S)$。减去公共部分，得到割的平衡式。],[Each target block occurs $d$ times in each row, so its indegree and outdegree both equal $d$. For any set $S$ of target blocks let $L_x(S)$ and $L_u(S)$ be the columns landing in $S$ in the respective rows. Both sets have size $d abs(S)$. Removing their intersection gives cut balance.])
#boxy[$ abs(L_x(S) without L_u(S))=abs(L_u(S) without L_x(S)). $]
#sub([每条非自环弧都有回路],[Every nonloop arc lies on a circuit])
#b([设 $A_i ≠ D_i$。删去编号 $i$ 和所有自环，令 $S$ 是从 $D_i$ 可以到达的块，包含 $D_i$ 本身。若 $A_i$ 不在 $S$ 中，原图有一条进入 $S$ 的弧 $i$，但没有弧离开 $S$，与割平衡矛盾。于是存在一条从 $D_i$ 返回 $A_i$ 的非空有向路。],[Suppose $A_i ≠ D_i$. Delete arc $i$ and all loops. Let $S$ be the blocks reachable from $D_i$, including $D_i$ itself. If $A_i$ lay outside $S$, the original graph would have an entering arc $i$ and no leaving arc, contradicting cut balance. Thus a nonempty directed path returns from $D_i$ to $A_i$.])

#b([反复删除这样的有向圈保持平衡，故所有非自环弧可以分解为有向圈。若只有两条，它们方向相反，连接同一对块。若只有三条，因每个圈至少有两条弧，只能构成一个有向三角形。],[Removing a directed cycle preserves balance, so the nonloop arcs decompose into cycles. If there are just two arcs, they join the same two blocks in opposite directions. If there are three, they form a directed triangle since every cycle has length at least two.])
#sub([整个源块恰有两条分散路线],[Exactly two routes split the entire source block])
#b([设恰有两条路线把 $U$ 送入多个块。任选它们碰到的目标块 $W$。第 1 节表明这两条路线必同时部分命中 $W$，且 $q=1$。于是每个 $x in U$ 恰经其中一条进入 $W$。两条路线共有 $2d$ 次命中，每个这样的 $W$ 恰占 $d$ 次，所以只碰到同一对目标块，且逐点交换去向。],[Suppose exactly two routes send $U$ into multiple blocks. For any target block $W$ met by either, Section 1 forces both to hit it partially, with $q=1$. Every $x in U$ thus reaches $W$ on exactly one of the two routes. Of the $2d$ hits on those routes, each such $W$ accounts for $d$. The routes therefore meet the same two blocks and exchange destinations point by point.])
#note(b([有向圈的顶点是目标块。它不表示原摩尔图中出现了三角形或其他短圈。],[Vertices of this digraph are target blocks. A directed triangle here does not give a triangle in the Moore graph.]))
#pagebreak()
#set text(size:b(14.1pt,13.9pt))
#set par(leading:b(0.95em,0.75em))
#top([3],[补偿路线限制了失效匹配的位置],[Where the other failures must occur])
#b([记 $F(a)$ 为与 $a$ 之间的匹配失效的分支集合。只有下列第三分支可能在某一同块点对的回路中出现。],[Let $F(a)$ be the branches whose matchings to $a$ fail. Only the following third branches can occur in a circuit for a same-block pair.])
$ E_(a c)=(F(a) ∪ F(c)) without {a,c}. $
#b([事实上，若 $j$ 为其余的第三分支，则 $M_(a j)$ 和 $M_(j c)$ 都保持同块关系。它们的复合也保持同块关系，弧 $j$ 只能是自环。],[Indeed, for any other third branch $j$, both $M_(a j)$ and $M_(j c)$ preserve the same-block relation. Their composition does too, so arc $j$ is a loop.])
#sub([定理　逐点覆盖目标块],[Theorem　Covering the target blocks from each point])
#b([令 $T$ 为直接匹配从块 $U$ 到达的目标块集合。对每个 $x in U$，下列包含关系同时成立。],[Let $T$ be the target blocks met by the direct image of $U$. For every $x in U$ we have])
#boxy[$ T ⊆ {C(f_j(x)) : j in {c} ∪ E_(a c)}, quad abs(T) <= 1+abs(E_(a c)). $]
#b([证明　任取 $W in T$。若 $x$ 的直接像已在 $W$ 中，则取 $j=c$。否则选 $u in U$ 使 $f_c(u) in W$。两行 $x,u$ 的直接弧进入 $W$。对单块集 $\{W\}$ 用割平衡，必有另一条弧 $j$ 离开 $W$，因而 $f_j(x) in W$，而 $f_j(u)$ 不在其中。它不是自环，故 $j in E_(a c)$。不同的 $W$ 必须使用不同的编号。],[Proof. Take $W in T$. If the direct image of $x$ belongs to $W$, use $j=c$. Otherwise choose $u in U$ with $f_c(u) in W$. The direct arc of rows $x,u$ enters $W$. Apply cut balance to $\{W\}$. Some other arc $j$ leaves $W$, so $f_j(x) in W$ and $f_j(u) ∉ W$. It is a nonloop, hence $j in E_(a c)$. Distinct target blocks need distinct indices.])
#sub([换算为两个端点的度数],[A bound on the two endpoint degrees])
#b([若 $t=abs(T) >= 2$，则 $a,c$ 本身是一对失效分支。记 $g_a=abs(F(a))$、$g_c=abs(F(c))$。去掉 $a,c$ 再扣除公共分支，可将上界改写为],[If $t=abs(T) >= 2$, then the matching between $a$ and $c$ itself fails. Write $g_a=abs(F(a))$ and $g_c=abs(F(c))$. Removing $a,c$ and accounting for common neighbors rewrites the bound as])
$ g_a+g_c >= t+1+abs(F(a) ∩ F(c)). $
#b([特别地，一对失效分支不能同时只与对方失效。],[In particular, two branches cannot each fail only with the other.])
#sub([与第 60 篇的联系],[Link to Paper 60])
#b([对每条失效匹配，取一对被直接分开的同块点。第 2 节给出的回路除直接弧以外只用 $E_(a c)$ 中的编号。由 #prior("60")，任何非平凡等分块都有失效匹配，故至少存在一个这样的回路。],[For each failed matching choose a same-block pair that it separates. Apart from the direct arc, the circuit of Section 2 uses only labels in $E_(a c)$. By #prior("60"), every proper nontrivial uniform refinement has a failed matching and hence such a circuit.])
#note(b([该界只限制失效匹配的位置，不能判定 57 度摩尔图是否存在。],[This bound restricts the locations of failed matchings. It leaves the existence question undecided.]))
#pagebreak()
#set text(size:b(13.8pt,13.6pt))
#set par(leading:b(0.91em,0.76em))
#top([4],[例子、核验与文献],[Example, verification and references])
#sub([三次分散与成对的部分命中],[Three splits and paired partial hits])
#b([在六阶循环拉丁方 $f_i(x)=(x+i) mod 6$ 中，取源块 $\{0,1\}$。目标块 $A,B,C$ 依次为 $\{0,1\}, {2,3}, {4,5}$。按块替换两行的表项。],[In the cyclic Latin square $f_i(x)=(x+i) mod 6$, take source block $\{0,1\}$. Label target blocks $\{0,1\}, {2,3}, {4,5}$ by $A,B,C$, respectively. Replace both rows by their block labels.])
#tab((1.1fr,1fr,1fr,1fr,1fr,1fr,1fr),[$i$],[0],[1],[2],[3],[4],[5],[$x=0$],[A],[A],[B],[B],[C],[C],[$u=1$],[A],[B],[B],[C],[C],[A])
#b([编号 1、3、5 的列给出有向三角形。每个目标块恰有两次部分命中。这是拉丁方层面的例子。],[Columns 1, 3 and 5 form a directed triangle. Each target block has two partial hits. This example concerns only the Latin-square argument.])
#sub([核验范围],[Scope of verification])
#b([Lean 证明两端的缺额公式、二点块的偶数性、割平衡、回返游走、两条弧互反，以及从摩尔图条件导出的逐点覆盖与基数界。圈分解、两条路线分散整块的情形和度数推论为书面证明。],[Lean proves the two deficit counts, parity for two-point blocks, cut balance, return walks, reversal for two arcs, and the pointwise coverage and cardinality bound from the graph conditions. The cycle decomposition, the two-route block case and the degree corollary are written arguments.])

#b([程序在霍夫曼–辛格尔顿图的 2,100 张有序分支表上独立核对 1,312,500 对大小为 2 或 3 的候选块。各分支内按顶点编号排序后连续等分，另核对 11,800 个直接分开的点对及其回返路线。],[Independent code checks 1,312,500 candidate block pairs of sizes two or three across 2,100 ordered tables of the Hoffman–Singleton graph. With each branch partitioned consecutively by vertex label, it verifies 11,800 directly separated pairs and their return paths.])
#sub([已有方法],[Background])
#block({
  set text(size:11.6pt)
  set par(justify:false,leading:.56em)
  [N. J. Cavenagh, C. Greenhill & I. M. Wanless. #link("https://web.maths.unsw.edu.au/~csg/papers/CGW.pdf")[The cycle structure of two rows in a random Latin square]. §1. #b([本文将经典两行置换按目标块合并。],[Here the classical two-row permutation is grouped by target block.])

  A. Moitra. #link("https://people.csail.mit.edu/moitra/docs/6854lec7.pdf")[MIT 6.854/18.415, Lecture 7] (2016), Thm. 4. #b([流分解的标准方法。],[Standard flow decomposition.])]
})
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
