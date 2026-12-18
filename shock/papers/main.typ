#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([摩尔图的距离增量极值与双边故障重构],[Distance sums and reconstruction from edge failures in Moore graphs])
  set document(title:if zh {"摩尔图的距离增量极值与双边故障重构"} else {"Distance sums and reconstruction from edge failures in Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([L  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 50 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 50]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([在直径二摩尔图中，同样多的边失效，哪种分布对全图的距离影响最大？我们把距离总和的增量写成故障边之间的计数，确定最大值、最小值和第二小值，并用双边故障数据恢复原图。],[Which failures cause the largest increase in total distance when the number of deleted edges is fixed? We reduce this question to counting pairs of failed edges, find the maximum and the two smallest distinct values, and recover the graph from two-edge responses.])
#sub([定理一　固定故障边数的极值],[Theorem 1　Extremes at a fixed number of failures])
#b([设 $G$ 是有限非空简单无向图，每点度数均为 $k>=2$。相邻点没有公共邻点，非相邻异点恰有一个公共邻点。删去 $m<k$ 条边组成的集合 $F$，得到 $H$。记 $Q$ 为 $F$ 中互不共端点的无序边对数。],[Let $G$ be a finite nonempty simple undirected graph of degree $k>=2$. Adjacent vertices have no common neighbor and distinct nonneighbors have exactly one. Delete a set $F$ of $m<k$ edges to obtain $H$. Let $Q$ count unordered pairs of disjoint edges in $F$.])
#boxy[
$ Delta(F) &= sum_(x!=y) (d_(H)(x,y)-d_(G)(x,y)) \
          &= m(4k+3-m)+2Q. $
#b([距离按有序异点对求和。按无序点对计时，整个式子除以二。],[Distances use ordered distinct pairs. Halve the formula for unordered pairs.])
]
#tab((1.1fr,1.8fr,2.3fr),b([极值],[Extreme]),[$Delta(F)$],b([等号条件],[Equality condition]),b([最小],[Minimum]),[$m(4k+3-m)$],b([所有边共用一个端点],[Common endpoint]),b([最大],[Maximum]),[$m(4k+2)$],b([所有边两两不相交],[Pairwise disjoint edges]))
#b([两个极值总能达到。$m=0,1$ 时两者重合。$3<=m<k$ 时，第二小值比最小值大 $2(m-2)$。],[Both bounds are attained. They coincide for $m=0,1$. For $3<=m<k$ the second smallest distinct value exceeds the minimum by $2(m-2)$.])
#sub([逆问题],[The inverse question])
#b([若 $k>=3$，只观察每两条边同时失效的距离增量，便能确定哪些边共用端点。第 4 节给出由这张表恢复全部顶点和邻接关系的算法。],[For $k>=3$, two-edge responses reveal which edges meet. Section 4 gives an algorithm recovering all vertices and adjacencies from this table.])
#pagebreak()
#set text(size:b(14.5pt,14.6pt))
#set par(leading:b(1.06em,0.92em))
#top([1],[为什么只需考虑四种距离],[Why four distances suffice])
#b([以下给出 #prior("46") 与 #prior("49") 中距离判据的直接证明。局部条件排除了三角形和四边形。以一点为根，第一层有 $k$ 个点，第二层有 $k(k-1)$ 个点，故全图有 $n=k^2+1$ 个点。],[Here is a direct proof of the distance rule from #prior("46") and #prior("49"). The hypotheses exclude triangles and four-cycles. Around a root, the first layer has $k$ vertices and the second $k(k-1)$, giving $n=k^2+1$ vertices in all.])
#sub([原先不相邻的点],[Original nonneighbors])
#b([取不相邻的异点 $x,y$。对每个 $a in N_(G)(x)$，从 $x$ 先到 $a$，再沿最短路到 $y$。若 $a$ 与 $y$ 相邻，得到 $x a y$。否则得到 $x a b y$，其中 $b$ 是 $a,y$ 唯一的公共邻点。],[Take distinct nonneighbors $x,y$. For each $a in N_(G)(x)$, start with $x a$ and then take a shortest path from $a$ to $y$. This gives either $x a y$ or $x a b y$, where $b$ is the unique common neighbor of $a$ and $y$ in the second case.])
#b([后一种路线中，$b$ 不在 $N_(G)(x)$ 中，否则形成三角形。两个不同的 $a$ 不能通向同一个 $b$，否则 $x,b$ 有两个公共邻点。因此这 $k$ 条路线两两不共边。删去少于 $k$ 条边后，至少一条仍然连通。],[In the latter case $b$ lies outside $N_(G)(x)$ by triangle exclusion. Two choices of $a$ cannot lead to the same $b$, since $x,b$ would have two common neighbors. Thus the $k$ routes are edge-disjoint. At least one survives fewer than $k$ deletions.])
#block(above:11pt,below:5pt,image("routes.svg",width:100%))
#note(b([图 1　度数为 3 时，$x,y$ 间有一条两步路线和两条三步路线。图中只画出这三条路线经过的边。],[Figure 1. For degree three, one two-step and two three-step routes connect $x$ to $y$. Only the edges on these routes are shown.]))
#sub([原先相邻的点],[Original neighbors])
#b([若 $x y$ 失效，取一条仍可用的边 $x a$。因 $a,y$ 原先不相邻，上一段给出一条至多三步的路线。加上 $x a$，总长至多四步。更短的替代路径会与原边构成三角形或四边形，故距离恰为四。],[If $x y$ fails, choose a surviving edge $x a$. The vertices $a,y$ were nonadjacent, so the preceding argument gives a route of at most three steps. Prepending $x a$ gives at most four. A shorter alternative path would close a triangle or a four-cycle with $x y$. The distance is exactly four.])
#boxy[#b([条件 $m<k$ 保证所有距离有限。删掉一个顶点的全部 $k$ 条边就能孤立它。],[The restriction $m<k$ guarantees finite distances. Deleting all $k$ edges at a vertex isolates it.])]
#pagebreak()
#top([2],[从最短路到故障边对],[From shortest paths to edge pairs])
#b([令 $b_x$ 为顶点 $x$ 处失效的边数，$L$ 为在 $H$ 中距离超过二的有序异点对数。由上一页，失效边的两端从一步变为四步，其余失去两步可达性的点对从两步变为三步。因此],[Let $b_x$ count failures at $x$, and let $L$ count ordered distinct pairs at distance greater than two in $H$. Endpoints of a failed edge move from distance one to four. All other pairs that lose two-step access move from two to three. Thus])
$ Delta(F)=(L-2m)+3 dot 2m=L+4m. $
#b([若顶点度数为 $d$，以它为起点的一步路线有 $d$ 条，以它为中点的有向两步简单路径有 $d(d-1)$ 条。每个可达点对在这两类路径中只出现一次。比较删边前后总数，得到 #prior("47") 的恒等式。],[A vertex of degree $d$ starts $d$ one-step routes and is the middle vertex of $d(d-1)$ directed two-step simple paths. Each pair reached in one or two steps occurs just once. Comparing totals gives the identity of #prior("47").])
$ L=sum_x (k^2-(k-b_x)^2)=4k m-sum_x b_x^2. $
#sub([边对的双重计数],[Counting incidences twice])
#b([每条故障边贡献两个端点。两条不同的故障边至多共用一个端点。记 $P$ 为共端点的无序故障边对数，则],[Every failed edge has two endpoints. Two different edges share at most one endpoint. Write $P$ for the number of unordered incident pairs of failed edges. Then])
$ sum_x b_x^2 = 2m+2P = m(m+1)-2Q. $
#b([代入即得定理一的公式。$Q=0$ 时，若有两条边 $x a,x b$，其余边必须都经过 $x$，否则只能是 $a b$，产生三角形。于是最小值恰对应星形。$P=0$ 则恰好是匹配，给出最大值。],[Substitution gives Theorem 1. If $Q=0$ and two edges are $x a,x b$, any edge avoiding $x$ would have to be $a b$, forming a triangle. Hence precisely the stars minimize the increase. The maximum requires $P=0$, exactly the matching condition.])
#sub([例　彼得森图失去两条边],[Example　Two failures in the Petersen graph])
#b([$T_i$ 表示距离为 $i$ 的有序异点对数。删边前距离总和为 150。两行中，距离为二和三的点对数分别相差两对。],[Let $T_i$ count ordered pairs at distance $i$. The original sum is 150. Only the counts at distances two and three differ, each by two.])
#tab((1.6fr,1fr,1fr,1fr,1fr,1fr),b([故障边],[Failures]),[$T_1$],[$T_2$],[$T_3$],[$T_4$],[$Delta$],b([共端点],[Incident]),[26],[46],[14],[4],[26],b([不相交],[Disjoint]),[26],[44],[16],[4],[28])
#pagebreak()
#top([3],[第二小值与取等构造],[The first gap above the minimum])
#b([星形取任一点处的 $m$ 条边即可。要构造匹配，在根的邻点中选 $m$ 个，从每个邻点向第二层各取一条边。不同分支的第二层顶点互异，故这些边构成匹配。],[A star comes from choosing $m$ edges at any root. To construct a matching, choose $m$ neighbors of the root and take one outward edge from each to the second layer. Distinct branches have disjoint second layers.])
#sub([局部下界与取等构造],[A local bound and a sharp example])
#b([若一点有 $d>=1$ 条故障边，每条不经过该点的故障边至多与这 $d$ 条边中的一条相交，否则会产生三角形。因此 $Q>=(d-1)(m-d)$。若故障边既非星形也非匹配，可选 $2<=d<=m-1$，从而],[If a vertex has $d>=1$ failed edges, every failure away from it meets at most one of those $d$ edges, by triangle exclusion. Thus $Q>=(d-1)(m-d)$. Outside stars and matchings, some $d$ lies between $2$ and $m-1$, so])
$ Q >= (m-2)+(d-2)(m-d-1) >= m-2. $
#b([匹配也满足这一界。对 $m>=3$，从 $m-1$ 条边的星形出发，选一个叶点，向外再接一条边。新边只与其中一条边相交，恰好产生 $m-2$ 对不相交边。],[A matching also satisfies the bound. For $m>=3$, start with a star of $m-1$ edges and extend one leaf by a single outward edge. The new edge meets just one spoke, producing exactly $m-2$ disjoint pairs.])
#block(above:14pt,below:2pt,image("patterns.svg",width:100%))
#note(b([图 2　只画故障边。取 $k=7,m=4$，从左至右的 $Q$ 为 0、2、6，对应距离增量 108、112、120。],[Figure 2. Failed edges only. For $k=7,m=4$, the three patterns have $Q=0,2,6$ from left to right. Their increases are 108, 112 and 120.]))
#sub([两个度数下的取值],[Two specializations])
#tab((1fr,1fr,1.5fr,1.7fr,1.4fr),[$k$],[$m$],b([最小],[Min]),b([第二小],[Second]),b([最大],[Max]),[7],[6],[150],[158],[180],[57],[56],[9#h(2pt)800],[9#h(2pt)908],[12#h(2pt)880])
#note(b([第二行以 57 度摩尔图存在为前提。以上论证既没有构造该图，也没有排除它。],[The second row is conditional on a degree-57 Moore graph existing. This argument neither constructs nor rules out such a graph.]))
#pagebreak()
#top([4],[从双边故障数据恢复原图],[Reconstructing the graph from paired failures])
#sub([定理二　只需要边的编号和增量表],[Theorem 2　Edge labels and a response table suffice])
#b([设 $k>=3$。已知度数 $k$ 和每条边的唯一编号，尚不知道各边的端点。对每一对不同编号 $e,f$，记录只删这两条边时的 $Delta({e,f})$。这张表在顶点重标号意义下唯一确定 $G$。],[Suppose $k>=3$. We know $k$ and a distinct label for each edge, with the endpoints hidden. For each pair of distinct labels $e,f$, record $Delta({e,f})$ when just these two edges fail. The table determines $G$ up to vertex relabeling.])
#tab((2fr,1.2fr,1fr,1fr),b([两条边],[Edge pair]),[$Delta$],[$k=3$],[$k=7$],b([共端点],[Incident]),[$8k+2$],[26],[58],b([不共端点],[Disjoint]),[$8k+4$],[28],[60])
#b([定理一直接给出上表。把取较小值的边对连起来，就得到 $G$ 的线图。线图重构有经典理论（Whitney，1932）。在这里可用一个直接算法。],[Theorem 1 gives the table. Joining labels at the lower value gives the line graph of $G$. Line-graph reconstruction is classical (Whitney, 1932). In this setting we can use a direct algorithm.])
#boxy[#b([令 $R_e$ 包含 $e$ 自身和所有与 $e$ 取较小值的编号。每遇到一对取较小值的 $e,f$，就保留 $R_e inter R_f$。相同集合只保留一次。将不同且交集非空的集合连边。],[Let $R_e$ contain $e$ and its lower-value partners. For every lower-value pair $e,f$, keep $R_e inter R_f$. Remove duplicate sets. Join distinct sets that intersect.])]
#b([若 $e=x a$、$f=x b$，交集恰为 $x$ 处的全部边，因为任何例外都只能是 $a b$。每点都有两条边可选，不同顶点的边集最多共用一条边，故不会混淆。两个集合相交正好表示对应顶点相邻。],[Indeed, for $e=x a$ and $f=x b$, the intersection is the full star at $x$. The only possible extra edge would be $a b$, excluded by triangle-freeness. Every vertex offers two incident edges. Distinct stars share at most one edge, so they remain distinct, and they meet precisely at adjacent vertices.])
#sub([例　由两行数据找出一个点],[Example　One vertex from two rows])
#b([在彼得森图中，若编号 1、2 同时失效使距离总和增加 26，且包含自身的两行低值编号如下，],[In the Petersen graph, suppose labels 1 and 2 give 26 and the two closed rows are])
$ R_1={1,2,3,4,5}, quad R_2={1,2,3,6,7}. $
#b([则 ${1,2,3}$ 就是它们公共端点的三条关联边。遍历全部 105 对编号，去重后得到 10 个顶点。],[Then ${1,2,3}$ labels the edges at their common vertex. Processing all 105 pairs and removing duplicates gives ten vertices.])
#note(b([算法每次只删两条边。大小为 $k$ 的集合是恢复出的顶点标识。],[Every measurement deletes just two edges. The recovered sets of size $k$ label vertices.]))
#pagebreak()
#set text(size:b(14.1pt,14pt))
#set par(leading:b(0.98em,0.79em))
#top([5],[核验范围与文献],[Verification and references])
#b([本篇用 Lean 4.19.0 和 Mathlib v4.19.0 核验。每条无向故障边只记录一个方向。#code[Clean] 排除非边和重复反向记录。#code[Moore.metric_after] 和 #code[Moore.increase_sum] 把计数与实际的最短距离相连。],[The proofs use Lean 4.19.0 and Mathlib v4.19.0. Each undirected failure is recorded once. #code[Clean] excludes nonedges and reverse duplicates. #code[Moore.metric_after] and #code[Moore.increase_sum] connect the counts to shortest-path distances.])
#tab((1.15fr,2.4fr),b([结论],[Result]),b([Lean 入口（省略命名空间）],[Lean declarations, prefixes omitted]),b([计数与极值],[Formula and bounds]),[#code[pair_formula] · #code[extrema] · #code[attainment]],b([第二小值],[Second minimum]),[#code[next_bound] · #code[next_attainment]],b([重构],[Reconstruction]),[#code[probe] · #code[reconstruct] · #code[row_algorithm]],b([57 度条件推论],[Conditional case]),[#code[example57]])
#b([独立程序逐源执行广度优先搜索，复算 16,919 组。五边形和彼得森图穷举全部 $m<k$ 的情形。霍夫曼–辛格尔顿图穷举 $m<=2$，另对 $m=3,…,6$ 检查 1,391 组构造与抽样。对后两张图随机重排边的编号后，用全部双边响应恢复出的邻接关系与原图一致。],[An independent breadth-first search checked 16,919 cases. All $m<k$ were exhausted on the pentagon and Petersen graph. The Hoffman–Singleton graph was exhausted for $m<=2$, with 1,391 further constructed and sampled cases for $m=3,…,6$. On the latter two graphs, the full paired responses recovered the original adjacency after shuffling the edge labels.])

#b([共端点边对的极值问题见 Ahlswede 与 Katona（1978）。本篇把给定摩尔图中的这一计数与删边后的距离总和联系起来。],[Ahlswede and Katona (1978) studied extremal counts of incident edge pairs. Here that count controls a distance sum after failures in a fixed Moore graph.])
#sub([相关文献],[Related work])
#block({
  set text(size:11.6pt)
  set par(justify:false,leading:.6em,spacing:.65em)
  [H. Whitney (1932). #link("https://doi.org/10.2307/2371086")[Congruent graphs and the connectivity of graphs]. _American Journal of Mathematics_ 54, 150–168.

  A. J. Hoffman & R. R. Singleton (1960). #link("https://people.orie.cornell.edu/dpw/orie6334/HoffmanS60.pdf")[On Moore graphs with diameters 2 and 3]. _IBM Journal of Research and Development_ 4, 497–504.

  R. Ahlswede & G. O. H. Katona (1978). #link("https://real.mtak.hu/21103/1/paper_37.pdf")[Graphs with maximal number of adjacent pairs of edges]. _Acta Math. Acad. Sci. Hungar._ 32, 97–120.]
})
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
