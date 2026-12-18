#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([57 度摩尔图中 400 点独立集的交集间隙],[An intersection gap for 400-cocliques in degree-57 Moore graphs])
  set document(title:if zh {"57 度摩尔图中 400 点独立集的交集间隙"} else {"An intersection gap for 400-cocliques in degree-57 Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 65 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 65]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15.3pt,15pt))
#set par(leading:b(1.22em,1.05em),spacing:1.0em)
  #sub([摘要],[Abstract])
#b([在假设存在的 57 度直径二摩尔图中，两个不同的 400 点独立集若共享超过 300 个点，就恰好共享 343 个点。我们通过计算并集外各点的邻点数，排除中间全部 42 个整数。对任意交集大小，两个这样的独立集的并都不含第三个 400 点独立集。],[Two distinct 400-vertex cocliques in a diameter-two Moore graph of degree 57 would share exactly 343 vertices if they shared more than 300. We exclude all 42 intervening integers by counting neighbors from outside the union. At every overlap size the union contains no third coclique of size 400.])
#sub([假设与记号],[Hypotheses and notation])
#b([设 $G$ 是有限简单无向 57 正则图，相邻点没有公共邻点，不相邻异点恰有一个公共邻点。对两个不同的 400 点独立集 $S,T$，令],[Let $G$ be a finite simple undirected 57-regular graph. Adjacent vertices have no common neighbor, and distinct nonneighbors have exactly one. For distinct cocliques $S,T$ of size 400 set])
$ I=S inter T, quad U=S without T, quad C=T without S, $
$ r=|I|, quad m=|U|=|C|=400-r. $
#boxy[
#b([*交集定理*　$r=343$ 或 $r<=300$。当 $r=300$ 时，并集外每个顶点在 $C$ 中恰有一个或两个邻点。],[*Intersection theorem.* Either $r=343$ or $r<=300$. At $r=300$, every vertex outside the union has one or two neighbors in $C$.])

#b([*并集定理*　$S union T$ 内的 400 点独立集只有 $S$ 和 $T$。由 $U union C$ 诱导的子图连通。],[*Union theorem.* Only $S$ and $T$ are size-400 cocliques in $S union T$. The subgraph induced by $U union C$ is connected.])
]
#b([#prior("56") 证明了 $r<=343$，并刻画了等号。本篇研究的是可能的下一个交集大小以及交换能否分步完成。],[#prior("56") proved $r<=343$ and characterized equality. We ask how close a smaller overlap could be to 343 and whether an exchange can be split into stages.])
#note(b([结论均以图和相应独立集存在为前提，未证明 300 或 343 可达。],[Both the graph and the cocliques are hypothetical. Attainment of 300 or 343 is not asserted.]))
#pagebreak()
#top([1],[并集外的两次计数],[Two counts outside the union])
#b([从任一点出发按距离计数，共有 $1+57+57 dot 56=3250$ 个点。由 #prior("55")，一个 400 点独立集外的每个顶点在该集中有 8 个邻点。因此 $U$ 与 $C$ 之间的二部图是 8 正则的，$I$ 与两侧均无边。],[Counting vertices by distance from a root gives $1+57+57 dot 56=3250$. By #prior("55"), each vertex outside a size-400 coclique has eight neighbors in it. The bipartite graph between $U$ and $C$ is therefore 8-regular, with no edges to $I$.])
#b([记 $W=V(G) without (S union T)$，对所有 $z$ 记 $d_z=|N(z) inter C|$。每个 $x in C$ 在 $W$ 中有 49 个邻点。于是],[Write $W=V(G) without (S union T)$ and define $d_z=|N(z) inter C|$ for all $z$. Each $x in C$ has 49 neighbors in $W$. Thus])
$ |W|=2850-m, quad sum_(z in W) d_z=49m. $
#b([$C$ 中不同的两点恰有一个公共邻点。按公共邻点计数，$sum_(z in V(G)) d_z (d_z - 1) = m(m-1)$。其中 $U$ 中每个点贡献 $8 dot 7$，$T$ 中各点贡献 0。减去这两部分得],[Distinct vertices in $C$ have exactly one common neighbor. Counting ordered pairs gives $sum_(z in V(G)) d_z (d_z - 1) = m(m-1)$. Each vertex of $U$ contributes $8 dot 7$ and each vertex of $T$ contributes zero. Subtraction gives])
$ sum_(z in W) d_z (d_z - 1) = m(m-57), quad sum_(z in W) d_z^2=m(m-8). $
#sub([整数性排除连续 42 个值],[Integrality rules out 42 consecutive values])
#b([对每个整数 $d$，有 $(d-1)(d-2)>=0$。代入上面的两次计数，得到],[For every integer $d$, we have $(d-1)(d-2)>=0$. Substituting the two counts gives])
#boxy[
$ 0 &<= sum_(z in W) (d_z-1)(d_z-2) \
  &= m(m-8)-147m+2(2850-m) \
  &= (m-57)(m-100). $
]
#b([前式还给出 $m(m-57)>=0$。因 $m>0$，必有 $m=57$ 或 $m>=100$，即 $r=343$ 或 $r<=300$。],[The pair count also gives $m(m-57)>=0$. Since $m>0$, either $m=57$ or $m>=100$. This is precisely $r=343$ or $r<=300$.])
#pagebreak()
#top([2],[交于 300 点时的五类顶点],[Five vertex classes at overlap 300])
#b([设 $r=300$，于是 $m=100$。第 1 节不等式取等号，每个非负项都等于 0，故 $W$ 可分成 $W_1$ 与 $W_2$，下标表示 $d_z$ 的值。],[Suppose $r=300$, so $m=100$. Equality holds in Section 1. Every nonnegative summand must vanish, so $W$ splits into $W_1$ and $W_2$ according to the value of $d_z$.])
$ |W_1|+|W_2|=2750, quad |W_1|+2|W_2|=4900. $
#b([由此得到 $|W_1|=600$，$|W_2|=2150$。每个 $z in W_j$ 在 $S,T$ 中各有 8 个邻点，所以在 $I$ 中有 $8-j$ 个，在 $U,C$ 中各有 $j$ 个。],[It follows that $|W_1|=600$ and $|W_2|=2150$. A vertex in $W_j$ has eight neighbors in each of $S,T$, so it has $8-j$ in $I$ and $j$ in each of $U,C$.])
#sub([邻点数由所在的类决定],[Neighbor counts depend only on the class])
#b([从 $z$ 出发走两步到 $C$，每个与 $z$ 不同且不相邻的终点贡献一条路。若 $z in C$，还须计入返回 $z$ 的 57 条路。于是],[Count two-step walks from $z$ to $C$. Each nonadjacent endpoint different from $z$ contributes one. If $z in C$, there are also 57 returns to $z$. Thus])
$ sum_(y in N(z)) d_y = 100 - d_z + 56 dot bold(1)_(z in C). $
#b([右端已知。左端中 $U$ 内每个邻点贡献 8，$I,C$ 中贡献 0，余下两类分别贡献 1 和 2。再用总度数 57，逐行得下表。],[On the left, a neighbor in $U$ contributes eight, one in $I$ or $C$ contributes zero, and the last two classes contribute one and two. The total degree 57 now determines each row.])
#tab((1fr,1.2fr,1fr,1fr,1fr,1fr,1fr),b([类],[Class]),b([点数],[Size]),[$I$],[$U$],[$C$],[$W_1$],[$W_2$],[$I$],[300],[0],[0],[0],[14],[43],[$U$],[100],[0],[0],[8],[6],[43],[$C$],[100],[0],[8],[0],[6],[43],[$W_1$],[600],[7],[1],[1],[5],[43],[$W_2$],[2150],[6],[2],[2],[12],[35])
#b([例如 $W_1$ 中的点在 $W$ 内有 48 个邻点。这些邻点的 $d_y$ 之和为 $99-8=91$，所以其中 $91-48=43$ 个属于 $W_2$，其余 5 个属于 $W_1$。],[For example, a vertex of $W_1$ has 48 neighbors in $W$. Their $d_y$ values sum to $99-8=91$, so $91-48=43$ lie in $W_2$ and the remaining five lie in $W_1$.])
#pagebreak()
#set text(size:b(14.7pt,14.5pt))
#set par(leading:b(1.08em,.88em),spacing:.95em)
#top([3],[并集内没有第三个 400 点独立集],[No third coclique of size 400 in the union])
#b([设 $R subset.eq S union T$ 也是 400 点独立集。必有 $I subset.eq R$，因为 $I$ 的点在并集中没有邻点，若它不属于 $R$ 就应有 8 个邻点在 $R$ 中。令 $A=R without S subset.eq C$，$a=|A|$。若 $a=0$ 则 $R=S$。],[Let $R subset.eq S union T$ be a size-400 coclique. Then $I subset.eq R$, since a vertex of $I$ has no neighbor in the union and would need eight in $R$ if omitted. Set $A=R without S subset.eq C$ and $a=|A|$. If $a=0$, then $R=S$.])
#sub([两个邻点数的乘积],[A mixed moment])
#b([令 $e_z=|N(z) inter A|$。以下求和都取遍 $z in V(G) without S$。第 1 节对两对独立集都适用，且各自新增的顶点上相应计数均为 0。故],[Write $e_z=|N(z) inter A|$. All sums below run over $z in V(G) without S$. Section 1 applies to both pairs. Adding the vertices of $A$ or $C$ to the respective sums contributes zero, giving])
$ sum_z e_z^2 = a(a-8), quad sum_z d_z^2=m(m-8). $
#b([固定 $x in A$，对 $y in N(x)$ 求 $d_y$ 之和，按第 2 节的两步计数得到 $m+56$。其中 $x$ 在 $S$ 中的 8 个邻点全在 $U$ 中，各贡献 8。因此],[For each $x in A$, the two-step count of Section 2 gives $sum_(y in N(x)) d_y=m+56$. The eight neighbors of $x$ in $S$ all lie in $U$ and contribute eight each. Hence])
$ sum_z e_z d_z=a(m+56-64)=a(m-8). $
#boxy[
$ 0 <= sum_z (m e_z - a d_z)^2 = -8 a m (m-a). $
]
#b([若 $a>0$ 就只能有 $a=m$。此时 $A=C$，加上 $I subset.eq R$，得到 $R=T$。],[For $a>0$ this forces $a=m$. Then $A=C$, which together with $I subset.eq R$ gives $R=T$.])
#b([于是固定 $S$ 后，对其余 400 点独立集 $T$ 取差集 $T without S$，所得集合族是反链。若两个不同的差集有包含关系，较小者对应的独立集就落入 $S$ 与另一个独立集的并中。],[For fixed $S$, the sets $T without S$ over all other size-400 cocliques form an antichain. Indeed, containment of two such differences would put one coclique in the union of $S$ and the other.])
#sub([连通性],[Connectivity])
#b([若 $U union C$ 的诱导子图不连通，任取一个分量。因两侧度数都是 8，分量内两侧点数相等。将 $S$ 中该分量的 $U$ 侧换成 $C$ 侧，大小不变，且没有跨分量的边，便得到第三个 400 点独立集，矛盾。],[If the graph on $U union C$ were disconnected, choose one component. Its sides have equal size by 8-regularity. Replace its $U$ side in $S$ by its $C$ side. No edge joins different components, so this gives a third coclique of size 400, a contradiction.])
#pagebreak()
#set text(size:b(13.5pt,13.8pt))
#set par(leading:b(.95em,.75em),spacing:.85em)
#top([4],[核验范围与文献],[Verification and context])
#b([Lean 4.19.0 的证明见 #code[OverlapMain.lean]。下表省略命名空间 #code[Shortcuts.Horizon.Overlap]。],[The Lean 4.19.0 proof is in #code[OverlapMain.lean]. We omit the prefix #code[Shortcuts.Horizon.Overlap] below.])
#tab((1.2fr,2fr),b([结论],[Result]),b([主要声明],[Main declarations]),b([外部计数],[Outside counts]),[#code[outer_first] · #code[outer_second]],b([间隙与端点],[Gap and endpoint]),[#code[overlap_gap] · #code[at_300]],b([混合矩与平方和],[Mixed moment and squares]),[#code[outer_mixed] · #code[weighted_square]],b([并集与连通性],[Union and connectivity]),[#code[union_rigid] · #code[no_split]])
#b([形式证明在 $V(G) without S$ 上求和，扣除 $C$ 中的零值贡献。端点定理核验了 $d_z in {1,2}$。第 2 节的邻点数表与第 3 节的反链结论是书面推论。连通性表述为不存在对两侧邻接关系封闭的非空真部分。],[Lean sums over $V(G) without S$ and accounts for the zero values on $C$. The endpoint theorem checks $d_z in {1,2}$. The table in Section 2 and the antichain in Section 3 are written corollaries. Connectivity is stated as the absence of a nonempty proper part closed under adjacency across both sides.])
#sub([独立计算],[Independent checks])
#b([程序 #code[checks/check.py] 核对间隙多项式、平方和及五类顶点间的边数平衡。还枚举彼得森图中 5 个四点独立集和霍夫曼–辛格尔顿图中 100 个十五点独立集。对全部 10 对与 4950 对，分别核对相应参数下的计数、连通性及并集内的独立集。],[The program #code[checks/check.py] checks the gap polynomial, square identity and edge balances between classes. It also lists all five size-four cocliques in the Petersen graph and all 100 size-fifteen cocliques in the Hoffman–Singleton graph. For all 10 and 4,950 pairs it checks the analogous counts, connectivity and union property.])
#b([霍夫曼–辛格尔顿图的 4950 对按交集大小 $0,3,5,8$ 分组，分别有 $350,1750,2100,750$ 对。这些低度例子仅用于交叉核对。],[For the Hoffman–Singleton graph the overlaps $0,3,5,8$ occur in $350,1750,2100,750$ pairs, respectively. These smaller examples serve as cross-checks.])
#sub([文献定位],[Context])
#b([Fiol 与 Garriga 研究了强正则图中独立集外的诱导子图。Dalfó 综述的定理 5.5 讨论了这里的 400 点情形。本文针对两个独立集，直接计算邻点数的矩。],[Fiol and Garriga studied the graph induced outside a coclique in a strongly regular graph. Theorem 5.5 of Dalfó’s survey discusses the 400-point case. Here we use moments of neighbor counts to compare two cocliques.])
#block({
  set text(size:10.6pt)
  set par(justify:false,leading:.5em,spacing:.48em)
  [M. A. Fiol and E. Garriga (2006). #link("https://doi.org/10.1080/03081080500143902")[On outindependent subgraphs of strongly regular graphs].

  C. Dalfó (2019). #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph].]
})
#note(b([Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化、计算与双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the research. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
