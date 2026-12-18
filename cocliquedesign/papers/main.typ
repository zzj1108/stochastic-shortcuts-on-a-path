#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([57 度摩尔图的极值独立集与 343 点交集条件],[Extremal cocliques and the 343-point intersection condition in degree-57 Moore graphs])
  set document(title:if zh {"57 度摩尔图的极值独立集与 343 点交集条件"} else {"Extremal cocliques and the 343-point intersection condition in degree-57 Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 56 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 56]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15pt,15pt))
#set par(leading:b(1.2em,1.03em),spacing:1.0em)
  #sub([摘要],[Abstract])
#b([若 57 度直径二摩尔图含有两个不同的 400 点独立集，它们至多有 343 个公共点。我们用原图直接诱导的区组设计刻画等号，并给出从一个独立集构造另一个独立集的交换规则。],[Two distinct 400-vertex cocliques in a diameter-two Moore graph of degree 57 would share at most 343 vertices. We characterize equality in a block design read from the graph and give an exchange rule that constructs one coclique from the other.])
#sub([假设与记号],[Hypotheses and notation])
#b([设 $G$ 是 57 正则有限简单无向图，相邻点无公共邻点，不相邻异点恰有一个公共邻点。取一个包含 400 个两两不相邻顶点的独立集 $S$，记 $W=V(G) without S$。对每个 $x in W$ 定义],[Let $G$ be a finite simple undirected 57-regular graph. Adjacent vertices have no common neighbor, and distinct nonneighbors have exactly one. Fix a coclique $S$ of size 400 and put $W=V(G) without S$. For each $x in W$ define])
$ B_x=N(x) inter S, quad F_x={x} union (N(x) inter W). $
#boxy[
#b([*交换定理*　给定 $C subset.eq W$ 且 $|C|=57$，下列条件等价。],[*Exchange theorem*　For $C subset.eq W$ of size 57 the following are equivalent.])

#b([1. 存在 400 点独立集 $T$，使 $T without S=C$，$|S inter T|=343$。],[1. A 400-vertex coclique $T$ has $T without S=C$ and $|S inter T|=343$.])

#b([2. 以 $C$ 中各点为中心的 $F_x$ 两两不交，且没有一点属于全部相应的 $B_x$。],[2. The sets $F_x$ for $x in C$ are pairwise disjoint, and the corresponding blocks $B_x$ have no point in common.])
]
#b([当交集达到 343 个点时，换出的 57 个点与换入的 57 个顶点所对应的区组构成七阶射影平面。],[At equality the 57 points removed and 57 blocks inserted form a projective plane of order seven.])
#note(b([400 是上界。本文没有证明该图存在、独立数达到 400 或交集达到 343。],[The argument establishes neither the existence of the graph nor attainment of the bounds 400 and 343.]))
#pagebreak()
#top([1],[外部顶点给出的平行类],[Parallel classes from outside vertices])
#b([从任一点出发，两层邻域共有 $1+57+57 dot 56=3250$ 个点，故 $|W|=2850$。由 #prior("55") 的等号条件，每个 $x in W$ 在 $S$ 中恰有 8 个邻点。集合 $S$ 中任意两个不同的点有唯一公共邻点，且该点属于 $W$。因此 $B_x$ 构成 $2$-$(400,8,1)$ 设计。不同标号不可能给出相同区组，否则区组中任意两点会有两个公共邻点。],[Counting the two layers around a root gives $1+57+57 dot 56=3250$ vertices, so $|W|=2850$. By the equality case of #prior("55"), each $x in W$ has exactly eight neighbors in $S$. Each pair of distinct points of $S$ has a unique common neighbor in $W$. Thus the $B_x$ form a $2$-$(400,8,1)$ design. Duplicate blocks would give two common neighbors to any two of their points.])
#sub([一个中心给出一次划分],[One partition per center])
#b([每个 $F_x$ 有 $1+57-8=50$ 个标号。若 $a in S$ 邻接 $x$，则在这一类中只有 $B_x$ 覆盖 $a$，否则会出现三角形。若不邻接，唯一的公共邻点 $z$ 属于 $W$，此时 $B_z$ 是该类中唯一覆盖 $a$ 的区组。所以 $F_x$ 对应一个平行类，即其区组划分了 $S$。],[Each $F_x$ contains $1+57-8=50$ labels. If $a in S$ is adjacent to $x$, only $B_x$ in this class covers $a$, since triangles are excluded. Otherwise their unique common neighbor $z$ lies in $W$, and only $B_z$ covers $a$. Hence the blocks indexed by $F_x$ partition $S$, forming a parallel class.])
#tab((2.2fr,1fr,1fr),b([不同中心 $x,y$],[Distinct centers $x,y$]),[$|B_x inter B_y|$],[$|F_x inter F_y|$],b([相邻],[Adjacent]),[0],[2],b([公共邻点在 $S$],[Common neighbor in $S$]),[1],[0],b([公共邻点在 $W$],[Common neighbor in $W$]),[0],[1])
#b([相邻时类的交集恰为 ${x,y}$。不相邻时，公共邻点的位置决定上表后两行。固定 $a in S$，过 $a$ 的 57 个区组称为点束。以其标号为中心的 57 个类两两不交，覆盖 $57 dot 50=2850$ 个标号。],[Adjacent centers share exactly the labels ${x,y}$. Otherwise the location of the common neighbor gives the last two rows. The 57 blocks on a fixed point $a in S$ form a pencil. The corresponding classes are disjoint and cover all $57 dot 50=2850$ labels.])
#pagebreak()
#top([2],[两个独立集的交集上界],[Bounding the overlap of two cocliques])
#b([设 $T$ 是另一个 400 点独立集。令 $C=T without S$，$U=S without T$，$m=|C|=|U|>0$。对 $a in S$，记 $d_a$ 为 $C$ 中与 $a$ 邻接的点数。],[Let $T$ be a different 400-vertex coclique. Set $C=T without S$, $U=S without T$ and $m=|C|=|U|>0$. For $a in S$, let $d_a$ count its neighbors in $C$.])
#b([若 $a in U$，它在 $T$ 中的 8 个邻点全在 $C$ 中，故 $d_a=8$。若 $a in S inter T$，则 $d_a=0$。对任意 $x in C$，有 $B_x subset.eq U$。把 $B_x$ 中每一点所在的选中区组逐个计数，得到],[For $a in U$, its eight neighbors in $T$ all belong to $C$, so $d_a=8$. For $a in S inter T$, we have $d_a=0$. Take $x in C$. Then $B_x subset.eq U$. Counting the selected blocks through each point of $B_x$ gives])
#boxy[
$ 64=sum_(a in B_x) d_a = sum_(y in C) |B_x inter B_y| <= 8+(m-1). $
]
#b([右端的 8 来自 $y=x$。其余每项至多为 1，因为两个不同区组不能共享两点。因此 $m>=57$，即 $|S inter T|<=343$。],[The term with $y=x$ contributes eight. Each remaining term contributes at most one because two distinct blocks cannot share two points. Hence $m>=57$ and $|S inter T|<=343$.])
#sub([等号迫使每对区组相交],[Equality forces every pair of blocks to meet])
#b([当 $m=57$ 时，对每个 $x in C$ 上式都取等，所以选中的区组两两交于一点。由第 1 节的表，相应的 57 个平行类两两不交。由于每点至多在 8 个选中区组中，它们不可能构成点束。交换定理的正向得证。],[When $m=57$, equality holds for every $x in C$. Each pair of selected blocks meets in one point. By the table in Section 1 the 57 parallel classes are pairwise disjoint. No point lies on more than eight selected blocks, so they cannot form a pencil. This proves the forward implication.])
#sub([检查其他交集大小],[Testing other overlap sizes])
#b([更一般地，每个 $B_x$ 总与其余选中区组中的 56 个相交，另有 $m-57$ 个与它不交。把区组不交的标号连边，所得辅助图是正则图。例如，假设两独立集交于 342 个点，那么这个辅助图必须是完美匹配。这是必要条件，不能据此认定该交集大小可达。],[More generally, every $B_x$ meets exactly 56 other selected blocks and misses $m-57$. Joining distinct labels for disjoint blocks therefore gives a regular graph. For example, an overlap of 342 vertices would force this auxiliary graph to be a perfect matching. This is only a necessary condition.])
#note(b([这项筛选直接来自上式的逐行计数，作为书面推论列出。],[This screening test is a written corollary of the row count above.]))
#pagebreak()
#top([3],[从平行类反向构造独立集],[Constructing a coclique from the classes])
#b([反过来，取满足定理条件 2 的 $C$。令 $U=union_(x in C) B_x$。由第 1 节，每两个选中区组恰交于一点，且 $C$ 独立。下面证明这个并集恰有 57 个点。],[Conversely, take $C$ satisfying condition 2 and let $U=union_(x in C) B_x$. Section 1 shows that each pair of selected blocks meets in one point and that $C$ is independent. We show that the union has exactly 57 points.])
#sub([每一点恰在八个选中区组中],[Each point of the union lies on eight selected blocks])
#b([取 $a in U$。因不存在公共点，可选一个不含 $a$ 的区组 $B_y$，$y in C$。每个过 $a$ 的选中区组都与 $B_y$ 相交，交点互不相同，否则两个区组将共享 $a$ 与另一点。因此 $d_a<=8$。],[Take $a in U$. Since no point is common to all selected blocks, some $B_y$ with $y in C$ misses $a$. Each selected block through $a$ meets $B_y$, and the intersection points are distinct. A repeated intersection would give two blocks sharing both $a$ and another point. Thus $d_a<=8$.])
#b([第 2 节的逐行计数对每个 $x in C$ 给出等式。八个不超过 8 的数之和为 64，故每个均为 8。对所有关联计数得 $8|U|=8 dot 57$。],[The row count in Section 2 now gives equality for every $x in C$. Eight terms bounded by eight with sum 64 must all equal eight. Counting incidences gives $8|U|=8 dot 57$.])
#b([过每个点的八个区组覆盖其余 $8 dot 7=56$ 个点，且不重复。这正是七阶射影平面的关联结构。],[The eight blocks through a point cover $8 dot 7=56$ other points without repetition. These are precisely the incidences of a projective plane of order seven.])
#boxy[
$ T=(S without U) union C. $
#b([$S$ 中与 $C$ 相邻的点恰好组成 $U$，所以 $T$ 独立。它有 $343+57=400$ 个点，恰好保留 $S$ 中 343 个点。],[The neighbors of $C$ in $S$ are exactly $U$, so $T$ is independent. Its $343+57=400$ vertices include exactly 343 from $S$.])
]
#tab((1.5fr,1fr,1.7fr),b([中心对应的区组],[Center blocks]),[$|U|$],b([各点在区组中出现的次数],[Point frequencies]),b([点束],[Pencil]),[400],b([1 点 57 次，其余 1 次],[One at 57, others at 1]),b([射影平面],[Projective plane]),[57],b([57 点各 8 次],[57 points at 8 each]))
#note(b([点束覆盖整个 $S$，不能用于这一步交换。这说明定理中排除公共点的条件不可省略。],[A pencil covers all of $S$ and cannot be used for this exchange. This explains the no-common-point condition.]))
#pagebreak()
#set text(size:b(13.6pt,13.8pt))
#set par(leading:b(.96em,.76em),spacing:.84em)
#top([4],[核验与相关工作],[Checks and related work])
#b([Lean 4.19.0 以 #prior("55") 的 #code[Moore.coclique400] 为出发点。下表列出 #code[DesignMain.lean] 的主要定理，省略命名空间。],[The Lean 4.19.0 proof uses #code[Moore.coclique400] from #prior("55"). The main declarations in #code[DesignMain.lean] are listed without namespace prefixes.])
#tab((1.2fr,2.1fr),b([内容],[Result]),b([入口],[Declaration]),b([设计与平行类],[Design and classes]),[#code[design] · #code[parallel] · #code[pencil]],b([类的交集],[Intersections]),[#code[touches] · #code[nonadjacent] · #code[disjoint_iff]],b([交集上界与交换],[Bound and exchange]),[#code[overlap_bound] · #code[exchange_iff]],b([射影平面关联],[Plane incidences]),[#code[tight] · #code[footprint_size] · #code[plane]])
#b([令 $k$ 为度数。独立程序在彼得森图和霍夫曼–辛格尔顿图上枚举指定大小的全部独立集。对每个 $S$，再枚举两两不交的类所能组成的完整划分，按中心标号计数。所有非点束划分给出的交换结果，与直接枚举得到的交集为 $|S|-k$ 的独立集完全一致。],[Let $k$ be the degree. An independent program enumerates all cocliques of the indicated sizes in the Petersen and Hoffman–Singleton graphs. For each $S$ it enumerates full partitions by disjoint classes, counted by center labels. The nonpencil exchanges give exactly the enumerated cocliques meeting $S$ in $|S|-k$ points.])
#tab((1fr,1fr,1.4fr,2.1fr),[$k$],[$|S|$],b([独立集数],[Cocliques]),b([每个 $S$ 的交换数],[Exchanges per $S$]),[3],[4],[5],[4],[7],[15],[100],[15])
#sub([文献定位],[Context])
#b([Dalfó 讨论了 400 点情形的外部图。Yang 研究了由可分解设计构造摩尔图的途径。相交区组族的经典问题见 De Boeck。本文将这些关联条件用于刻画两个独立集之间的交换。],[Dalfó studies the outside graph in the 400-point case. Yang considers constructions from resolvable designs. De Boeck treats intersecting block families. Here the incidence conditions characterize exchanges between cocliques.])
#block({
  set text(size:10.6pt)
  set par(justify:false,leading:.5em,spacing:.48em)
  [C. Dalfó. #link("https://upcommons.upc.edu/server/api/core/bitstreams/d914c5d2-c2e2-430b-aa8a-8cd8b484deff/content")[A survey on the missing Moore graph].

  X. Yang (2020). #link("https://doi.org/10.13140/RG.2.2.16569.93287")[A note on Moore graphs]. Preprint.

  M. De Boeck. #link("https://arxiv.org/abs/1601.00441")[The largest Erdős-Ko-Rado sets in $2$-$(v,k,1)$ designs].]
})
#note(b([Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化、计算与双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the research. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
