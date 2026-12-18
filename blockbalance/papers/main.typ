#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([失配图中的叶点、计数与等号结构],[Leaves, edge counts and equality in the graph of failed matchings])
  set document(title:if zh {"失配图中的叶点、计数与等号结构"} else {"Leaves, edge counts and equality in the graph of failed matchings"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 69 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 69]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([假设存在 57 度直径二摩尔图。把第二层各支等分后，若每支都参与至少一对失效匹配，则失效匹配至少有 38 对。若恰有 38 对，失配图必由 19 条互不相交的三顶点路径组成。我们还用邻接矩阵与分块矩阵的交换子，限制同一分支可连接的叶点数。],[Suppose a diameter-two Moore graph of degree 57 exists. Partition its second-layer branches into equal blocks. If every branch participates in a failed matching, at least 38 matchings fail. At equality the graph of failures consists of 19 disjoint paths on three vertices. A matrix commutator also limits how many leaves can share a neighbor.])
#sub([失配图],[The graph of failed matchings])
#b([设有限简单无向图各点度数为 57，相邻点无公共邻点，非邻接异点有唯一公共邻点。固定根 $r$。由 #prior("51")，第二层分成 57 支 $B_a=N(a) without {r}$，其中 $a in N(r)$。每支 56 个点，每对异支由完美匹配 $M_(a c)$ 连接。],[Let a finite simple 57-regular graph have no common neighbor for adjacent vertices and exactly one for distinct nonneighbors. Fix a root $r$. By #prior("51") the second layer has 57 branches $B_a=N(a) without {r}$ for $a in N(r)$, each with 56 vertices. Write $M_(a c)$ for the matching from one branch to another.])

#b([将每支分为 $b$ 个大小为 $d$ 的块，$b d=56$，$1<b<56$。若匹配把同块两点送到不同块，就在分支间连边。因各块等大，判定与匹配方向无关。在该失配图中，记 $S$ 为非孤立顶点集，$s=abs(S)$，$e$ 为边数。],[Each branch has $b$ blocks of size $d$, with $b d=56$ and $1<b<56$. Join branches when the matching separates two points from the same block. Equal sizes make this test independent of orientation. In this graph let $S$ be the set of nonisolated vertices, $s=abs(S)$ and $e$ the edge count.])
#boxy[$ 2s <= 3e, quad s<57 ⇒ e >= s, quad s=57 ⇒ e >= 38. $]
#sub([为何没有孤立边],[Why an isolated edge is impossible])
#b([任一失效匹配都把某个块送入至少两个目标块。由 #prior("62") 的逐点覆盖定理，必有第三支与这对分支中至少一支失配。因此一条边的两个端点不可能都是叶点，即度数为一的点。],[A failed matching sends some block into at least two target blocks. The coverage theorem of #prior("62") gives a third branch whose matching to at least one endpoint also fails. Thus no edge can join two leaves, meaning vertices of degree one.])
#note(b([下文的叶点均指失配图中的分支。本文只给出必要条件，不证明等号能实现。],[Leaves here are branches in the graph of failures. Attainability of equality is not established.]))
#pagebreak()
#set text(size:b(14.6pt,14.5pt))
#set par(leading:b(1.03em,0.89em))
#top([1],[边数下界与三顶点路径],[The edge bound and three-vertex paths])
#b([失配图的每个非平凡连通分量都至少有三个顶点。含 $v$ 个顶点的连通图至少有 $v-1$ 条边，因为每加一条边至多合并两个分量。因此每个这样的分量都有 $v-1 >= 2v/3$ 条边。求和便得 $2s<=3e$。等号要求每个非平凡分量都恰有三个顶点、两条边。],[Every nontrivial component has at least three vertices. A connected graph on $v$ vertices needs at least $v-1$ edges since adding one edge reduces the component count by at most one. Thus each such component has at least $v-1 >= 2v/3$ edges. Summing gives $2s<=3e$. Equality requires exactly three vertices and two edges in each nontrivial component.])
#sub([形式化采用的局部计数],[A local count for formalization])
#b([对 $a in S$，记 $F(a)$ 为邻集，$g_a=abs(F(a))$。令 $h_a$ 在叶点取零，在其他非孤立点取一。逐点有],[For $a in S$ let $F(a)$ be its neighbor set and $g_a=abs(F(a))$. Put $h_a=0$ for a leaf and $h_a=1$ otherwise on $S$. At each vertex,])
#boxy[$ 4+g_a h_a <= 3g_a + sum_(c in F(a)) h_c. $]
#b([若 $a$ 是叶点，其唯一邻点的标记为一，故两边都为四。否则 $g_a>=2$，所以 $4+g_a<=3g_a$。此时等号成立当且仅当 $g_a=2$ 且它的两个邻点都是叶点。],[For a leaf the unique neighbor has mark one, so both sides equal four. Otherwise $g_a>=2$ gives $4+g_a<=3g_a$. Equality in the displayed bound now means $g_a=2$ and both neighbors are leaves.])

#b([求和时，右边每个 $h_c$ 恰被计入 $g_c$ 次，与左边的标记项抵消，留下 $4s<=6e$。这也给出同一个等号判据。反之，若各非平凡分量都是三顶点路径，则每个叶点和每个度二顶点都使局部不等式取等。],[In the sum each $h_c$ on the right occurs exactly $g_c$ times. Canceling the marked terms gives $4s<=6e$ with the same equality criterion. Conversely, if every nontrivial component is a three-vertex path, every leaf and every degree-two vertex gives local equality.])
#sub([有孤立分支时],[When a branch is isolated])
#b([由 #prior("60")，每个正度数都满足 $57-s <= (g_a-1)(d-1)$。因此若 $s<57$，则 $g_a>=2$，求和即得 $e>=s$。若 $s=57$，上面的计数给出 $e>=38$，取等时有 $57/3=19$ 个三顶点路径分量。],[By #prior("60"), every positive degree satisfies $57-s <= (g_a-1)(d-1)$. For $s<57$ this forces $g_a>=2$ and hence $e>=s$. For $s=57$ the count above gives $e>=38$, with $57/3=19$ three-vertex paths at equality.])
#pagebreak()
#set text(size:b(14.4pt,14.1pt))
#set par(leading:b(0.97em,0.8em))
#top([2],[任意两条叶边的矩阵关系],[A matrix identity for two leaf edges])
#b([令 $A$ 为全图邻接矩阵，$B(x),C(x)$ 为点 $x$ 所在的分支和块，第二层之外均为空。用方括号表示指示函数，令],[Let $A$ be the adjacency matrix of the whole graph. Write $B(x),C(x)$ for the branch and block of $x$, both empty off the second layer. With brackets for indicators put])
$ P_(x y)=b[y in C(x)]-[y in B(x)], quad D=A P-P A. $
#b([由 #prior("60")，$D$ 反对称，其非零项只出现在失配分支对的矩形内。因 $A^2+A=56I+J$，全一矩阵 $J$ 满足 $J P=P J=0$，故],[By #prior("60"), $D$ is skew-symmetric and nonzero entries occur only between branches whose matching fails. Since $A^2+A=56I+J$ and the all-ones matrix $J$ satisfies $J P=P J=0$,])
$ A D+D A=A^2 P-P A^2=-D. $
#b([设 $x in B_a,m in B_c$ 且 $a≠c$。两个矩阵乘积各只取到一个匹配点，故],[For $x in B_a,m in B_c$ with $a≠c$, each product in $D$ picks out just one matching partner, giving])
$ D_(x m)/b=[M_(a c)(x) in C(m)]-[M_(c a)(m) in C(x)]. $
#sub([逐项比较],[Entrywise comparison])
#b([设叶点 $a,j$ 的唯一邻点分别为 $c,k$。它们的邻点不是叶点，故 $a≠k$ 且 $j≠c$。任取 $x in B_a,y in B_j$，记 $m=M_(j c)(y)$、$n=M_(a k)(x)$。在位置 $(x,y)$，$D_(x y)=0$。左边两项各只可能有一个非零加数，得到],[Let leaves $a,j$ have unique neighbors $c,k$, respectively. Their neighbors are not leaves, so $a≠k$ and $j≠c$. For $x in B_a,y in B_j$ put $m=M_(j c)(y)$ and $n=M_(a k)(x)$. At $(x,y)$ we have $D_(x y)=0$. Each product on the left has at most one nonzero summand. Thus])
#boxy[$ D_(x m)=-D_(n y)=D_(y n). $]
#b([因为 $x mapsto n$ 和 $y mapsto m$ 都是双射，这两条叶边的矩形在交换行列并重新编号后相同，非零项总数也相同。],[Since $x mapsto n$ and $y mapsto m$ are bijections, the two rectangles agree after transposition and relabeling. In particular they have the same number of nonzero entries.])
#sub([当 $c=k$ 时],[When $c=k$])
#b([将叶点 $a$ 和 $j$ 的分块沿各自匹配送到 $B_c$，记所得等价关系为 $R_a,R_j$，中心原有的关系为 $R_c$。上式两端除以 $b$ 分别为],[Transport the partitions on $a,j$ to $B_c$ by their matchings. Denote the resulting equivalence relations by $R_a,R_j$ and the original center relation by $R_c$. Dividing the two sides by $b$ gives])
$ [n R_c m]-[n R_a m]=[m R_c n]-[m R_j n]. $
#b([由对称性，$R_a=R_j$。二者都与 $R_c$ 不同，否则相应的叶边不会失配。],[Symmetry gives $R_a=R_j$. Both differ from $R_c$, since otherwise the respective leaf matching would preserve blocks.])
#pagebreak()
#top([3],[一个中心能连接多少叶点],[How many leaves may share a neighbor?])
#b([称有叶邻点的顶点为中心。记 $L_c$ 为中心 $c$ 所连接的叶点集合。],[Call a vertex a center if it has a leaf neighbor. Write $L_c$ for the leaves adjacent to a center $c$.])
#boxy[#b([定理　若存在两个不同的中心 $c,k$，则 $abs(L_c)<=d-1$。],[Theorem　If $c,k$ are distinct centers, then $abs(L_c)<=d-1$.])]
#b([证明　选 $j in L_k$。这条叶边的矩形非零，每列的和为零，故可取 $y in B_j,n in B_k$ 使 $D_(n y)>0$。固定 $m=M_(j c)(y)$。对每个 $a in L_c$ 记],[Proof. Pick $j in L_k$. The rectangle of this leaf edge is nonzero and every column sums to zero, so choose $y in B_j,n in B_k$ with $D_(n y)>0$. Fix $m=M_(j c)(y)$. For each $a in L_c$ set])
$ x_a=M_(k a)(n), quad z_a=M_(a c)(x_a). $
#b([由第 2 节，$D_(x_a m)=-D_(n y)<0$。不同的 $a$ 对应不同的 $z_a$。否则从 $n$ 到同一 $z_a$ 就有两个不同的公共邻点，违反摩尔图条件。],[Section 2 gives $D_(x_a m)=-D_(n y)<0$. The $z_a$ are distinct. Otherwise $n$ and the same endpoint in $B_c$ would have two different common neighbors, contrary to the graph hypotheses.])

#b([固定一个叶点 $a_0 in L_c$，将每个 $z_a$ 送到 $u_a=M_(c a_0)(z_a)$。上一页的共同中心结论给出],[Fix $a_0 in L_c$ and send each $z_a$ to $u_a=M_(c a_0)(z_a)$. The common-center result on the previous page gives])
$ D_(u_a m)/b=[z_a R_c m]-[z_a R_(a_0) m]=D_(x_a m)/b. $
#b([于是同一列 $m$ 在同一支 $B_(a_0)$ 中有至少 $abs(L_c)$ 个不同的负项。负项只能出现在 $M_(c a_0)(m)$ 所在的块中，且匹配点本身对应零项，故至多 $d-1$ 个。],[Column $m$ thus has at least $abs(L_c)$ distinct negative entries in the single branch $B_(a_0)$. They must lie in the block of $M_(c a_0)(m)$, and this mate itself gives a zero entry. There are at most $d-1$ such positions.])
#sub([叶点总数],[The total number of leaves])
#b([若至少有两个中心，记叶点数为 $L$。中心都在 $S$ 中，且中心不可能同时是叶点。因此中心个数不超过 $s-L$。每个叶点只在一个中心计数，故],[Suppose there are at least two centers. Write $L$ for the number of leaves. All centers lie in $S$ and none is a leaf. Thus there are at most $s-L$ centers, and each leaf is counted at one center only. This gives])
$ L <= (d-1)(s-L), quad 2e >= L+2(s-L). $
#sub([书面推论　每块两点时],[Written corollary for two-point blocks])
#b([若 $s=57,d=2$，则 $e>=43$。若至少有两个中心，每个至多连接一个叶点。上式给出 $L<=28$，从而 $2e>=114-L>=86$。若只有一个中心，它所在的分量包含所有叶点，该分量边数至少为点数减一，其余分量最小度至少为二，故 $e>=56$。无叶点时 $e>=57$。],[If $s=57,d=2$, then $e>=43$. With at least two centers each has at most one leaf. The inequalities give $L<=28$ and $2e>=114-L>=86$. With one center, its component contains all leaves and has at least as many edges as its order minus one. All other components have minimum degree two, giving $e>=56$. With no leaves, $e>=57$.])
#pagebreak()
#set text(size:b(13.4pt,13.3pt))
#set par(leading:b(0.87em,0.74em))
#top([4],[不同中心的分块限制与核验],[Distinct centers and verification])
#sub([书面推论　分散的源块恰好落入两块],[Written corollary　A split block meets just two blocks])
#b([沿用第 2 节记号，设 $c≠k$。两条交叉匹配 $M_(a k)$ 和 $M_(j c)$ 都保持分块。对叶边 $a,c$ 的一对块 $U,W$，记 $t=abs(M_(a c)(U) ∩ W)$，设 $0<t<d$。对应的另一对块是 $U'=M_(c j)(W)$、$W'=M_(a k)(U)$。],[Use Section 2 with $c≠k$. Both cross matchings $M_(a k)$ and $M_(j c)$ preserve blocks. For blocks $U,W$ on the leaf edge $a,c$ suppose $0<t=abs(M_(a c)(U) ∩ W)<d$. The corresponding blocks are $U'=M_(c j)(W)$ and $W'=M_(a k)(U)$.])
#b([对 $x in U,m in W$，令 $r_x=[M_(a c)(x) in W]$，$p_m=[M_(c a)(m) in U]$。在另一条叶边上对 $U',W'$ 作相同定义并加撇号。第 2 节的等式化为],[For $x in U,m in W$ put $r_x=[M_(a c)(x) in W]$ and $p_m=[M_(c a)(m) in U]$. Use primes for the corresponding indicators on $U',W'$. Section 2 gives])
$ r_x-p_m=r'_y-p'_n, quad r_x+p'_n=r'_y+p_m. $
#b([后式左边只依赖 $x$，右边只依赖 $m$，故同为常数。因 $r_x$ 取零和一两值，该常数只能为一。于是另一矩形内恰有 $d-t$ 条匹配边。若 $U$ 分散到 $q$ 块，它们的对应矩形都以 $W'$ 为目标，总计 $q d-d<=d$，故 $q=2$。],[The last two sides depend only on $x$ and $m$, respectively, hence are constant. Since $r_x$ takes both binary values the constant is one. The other rectangle contains $d-t$ matching edges. If $U$ splits across $q$ blocks, all corresponding rectangles end at $W'$, so $q d-d<=d$ and $q=2$.])
#sub([核验与背景],[Verification and context])
#b([Lean 已验证边数及等号判据、两叶边矩阵等式、共同中心分块和叶点数上界。43 对下界和本页的两块结论为书面推论。六点标号图中无孤立边的 31,883 个实例全部通过计数检查。在 7 度霍夫曼–辛格尔顿图固定一个根，枚举 12,600 个指定叶点的分块实例，其中有 840 对不同中心的有序叶点可核对矩形等式。],[Lean verifies the count, equality criterion, leaf identity, common-center partitions and leaf limit. The bound of 43 and the two-block conclusion on this page are written corollaries. Independent tests cover 31,883 labeled six-vertex graphs without isolated edges. At one root of the Hoffman–Singleton graph, 12,600 marked-leaf assignments give 840 ordered leaf pairs at distinct centers for the rectangle test.])
#tab((1fr,1.3fr,1.5fr,1.35fr),[$d$],b([指定叶点实例],[Marked leaves]),b([异中心叶点对],[Leaf pairs]),b([观测边数],[Edge counts]),[2],[8,820],[840],[9–12],[3],[3,780],[0],[11–12])
#block({
  set text(size:11.6pt)
  set par(justify:false,leading:.55em)
  [A. J. Hoffman & R. R. Singleton (1960). #link("https://people.orie.cornell.edu/dpw/orie6334/HoffmanS60.pdf")[On Moore graphs with diameters 2 and 3]. _IBM J. Res. Dev._ 4, 497–504. #b([邻接矩阵方法。],[Adjacency matrices.])

  P. Shor (2007). #link("https://math.mit.edu/~djk/18.310/Lecture-Notes/tree_counting_notes.pdf")[Tree Counting Notes]. MIT 18.310, p. 3. #b([连通分量的标准计数。],[Standard component count.])]
})
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
