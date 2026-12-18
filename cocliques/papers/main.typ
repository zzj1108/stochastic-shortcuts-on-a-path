#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([57 度摩尔图的独立集上界与近等号结构],[Independent sets and near equality in degree-57 Moore graphs])
  set document(title:if zh {"57 度摩尔图的独立集上界与近等号结构"} else {"Independent sets and near equality in degree-57 Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 55 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 55]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #set text(size:b(14.6pt,14.8pt))
#set par(leading:b(1.11em,1.02em))
#sub([摘要],[Abstract])
#b([57 度直径二摩尔图若存在，经典的霍夫曼界给出独立数至多 400。我们考察上界两侧各相差一个顶点的情形。一个整数偏差的局部递推式同时给出 399 点独立集的唯一扩充和 401 点集的内部边数下界。],[For a degree-57 Moore graph of diameter two, the classical Hoffman bound gives independence number at most 400. We study the two sizes one vertex away from the bound. A local recurrence for integer deviations gives both unique completion at size 399 and an induced edge bound at size 401.])
#sub([定理一　唯一扩充],[Theorem 1　Unique completion])
#boxy[#b([设 $G$ 是 57 度直径二摩尔图，$S$ 是其中的 399 点独立集。恰有一个顶点 $x$ 不属于 $S$ 且与 $S$ 中所有点都不相邻。因此],[Let $S$ be an independent 399-set in a degree-57 Moore graph $G$ of diameter two. Exactly one vertex outside $S$ has no neighbor in $S$. Consequently])
$ alpha(G)<=398 quad "or" quad alpha(G)=400. $]
#b([令 $b_x=|N(x) inter S|$。在 $S$ 外，全部 2,851 个顶点的邻接数分布被唯一确定。],[Write $b_x=|N(x) inter S|$. The distribution of these counts over all 2,851 outside vertices is forced.])
#tab((2fr,1fr,1fr,1fr),[$b_x$],[0],[7],[8],b([顶点数],[Vertices]),[1],[57],[2,793])
#sub([定理二　唯一删除],[Theorem 2　Unique deletion])
#boxy[#b([任意 401 个顶点至少诱导 8 条边。恰有 8 条时，它们构成一颗星，且删去星心是得到 400 点独立集的唯一方式。反之，若能删去一点得到独立集，则恰有 8 条边。],[Every 401 vertices induce at least eight edges. At equality the edges form a star, and deleting its center is the unique way to obtain an independent 400-set. Conversely, any 401-set admitting such a deletion induces eight edges.])]
#note(b([本文的结论只限制可能的图和独立集，不保证其中任何对象存在。],[All assertions are conditional. No existence of the graph or of such large independent sets is assumed beyond the hypotheses.]))
#pagebreak()
#top([1],[从独立集上界到整数偏差],[From the ratio bound to integer deviations])
#b([全篇假定 $G$ 是有限非空简单无向图，每点度数为 57，相邻点无公共邻点，非相邻异点恰有一个公共邻点。图有 3,250 个顶点。令 $A$ 为邻接矩阵，$J$ 为全一矩阵。数两步游走得到],[Throughout, $G$ is a finite nonempty simple undirected graph of degree 57. Adjacent vertices have no common neighbor, and distinct nonneighbors have exactly one. The graph has 3,250 vertices. Counting two-step walks gives the following relation for its adjacency matrix $A$ and the all-ones matrix $J$.])
$ A^2+A=J+56 "Id". $
#sub([独立集的邻接数],[Neighbor counts for independent sets])
#b([先取任意大小为 $s$ 的独立集 $S$。每条与 $S$ 相接的边都跨越该割，故由 #prior("54") 的平方和界，$50 dot 57s<=s(3250-s)$。于是 $s<=400$。取等时，集合外各点恰有 8 个邻点在集合内。],[First let $S$ be independent of arbitrary size $s$. Its cut has size $57s$. The square identity in #prior("54") gives $50 dot 57s<=s(3250-s)$, so $s<=400$. Equality requires every outside vertex to have eight neighbors in the set.])
#sub([同一个局部方程],[A common local equation])
#b([现在令 $S$ 为任意 $s$ 点集，内部边数为 $e$，示性向量为 $I$。令 $q=A I+8I-8 bold(1)$。由矩阵关系和 #prior("54") 的两个矩，],[Now let $S$ be any $s$-set with $e$ internal edges and indicator vector $I$. Put $q=A I+8I-8 bold(1)$. The matrix relation and the two moments of #prior("54") give])
$ A q &=(s-400) bold(1)+7q, \
 sum_x q_x &=65(s-400), \
 sum_x q_x^2 &=(400-s)(520-s)+30e. $
#b([最后一式用到 $sum_x b_x^2=s(s+56)-2e$ 和 $sum_x b_x I_x=2e$。对 $s=399,e=0$，令 $d=-q$。对 $s=401,e<=8$，令 $d=q$。两种情况都满足],[The last line uses $sum_x b_x^2=s(s+56)-2e$ and $sum_x b_x I_x=2e$. Take $d=-q$ for $s=399,e=0$, and $d=q$ for $s=401,e<=8$. In both cases])
#boxy[$ sum_x d_x=65, quad sum_x d_x^2<=121, quad A d=bold(1)+7d. $]
#pagebreak()
#set text(size:b(15.2pt,15.2pt))
#set par(leading:b(1.24em,1.1em))
#top([2],[排除负偏差],[Excluding negative deviations])
#b([令 $w_x=max(0,-d_x)$，$W=sum_x w_x$。因 $d_x$ 是整数，$2w_x<=d_x^2-d_x$。由上页的总和，$W<=28$。另一方面，若 $w_x>0$，则],[Put $w_x=max(0,-d_x)$ and $W=sum_x w_x$. Integrality gives $2w_x<=d_x^2-d_x$, so $W<=28$. On the other hand, at every vertex with $w_x>0$,])
$ (A w)_x >= -(A d)_x=7w_x-1. $
#sub([沿相邻两层作估计],[A two-step estimate])
#b([假设 $a=w_x>0$，记 $M=(A w)_x$。由于 $7a-1<=M<=W<=28$，必有 $1<=a<=4$。对每个邻点 $y$，有],[Suppose $a=w_x>0$ and write $M=(A w)_x$. Since $7a-1<=M<=W<=28$, we have $1<=a<=4$. For each neighbor $y$ of $x$,])
$ (A w)_y>=a+(6-a)w_y. $
#b([若 $w_y=0$，右侧的 $a$ 来自邻点 $x$。若 $w_y>=1$，上式由 $7w_y-1$ 这个下界得到，两者之差是 $(a+1)(w_y-1)>=0$。对 $y in N(x)$ 求和，并用 $A^2+A=J+56 "Id"$，得到],[If $w_y=0$, the contribution of $x$ supplies the bound. Otherwise $7w_y-1$ exceeds or equals the claimed bound by $(a+1)(w_y-1)$. Sum over $y in N(x)$ and use $A^2+A=J+56 "Id"$ to obtain])
$ W+56a-M=(A^2 w)_x >=57a+(6-a)M. $
#boxy[$ W>=a+(7-a)M>=a+(7-a)(7a-1). $]
#tab((2fr,1fr,1fr,1fr,1fr),[$a$],[1],[2],[3],[4],b([$W$ 的下界],[Lower bound on $W$]),[37],[67],[83],[85])
#b([四种情况都与 $W<=28$ 矛盾。因此每个 $d_x$ 都非负。],[All four values exceed 28. Thus every $d_x$ is nonnegative.])
#pagebreak()
#top([3],[偏差的全部非零位置],[The support of the deviations])
#b([我们先证明，两种情形都恰有一个偏差为 8 的顶点 $x$，且其余正偏差恰好出现在它的 57 个邻点上。],[In either case we show that a unique vertex $x$ has deviation 8. The other positive entries occur precisely at its 57 neighbors.])
#sub([第二矩迫使出现大偏差],[A large entry is necessary])
#b([若所有偏差仅为 0 或 1，则第二矩为 65。但在 399 点的情形，第二矩是 121。在 401 点的情形，第二矩是 $30e-119$，它也不能等于 65，因为 184 不能被 30 整除。故存在 $d_x>=2$。],[If all deviations were 0 or 1, the second moment would be 65. At size 399 it is 121. At size 401 it is $30e-119$, which cannot equal 65 since 30 does not divide 184. Thus $d_x>=2$ for some $x$.])
#b([若某邻点 $y$ 的偏差为零，由非负性得到 $1=(A d)_y>=d_x$，矛盾。故所有 57 个邻点的偏差至少为一，于是],[If a neighbor $y$ had deviation zero, nonnegativity would give $1=(A d)_y>=d_x$, a contradiction. All 57 neighbors therefore have deviation at least one. Hence])
$ 1+7d_x=(A d)_x>=57, quad d_x>=8. $
#b([这 57 个邻点与 $x$ 的偏差总和已经至少为 65，恰好用尽第一矩。因而 $d_x=8$，邻点偏差全为 1，其余全为零。第二矩必为 121。],[The 57 neighbors and $x$ already contribute at least 65 to the first moment. This forces $d_x=8$, every neighbor entry equal to 1, and all other entries zero. The second moment must be 121.])
#tab((2fr,1fr,1fr,1fr),b([所在位置],[Location]),[$x$],[$N(x)$],b([其余],[Rest]),b([顶点数],[Vertices]),[1],[57],[3,192],b([偏差],[Deviation]),[8],[1],[0])
#sub([399 点情形],[The case of 399 vertices])
#b([在独立集上 $d$ 为零，集外 $d_y=8-b_y$。所以 $x$ 是唯一能补入的点，57 个邻点在原集合中各有 7 个邻点。其余 2,793 个集外点各有 8 个，定理一得证。],[On the independent set $d$ vanishes. Outside, $d_y=8-b_y$. Thus $x$ is the unique available vertex. Its 57 neighbors each meet the set seven times. The remaining 2,793 outside vertices each meet it eight times, proving Theorem 1.])
#pagebreak()
#top([4],[401 点的取等结构],[Equality on 401 vertices])
#b([只需讨论 $e<=8$。上一节给出 $30e-119=121$，故 $e=8$。集合内的偏差正好是内部度数。于是每条内部边的两个端点都落在 $x$ 的闭邻域中。由于图无三角形，$x$ 的邻点之间没有边，所有内部边都必须经过 $x$。],[It suffices to consider $e<=8$. Section 3 gives $30e-119=121$, hence $e=8$. On the set the deviations are internal degrees. Both endpoints of any internal edge therefore lie in the closed neighborhood of $x$. Since no two neighbors of $x$ are adjacent, every internal edge must contain $x$.])

#b([这也说明 $x$ 属于集合，且只有它能同时消去八条边。反向看，若删去一点得到 400 点独立集，由第 1 节的等号条件，被删点与其中恰好八点相邻。定理二得证。],[In particular $x$ belongs to the set. Only its deletion removes all eight edges. Conversely, if one deletion leaves an independent 400-set, the equality condition in Section 1 gives exactly eight neighbors of the deleted vertex in that set. This proves Theorem 2.])
#sub([内部度与外部邻接数],[Inside degrees and outside counts])
#b([中心 $x$ 的 57 个邻点有八个在集合内，其余 49 个在集合外。这 49 个外点各有九个邻点在集合内。],[Eight of the 57 neighbors of the center $x$ lie inside the set. The other 49 lie outside and each has nine neighbors in the set.])
#tab((1.4fr,1fr,1fr,1fr,1fr),[$b_y$],[0],[1],[8],[9],b([集内],[Inside]),[392],[8],[1],[0],b([集外],[Outside]),[0],[0],[2,800],[49])
#sub([与割边界的关系],[Relation to cut bounds])
#b([单用 #prior("54") 的整数修正，401 点集至少诱导七条边。局部方程排除了七条边，并在八条边时恢复了全部内部邻接关系。],[The rounded bound of #prior("54") alone requires seven induced edges on 401 vertices. The local equation rules out seven and identifies every internal edge at eight.])
#boxy[#b([因此，存在 399 点独立集、存在 400 点独立集、存在恰有八条内部边的 401 点集，三个条件彼此等价。由 400 点独立集删去任意一点或添入任意外点即得到另两种集合。],[An independent 399-set, an independent 400-set and a 401-set inducing exactly eight edges are equivalent in existence. From an independent 400-set, remove any member or add any outside vertex to obtain the other two configurations.])]
#pagebreak()
#set text(size:b(14.8pt,14.9pt))
#set par(leading:b(1.1em,1.04em))
#top([5],[核验范围与已有结果],[Verification and context])
#b([Lean 4.19.0 从 57 度摩尔图的局部条件推出下表中的结论。内部边数在代码中按两个方向计算，因此定理二的下界写为 16。],[Lean 4.19.0 derives the following results from the local degree-57 Moore graph conditions. The code counts internal edges in both directions, so the lower bound in Theorem 2 is written as 16.])
#tab((1.1fr,1.8fr),b([结论],[Result]),b([Lean 入口],[Lean declaration]),b([独立数上界],[Ratio bound]),[#code[Moore.coclique_bound]],b([排除负偏差],[Sign constraint]),[#code[Moore.no_negatives]],b([唯一扩充],[Completion]),[#code[Moore.unique_extension399]],b([星形结构],[Star structure]),[#code[Moore.star401]],b([边数与唯一删除],[Bound and deletion]),[#code[Moore.supersaturation401]])
#b([独立程序枚举 399 点情形的外部偏差频数向量。固定两阶矩时有 3,225 个，排除负偏差后余 66 个，应用邻点约束后只剩一个。另对 401 点情形检查 $0<=e<=8$ 的所有整数。程序只检查算术与频数约束。],[An independent program enumerates outside frequency vectors for size 399. The two moments allow 3,225 vectors. Excluding negative entries leaves 66. The local neighbor constraint leaves one. For size 401 the program checks every integer $0<=e<=8$. It tests only arithmetic and frequency restrictions.])
#b([正文统一处理两个规模。在形式化证明中，399 点情形只在集外使用邻点递推，集内偏差直接取零。两种情形共用排除负偏差的引理。],[The text treats both sizes together. In the formal proof for size 399 we apply the neighbor recurrence only outside the set and use zero deviations inside. Both cases share the lemma excluding negative deviations.])
#note(b([经典上界及 400 点取等结构见下列综述第 3 节。本篇分析上界两侧的扩充与删除问题。],[Section 3 of the following survey describes the classical bound and the equality structure at 400. Here we study completion and deletion on either side of that bound.]))
#text(size:11.8pt)[C. Dalfó (2019). #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph]. _Linear Algebra and its Applications_ 569, 1–14.]
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
