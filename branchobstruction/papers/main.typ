#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([57 度摩尔图分支分块的局部失配下界],[Local bounds on incompatible branch partitions in degree-57 Moore graphs])
  set document(title:if zh {"57 度摩尔图分支分块的局部失配下界"} else {"Local bounds on incompatible branch partitions in degree-57 Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 60 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 60]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([假设存在 57 度直径二摩尔图。在任意根的第二层，每个分支有 56 个点，分支两两由完美匹配连接。#prior("59") 排除了所有匹配都保持分块的情形。这里进一步问，至少有多少个匹配会破坏分块？我们用邻接矩阵的交换子得到一个逐分支的不等式，并据此给出下表中的下界。],[Suppose a diameter-two Moore graph of degree 57 exists. Around any root, the second layer has branches of size 56 joined pairwise by perfect matchings. #prior("59") rules out simultaneous preservation of the partitions. How many matchings must fail? An inequality at each affected branch gives the bounds below.])
#sub([失配图与主定理],[The mismatch graph and the main theorem])
#b([每支等分为 $b$ 块，每块 $d$ 点，$b d=56$ 且 $1<b<56$。以 57 个分支为顶点。若一对分支间有两条匹配边，在一侧端点同块、另一侧端点异块，就在这两支之间连边。记该图的非孤立点数为 $s$，边数为 $e$。],[Split each branch into $b$ blocks of size $d$, where $b d=56$ and $1<b<56$. Make a graph on the 57 branches. Join two if some two matching edges have endpoints in the same block on one side and in different blocks on the other. Write $s$ for the number of nonisolated vertices and $e$ for the number of edges.])
#boxy[#b([定理　至少有九个非孤立分支，且对每个正度数 $g$ 都有],[Theorem　There are at least nine nonisolated branches. For every positive degree $g$,])
$ s >= max(9,b+2), quad 57-s <= (g-1)(d-1). $]
#tab((1.85fr,1fr,1fr,1fr,1fr,1fr,1fr),[$b$],[2],[4],[7],[8],[14],[28],[$d$],[28],[14],[8],[7],[4],[2],[$s >=$],[9],[9],[9],[10],[16],[30],[$e >=$],[14],[23],[29],[29],[29],[29],[$s<57$#linebreak()$e >=$],[14],[23],[36],[45],[54],[56])
#b([最后一行适用于从一个基准分支出发，把其分块沿直接匹配复制到其他各支的构造。基准分支与每一支都相容，故为孤立点。],[The last row applies when the partition of one base branch is transported to all others along the direct matchings. The base branch is then isolated.])
#note(b([每对分支至多计一次。这些是必要下界，未证明可取等。],[Each pair counts at most once. Attainment of these necessary bounds is not established.]))
#pagebreak()
#set text(size:b(14.1pt,14.1pt))
#set par(leading:b(0.97em,0.80em))
#top([1],[怎样从矩阵读出一对失配分支],[Detecting a failed matching])
#b([设 $G$ 为有限简单无向图，每点有 57 个邻点。相邻两点没有公共邻点，不相邻的异点恰有一个公共邻点。固定根 $r$。由 #prior("51")，对每个 $a in N(r)$，集合 $B_a=N(a) without {r}$ 是第二层的一个独立分支，各支两两不交，异支之间是完美匹配。],[Let $G$ be a finite simple undirected graph of degree 57. Adjacent vertices have no common neighbor and distinct nonneighbors have exactly one. Fix a root $r$. By #prior("51"), the sets $B_a=N(a) without {r}$ for $a in N(r)$ are disjoint independent branches covering the second layer. Every pair is joined by a perfect matching.])
#b([用 $B(x),C(x)$ 表示点 $x$ 所在的分支和块，第二层之外两者均为空。设 $A$ 为全图邻接矩阵，$J$ 为全一矩阵。沿用 #prior("59") 的分块矩阵，并取交换子],[Let $B(x),C(x)$ be the branch and block of $x$, both empty off the second layer. With adjacency matrix $A$ and all-ones matrix $J$ on the whole graph, take the matrix of #prior("59") and its commutator])
$ P_(x y) = b [y in C(x)] - [y in B(x)], quad D=A P-P A. $
#b([方括号为指示函数。$P$ 对称且每行和为零，故 $D$ 反对称。若 $x,y$ 同支，两项都为零。根及其邻点的邻域与每支的交集是整支或空集，因此 $D$ 在第二层以外各行各列也为零。],[Brackets are indicators. The matrix $P$ is symmetric with zero row sums and $D$ is skew-symmetric. For $x,y$ in one branch both terms vanish. The root and its neighbors see each branch in full or not at all, so rows and columns off the second layer vanish too.])
#sub([固定一列时的符号计数],[Sign counts in a fixed column])
#b([取 $y in B_a$，在异支 $B_c$ 上记从 $B_a$ 到 $B_c$ 的匹配为 $pi$。对 $x in B_c$，分别计算两项得],[Fix $y in B_a$ and let $pi$ be the matching from $B_a$ onto another branch $B_c$. Evaluating the two products at $x in B_c$ gives])
$ D_(x y) / b = [x in pi(C(y))] - [x in C(pi(y))]. $
#b([故这对分支失配当且仅当对应矩形中有非零元。右边两集合各有 $d$ 个点，都含有 $pi(y)$。因此每个分支上，这一列的正元和负元个数相等，分别至多 $d-1$。],[Thus a pair fails exactly when its rectangle has a nonzero entry. The two sets each contain $d$ points and share $pi(y)$. On each branch this column has equally many positive and negative entries, at most $d-1$ of either sign.])
#boxy[#b([记 $S$ 为非孤立分支集。一支属于 $S$ 当且仅当它含有 $D$ 的一个非零行。反对称性给出相同的列判据。],[Write $S$ for the nonisolated branches. A branch belongs to $S$ exactly when it contains a nonzero row of $D$. Skew-symmetry gives the same test with columns.])]
#pagebreak()
#top([2],[失配至少波及九个分支],[At least nine branches are affected])
#b([先说明为何 $D!=0$。由局部条件 $A^2+A=56I+J$。同块各行相等，每支各行之和为零，故 $P^2=56P$ 且 $J P=P J=0$。若 $A P=P A$，则由 #prior("58") 的迹判据或直接展开可知],[First, $D!=0$. Local neighbor counts give $A^2+A=56I+J$. Rows of $P$ agree within blocks and sum to zero on each branch, so $P^2=56P$ and $J P=P J=0$. Suppose $A P=P A$. By #prior("58"), or by direct squaring, the following matrix is idempotent.])
$ Q=frac((A+8I) P, 840), quad Q^2=Q. $
#b([此时 $Q$ 的迹应等于像空间维数。因分支内部无边，$"tr"(A P)=0$，而 $"tr"(P)=3192(b-1)$。于是 $"tr"(Q)=152(b-1)/5$，对表中六种 $b$ 均非整数，矛盾。],[This idempotent would have integral trace, the dimension of its image. Branches are independent, so $"tr"(A P)=0$, while $"tr"(P)=3192(b-1)$. Thus $"tr"(Q)=152(b-1)/5$, nonintegral for all six choices of $b$.])
#sub([从非零行提取特征向量],[An eigenvector on the nonzero rows])
#b([由 $J A=57J$ 得 $J D=0$。展开交换子可得],[We have $J D=0$ since $J A=57J$. Expanding the commutator gives])
$ A D+D A=A^2 P-P A^2=-D. $
#b([令 $M=A D-7D$。若 $M=0$，则 $A D=7D$。转置利用反对称性得 $D A=7D$，从而 $15D=0$，矛盾。再由 $A^2 D=56D-A D$ 得 $A M=-8M$。若 $D$ 的某行是零行，$D A$ 的同一行也是零行，上式使 $A D$ 和 $M$ 的该行同样为零。],[Set $M=A D-7D$. If it vanished, then $A D=7D$ and transposition would give $D A=7D$, forcing $15D=0$. Also $A^2 D=56D-A D$ gives $A M=-8M$. Every zero row of $D$ vanishes in $D A$, hence in $A D$ by the displayed identity, and therefore in $M$.])
#b([选 $M$ 的非零列 $v$，取 $abs(v_x)$ 最大的点 $x$。设其邻点中恰有 $t$ 个满足 $v_z!=0$。则],[Take a nonzero column $v$ of $M$ and maximize $abs(v_x)$. If exactly $t$ neighbors of $x$ have nonzero value, then])
$ 8 abs(v_x)=abs(sum_(z in N(x)) v_z) <= t abs(v_x). $
#boxy[#b([于是 $t>=8$。这些邻点和 $x$ 都在非零行上。每个异支只含 $x$ 的一个匹配点，本支没有其邻点。因此它们落在至少九个不同的分支中。],[Hence $t>=8$. These neighbors and $x$ lie on nonzero rows. Each other branch has only one mate of $x$, and its own branch has none. They occupy at least nine different branches.])]
#pagebreak()
#top([3],[每个孤立分支都需要一个负值点],[One negative vertex per isolated branch])
#b([固定任意 $a in S$，记它在失配图中的邻集为 $T$，度为 $g=abs(T)$。由第 1 节，可以在 $B_a$ 中选点 $y$，使 $f(x)=D_(x y)$ 不是零函数。它只在 $T$ 所对应的分支上可能非零，在每支上正、负值点各至多 $d-1$ 个，且整列之和为零。],[Fix any $a in S$, let $T$ be its neighbors in the mismatch graph and put $g=abs(T)$. Section 1 gives a point $y in B_a$ with a nonzero column $f(x)=D_(x y)$. Its support lies in branches indexed by $T$. It has at most $d-1$ entries of each sign on each branch, and its sum is zero.])
#sub([从一个正值点出发],[Start at one positive vertex])
#b([取 $z in B_c$ 满足 $f(z)>0$，其中 $c in T$。对每个 $i in N(r) without S$，取 $z$ 在 $B_i$ 中的唯一匹配点 $x_i$。由于 $i$ 是孤立分支，$x_i$ 对应于 $D$ 的零行。由第 2 节，该行在 $A D$ 中也为零。于是],[Pick $z in B_c$ with $f(z)>0$ and $c in T$. For each $i in N(r) without S$, let $x_i$ be the unique mate of $z$ in $B_i$. Isolation of $i$ says that $x_i$ indexes a zero row of $D$. By Section 2 that row also vanishes in $A D$. Thus])
$ sum_(w in N(x_i)) f(w)=(A D)_(x_i y)=0. $
#b([邻点 $z$ 贡献正值，所以 $x_i$ 必有邻点 $w_i$ 满足 $f(w_i)<0$。点 $w_i$ 所在分支属于 $T$，且不能是 $c$，因为 $x_i$ 在 $B_c$ 中的唯一邻点就是 $z$。],[The positive contribution of $z$ forces a neighbor $w_i$ of $x_i$ with $f(w_i)<0$. This vertex is in a branch of $T$ other than $c$, since the only neighbor of $x_i$ in $B_c$ is $z$.])
#sub([为什么负值点不能重复],[Why the negative vertices are distinct])
#b([若 $i!=j$ 却有 $w_i=w_j$，则 $z$ 与 $w_i$ 是不同的顶点，却有两个不同的公共邻点 $x_i,x_j$。这与摩尔图的局部条件矛盾。因此 $i mapsto w_i$ 是单射。],[If $i!=j$ gave $w_i=w_j$, the distinct vertices $z,w_i$ would have two different common neighbors $x_i,x_j$. This contradicts the local conditions, so $i mapsto w_i$ is injective.])
#boxy[#b([左侧有 $57-s$ 个孤立分支。右侧只有 $g-1$ 个可用分支，每支至多提供 $d-1$ 个负值点。故对每个 $a in S$ 均有],[There are $57-s$ isolated branches and only $g-1$ available branches with at most $d-1$ negative vertices each. For every $a in S$ this gives])
$ 57-s <= (g-1)(d-1). $]
#b([例如 $d=2$ 时，若有 12 个孤立分支，每个非孤立分支至少有 13 个失配邻支。],[For instance, if $d=2$ and twelve branches are isolated, every other branch must fail with at least thirteen partners.])
#pagebreak()
#top([4],[从局部不等式到总对数],[From local degrees to the pair count])
#b([因为 $g<=s-1$，由第 3 节得 $57-s<=(s-2)(d-1)$，即 $55<=(s-2)d$。若 $s<=b+1$，右端至多是 $56-d<=54$。故 $s>=b+2$。结合第 2 节，令 $L=max(9,b+2)$。],[Since $g<=s-1$, Section 3 gives $57-s<=(s-2)(d-1)$, or $55<=(s-2)d$. If $s<=b+1$, the right side is at most $56-d<=54$. Hence $s>=b+2$. Together with Section 2 this gives the lower bound $L=max(9,b+2)$ on $s$.])
#b([记最小正度为 $m$。每条边计入两个端点的度，故],[Let $m$ be the minimum positive degree. Each edge contributes twice, so])
$ 2 e = sum_(a in S) g_a >= s m >= m max(L,57-(m-1)(d-1)). $
#sub([有限算术核对],[Finite arithmetic])
#b([固定 $m$，还要满足 $s>=m+1$。令 $u_m=max(L,m+1,57-(m-1)(d-1))$。一般情形只需保留 $u_m<=57$ 的项。有孤立点时只保留 $u_m<=56$ 的项，尤其排除了 $m=1$。下表列出使 $m u_m$ 最小的参数。],[For fixed $m$ we also need $s>=m+1$. Set $u_m=max(L,m+1,57-(m-1)(d-1))$. Retain only terms with $u_m<=57$ in general, or $u_m<=56$ when an isolated branch exists. The latter excludes $m=1$. The table gives minimizers of $m u_m$.])
#tab((1fr,1fr,1.6fr,1.3fr,1.65fr,1.3fr),[$b$],[$L$],[$(u_m,m)$],[$m u_m$],[$(u_m,m)$#linebreak()$s<57$],[$m u_m$#linebreak()$s<57$],[2],[9],[(9, 3)],[27],[(9, 3)],[27],[4],[9],[(9, 5)],[45],[(9, 5)],[45],[7],[9],[(57, 1)],[57],[(9, 8)],[72],[8],[10],[(57, 1)],[57],[(10, 9)],[90],[14],[16],[(57, 1)],[57],[(54, 2)],[108],[28],[30],[(57, 1)],[57],[(56, 2)],[112])
#b([只需代入 $m=1,dots,12$。更大的 $m$ 给出 $s m>=9 dot 13=117$。每个最小乘积除以二再向上取整即得首页下界。],[It suffices to substitute $m=1,dots,12$. Larger $m$ give $s m>=9 dot 13=117$. Divide each minimum product by two and round up to obtain the first-page bounds.])
#note(b([奇数乘积只是对度数和的下界。表中的参数无须来自可实现的正则图。],[Odd products only bound the degree sum. The listed parameters need not describe realizable regular graphs.]))
#pagebreak()
#top([5],[证明范围与独立复算],[Verification and independent checks])
#b([Lean 4.19.0 从有限图和根处分块的定义出发。程序任取顶点编号，只在前一个编号更小时计数。反对称性保证每条失配边两种方向同时成立，故有向计数恰为无向计数的两倍。],[Lean 4.19.0 starts from the finite graph and a rooted refinement. An arbitrary numbering selects the orientation with smaller first index. Skew-symmetry ensures both orientations fail together, so the directed count is twice the unordered count.])
#tab((1fr,1.3fr),[#b([证明内容],[Statement])],[Lean · Split],[#b([失配判据与符号],[Failures and signs])],[#code("pair_criterion, sign_bound")],[#b([负特征向量与支数],[Eigenvector and support])],[#code("witness_vector, nine")],[#b([逐支不等式与计数],[Local bound and counting])],[#code("degree_rule, double_count")],[#b([一般与有孤立点情形],[Both bounds])],[#code("rooted_bound, anchored_bound")])
#sub([在 7 度图上检验方法],[A degree-seven test])
#b([独立程序对 57 度只检查第 4 节的整数约束。另在霍夫曼–辛格尔顿图上，遍历 50 个根和每根 7 个基准分支。将基准分支的 6 个点等分，再沿匹配复制。对每种分法检查符号上界、$-3$ 特征向量和 $7-s<=(g-1)(d-1)$。],[For degree 57 the independent program checks only the integer constraints of Section 4. In the Hoffman–Singleton graph it takes all 50 roots, each of seven base branches, and all equal partitions of the six base vertices with $b=2,3$, transported directly. It checks the sign bound, a $-3$ eigenvector and $7-s<=(g-1)(d-1)$.])
#tab((1fr,1fr,1.4fr,1fr,1fr),[$b$],[$d$],[#b([分法数],[Cases])],[$s$],[$e$],[2],[3],[3,500],[6],[9],[3],[2],[5,250],[6],[8])
#b([这些是基准分支生成的实例。计数没有覆盖各支独立分块的情形。],[These counts cover transported partitions only. Independently chosen partitions on all branches were not enumerated.])
#sub([相关工作],[Context])
#block({
  set text(size:11.6pt)
  set par(justify:false,leading:0.6em)
  b([相容分块的经典商图方法见 Godsil 和 Coutinho 等。#prior("59") 给出了迹矛盾及与已有结果的关系。这里计数的是破坏分块的匹配。],[For the classical quotient method see Godsil and Coutinho et al. #prior("59") gives the trace contradiction and discusses related results. Here we count matchings violating the partition.])
  [

C. D. Godsil. #link("https://doi.org/10.2969/aspm/02410137")[Covers of Complete Graphs] (1996), §4, pp. 149–150.

  G. Coutinho, C. Godsil, M. Shirazi & H. Zhan. #link("https://arxiv.org/abs/1504.00085")[Equiangular Lines and Covers of the Complete Graph], §3.]
})
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
