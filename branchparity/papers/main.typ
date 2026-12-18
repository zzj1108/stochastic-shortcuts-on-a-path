#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([57 度摩尔图不存在相容的非平凡分支分块],[No nontrivial compatible branch partitions in a degree-57 Moore graph])
  set document(title:if zh {"57 度摩尔图不存在相容的非平凡分支分块"} else {"No nontrivial compatible branch partitions in a degree-57 Moore graph"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 59 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 59]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([假设存在 57 度直径二摩尔图，固定任意根。能否把第二层每个分支再作非平凡分块，使每个分支间匹配都把整块映到整块？本文用有理矩阵的迹给出否定答案。经典距离正则覆盖的重数条件也可推出这一障碍。本文的工作是从图的局部条件出发，在 Lean 中核验等分块的完整排除过程。],[Suppose a diameter-two Moore graph of degree 57 exists. Fix any root. Can its second-layer branches be partitioned nontrivially so that every matching carries whole blocks to whole blocks? A rational trace calculation rules this out. Classical multiplicity conditions for distance-regular covers also imply the obstruction. Here we formalize the uniform case in Lean from the local graph conditions.])
#sub([设定与主定理],[Setting and main theorem])
#b([设 $G$ 为有限简单无向图，每点有 57 个邻点，相邻点无公共邻点，不相邻的异点恰有一个公共邻点。取根 $r$，对每个 $a in N(r)$，记],[Let $G$ be a finite simple undirected graph of degree 57. Adjacent vertices have no common neighbor and distinct nonneighbors have exactly one. Fix $r$ and for each $a in N(r)$ write])
$ B_a=N(a) without {r}. $
#b([由 #prior("51")，第二层分成 57 个独立集 $B_a$，每支 56 个点，每对异支之间的边构成完美匹配。每支分成 $b$ 块，每块 $d$ 个点，$b d=56$。若每个匹配都保持“同块”关系，称分块相容。],[By #prior("51"), the second layer consists of 57 independent branches $B_a$ of size 56, with a perfect matching between every two. Split each branch into $b$ blocks of size $d$, with $b d=56$. Call the partitions compatible if every matching preserves the same-block relation in both directions.])
#boxy[#b([定理　若 $1<b<56$，相容分块不存在。具体地，必有同一匹配中的两条边，在一侧的端点同块，在另一侧的端点异块。],[Theorem　For $1<b<56$ no compatible partitions exist. Two edges of some matching have their endpoints together in one block on one side and in different blocks on the other.])]
#sub([相容性检验],[Testing compatibility])
#b([只需先选一个基准分支上的分块。若能相容地延拓，基准分支到其余各支的直接匹配就唯一决定其余分块。真正的约束是，这样得到的任意两个分块在它们之间的直接匹配下仍须对应。],[Start with a partition of a single base branch. In any compatible extension, the direct matchings from that branch uniquely determine the partitions on all the others. The constraint is that each matching between two of these remaining branches must also carry one induced partition to the other.])
#note(b([一整块和全部单点两种分法都相容。第 4 节的书面推论把结论推广到未预设块大小的分法。],[A single block and singleton blocks are compatible. The written corollary in Section 4 removes the equal-size assumption.]))
#pagebreak()
#set text(size:b(14.6pt,14.5pt))
#set par(leading:b(1.05em,0.91em))
#top([1],[把分块写成矩阵],[Encoding a partition by a matrix])
#b([记 $A$ 为全图的邻接矩阵，$J$ 为全一矩阵。对第二层的 $x$，记 $B(x)$ 和 $C(x)$ 分别为它所在的分支和块。对其余顶点，这两个集合均置空。定义有理矩阵],[Let $A$ be the adjacency matrix of the entire graph and $J$ the all-ones matrix. For each second-layer vertex $x$, let $B(x)$ be its branch and $C(x)$ its block. Both sets are empty at all other vertices. Define the rational matrix])
$ P_(x y) = b [y in C(x)] - [y in B(x)], $
#b([方括号为指示函数。矩阵 $P$ 对称，每个非零行的和是 $b d-56=0$，故 $J P=0$。对第二层的 $x$，同块各行相等，同支各行之和为零。因此],[where brackets denote indicators. This matrix is symmetric. Its nonzero rows sum to $b d-56=0$, so $J P=0$. For a second-layer vertex $x$, the rows in its block agree, and all rows in its branch sum to zero. Hence])
$ (P^2)_(x y) = b sum_(z in C(x)) P_(z y) - sum_(z in B(x)) P_(z y) = 56 P_(x y). $
#b([第一层与根对应的行全零。对角线上共有 $57 dot 56=3192$ 个 $b-1$。因同一分支内没有边，$A$ 和 $P$ 的非零位置互不相交。],[Rows at the root and its neighbors vanish. Exactly $57 dot 56=3192$ diagonal entries equal $b-1$. Since each branch is independent, $A$ and $P$ have disjoint supports.])
#boxy[$ "tr"(P)=3192(b-1), quad "tr"(A P)=0. $]
#b([矩阵 $P/56$ 的作用也可用均值解释。把向量 $f$ 看成顶点上的函数，在每个第二层顶点 $x$ 处，],[The matrix $P/56$ has an interpretation in terms of averages. Regard a vector $f$ as a function on vertices. At a second-layer vertex $x$,])
$ (P f)(x)/56 = 1/d sum_(y in C(x)) f(y) - 1/56 sum_(y in B(x)) f(y). $
#b([因此它在每支上投影到块内常值且整支和为零的函数空间。该空间每支有 $b-1$ 个自由度。],[Thus on each branch it projects onto the functions that are constant on blocks and sum to zero on the branch. This gives $b-1$ degrees of freedom per branch.])
#sub([相容性推出交换性],[Compatibility forces commutation])
#b([若 $x,y$ 属于不同分支，设 $v$ 为 $x$ 在 $B(y)$ 中的匹配点，$u$ 为 $y$ 在 $B(x)$ 中的匹配点。则 $(A P)_(x y)=P_(v y)$，$(P A)_(x y)=P_(x u)$。相容性恰使这两个值相等。],[For $x,y$ in different branches let $v$ match $x$ in $B(y)$ and let $u$ match $y$ in $B(x)$. Then $(A P)_(x y)=P_(v y)$ and $(P A)_(x y)=P_(x u)$. Compatibility equates these two entries.])

#b([同支时两项都为零。根和第一层的顶点对任何分支都只会看到整支或空集，所以其邻点求和也为零。由对称性，所有位置都满足 $A P=P A$。],[For a single branch both entries vanish. A vertex outside the second layer sees either a full branch or none of it, so the neighbor sum vanishes as well. By symmetry this covers both boundary positions and proves $A P=P A$.])
#pagebreak()
#top([2],[整数迹与六种候选分块],[Integral traces and the six candidates])
#b([现反设分块相容。由局部条件，$A^2+A=56I+J$。前页给出 $P^2=56P$、$J P=0$ 及 $A P=P A$。按 #prior("58") 的迹判据，令],[Assume compatibility. The local conditions give $A^2+A=56I+J$. Section 1 gives $P^2=56P$, $J P=0$ and $A P=P A$. Following the trace test in #prior("58"), set])
$ X=(A+8I)P. $
#b([利用交换性展开平方，再用 $A^2 P=56P-A P$ 消去二次项，得到],[Expand the square using commutation and substitute $A^2 P=56P-A P$ to obtain])
$ X^2=56(A^2+16A+64I)P=840 X. $
#b([因此 $X/840$ 是幂等矩阵。它在像上为恒等映射，在核上为零，这两个空间直和为全空间。它的迹就是像的维数 $n$，必为整数。],[Thus $X/840$ is idempotent. It acts as the identity on its image and as zero on its kernel, and these spaces form a direct sum of the whole space. Its trace is the integer dimension $n$ of its image.])
#boxy[$ n=("tr"(A P)+8 "tr"(P))/840 = 152(b-1)/5. $]
#b([由 $5$ 与 $152$ 互素，必须有 $b equiv 1 space ("mod" 5)$。但 $56$ 的所有非平凡真因数都违反这一条件。],[Since $5$ and $152$ are coprime, $b equiv 1 space ("mod" 5)$ is necessary. Every proper divisor of $56$ larger than one violates this condition.])
#tab((1.3fr,1fr,1fr,1fr,1fr,1fr,1fr),[$b$],[2],[4],[7],[8],[14],[28],[$d$],[28],[14],[8],[7],[4],[2],[$b mod 5$],[2],[4],[2],[3],[4],[3],[$n$],[$152/5$],[$456/5$],[$912/5$],[$1064/5$],[$1976/5$],[$4104/5$])
#sub([这个整数的含义],[What the integer counts])
#b([在 $P$ 的像上，$J$ 为零，$A$ 保持该空间，且 $(A-7I)(A+8I)=0$。于是 $X/840$ 在这个空间上等于 $(A+8I)/15$，恰好投影到其 $7$ 特征空间。它在 $P$ 的核上为零，故 $n$ 就是 $7$ 在 $P$ 的像上的重数。],[On the image of $P$, the matrix $J$ vanishes, $A$ preserves the space, and $(A-7I)(A+8I)=0$. Thus on this space $X/840$ equals $(A+8I)/15$, the projection onto its $7$-eigenspace. It vanishes on the kernel of $P$, so $n$ is the multiplicity of $7$ on the image of $P$.])

#b([这个矛盾只排除了相容分块。它不能排除 57 度摩尔图本身。],[The contradiction excludes the compatible partitions. It leaves the existence of the graph itself undecided.])
#pagebreak()
#set text(size:b(14.2pt,14pt))
#set par(leading:b(0.93em,0.78em))
#top([3],[经典覆盖理论给出的另一条证明],[A second proof via classical cover theory])
#b([本节是经典商图方法的直接应用。Godsil 在第 4 节指出，细分各纤维的任意均衡划分都可用于取商，并在第 150 页用重数非整数排除 $K_7$ 的两种群轨道商。],[This written proof directly applies a classical method. Godsil (§4) allows any equitable partition refining the fibers. On p. 150 he rules out two orbit quotients over $K_7$ by nonintegral multiplicities.])

#b([只保留第二层，把每个块缩为一个点，同一对块之间只记一次邻接。同块顶点在任一目标块中的邻点数同为零或同为一，因此划分均衡，商图在每对分支之间仍为完美匹配。因此它是完全图 $K_57$ 的 $b$ 重覆盖，每个纤维内有 $b$ 个点。],[Restrict to the second layer and collapse each block to one vertex, recording adjacency once per pair of blocks. Compatibility means vertices in a given block have the same number of neighbors in any target block, zero or one. Thus the partition is equitable and the matchings descend. The quotient is a $b$-fold cover of $K_57$ with $b$ vertices in each fiber.])
#sub([从路线表算公共邻点],[Counting common neighbors by the route table])
#b([取异支的两个块 $U,W$，固定 $x in U$。由 #prior("51") 的路线表，从 $x$ 到 $W$ 的 $d$ 个点有 $d$ 个互异的路线编号。若两块相邻，其中一条是直接路线。其余每个编号对应一个第三分支中的公共邻块。],[Fix blocks $U,W$ in different branches and $x in U$. By the route table of #prior("51"), the $d$ points of $W$ give $d$ distinct route indices from $x$. If the blocks are adjacent one index is direct. Each remaining index yields a common neighbor block in a third branch.])

#b([反过来，每个公共邻块都给出一条这样的两步路线，因为匹配将整块映到整块。故相邻块有 $d-1$ 个公共邻块，不相邻的异支块有 $d$ 个。],[Conversely, every common neighbor block yields such a two-step route from $x$, since matchings carry blocks onto blocks. Adjacent blocks have $d-1$ common neighbors. Nonadjacent blocks in distinct fibers have $d$.])

#b([同纤维异点无公共邻点，且一方的每个邻点距另一方两步，故距离为三。相对固定点，第一层每点有 $56-d$ 个邻点在第二层。第二层每点有 $d$ 个邻点在第一层，恰有一个在第三层，即它在起始纤维的匹配点。故交数组为],[Distinct vertices in the same fiber have no common neighbor. Each neighbor of one is at distance two from the other, so their distance is three. Relative to a base vertex, each first-layer vertex has $56-d$ neighbors at distance two. Each second-layer vertex has $d$ neighbors at distance one and just one at distance three, its mate in the base fiber. The intersection array is])
$ {56,56-d,1 space ; space 1,d,56}. $
#b([这是参数 $(57,b,d)$ 的距离正则对跖覆盖（DRACKN）。由 Coutinho 等人定理 3.1(b)，因 $57-b d-2=-1$，两个附加特征值为 $7,-8$。其中 $-8$ 的重数必须是整数。],[This is a distance-regular antipodal cover (DRACKN) with parameters $(57,b,d)$. Since $57-b d-2=-1$, its two additional eigenvalues are $7,-8$. By Theorem 3.1(b) of Coutinho et al., the multiplicity of $-8$ must be integral.])
#boxy[$ m_(-8) = (57 (b-1) dot 7)/(7-(-8)) = 133(b-1)/5. $]
#b([这再次得到 $b equiv 1 space ("mod" 5)$，与上表矛盾。],[This again forces $b equiv 1 space ("mod" 5)$, contrary to the table.])
#pagebreak()
#set text(size:b(14.1pt,13.7pt))
#set par(leading:b(0.91em,0.8em))
#top([4],[本原性、核验与已有工作],[Primitivity, verification and prior work])
#sub([书面推论　闭游走诱导的置换群是本原群],[Written corollary　Closed walks act primitively])
#b([固定分支 $B$。沿分支间的闭游走依次复合匹配，得到作用在 $B$ 上的置换群。该群传递。任取 $x,y in B$，在另一分支取 $y$ 的匹配点 $z$。沿直接或经第三支的路线把 $x$ 送到 $z$，再沿直接匹配返回 $y$。],[Fix a branch $B$. Compose matchings along closed walks of branches based at $B$ to form a permutation group. It acts transitively. Given $x,y in B$, let $z$ match $y$ in another branch. Send $x$ to $z$ directly or through a third branch, then return by the direct matching to $y$.])

#b([若该群保持某个非平凡分块，传递性迫使各块等大。沿任意两条路线送往同一分支的分块相同，因为一去一回形成闭游走。因此所有分支都得到相容分块，矛盾。反之，任何相容分块必被所有闭游走保持。],[If the group preserved a nontrivial partition, transitivity would force equal block sizes. Transport to another branch is independent of the route, since one route followed by the reverse of another is closed. This gives compatible partitions, a contradiction. Conversely, any compatible partition is preserved by all closed walks.])
#sub([核验边界],[Scope of verification])
#b([Lean 从图的局部条件证明 #code[Split.rooted_obstruction]，包括匹配、交换性与迹矛盾。覆盖证明与群论推论为书面证明。独立程序复算六组矩阵和重数，并在 7 度霍夫曼–辛格尔顿图上遍历 350 种根及基准分支组合，每种组合枚举 10 个二分块和 15 个三分块，按第 1 页的规则检查。8,750 个基准分块均不能相容延拓。],[Lean derives #code[Split.rooted_obstruction] from the local graph hypotheses, including the matchings, commutation and trace contradiction. The cover argument and group corollary are written proofs. Independent code checks six matrices and their multiplicities. On the degree-seven Hoffman–Singleton graph it tests 10 bipartitions and 15 tripartitions for each of 350 choices of root and base branch by the procedure on page 1. None of the 8,750 partitions extends compatibly.])
#sub([文献与关系],[Prior work])
#b([Hughes 的预印本推论 25 已排除 $28+28$ 分块，定理 21 和推论 23 讨论正则群商。这里用迹判据统一处理六种块数，不要求商群正则作用。],[Hughes already excludes the $28+28$ split in Corollary 25. His Theorem 21 and Corollary 23 treat regular group quotients. The trace test handles all six block counts without requiring a regular action.])
#block({
  set text(size:12pt)
  set par(justify:false,leading:.65em)
  [C. D. Godsil (1996). #link("https://doi.org/10.2969/aspm/02410137")[Covers of Complete Graphs]. §4, pp. 149–150.

  G. Coutinho, C. Godsil, M. Shirazi & H. Zhan. #link("https://arxiv.org/abs/1504.00085")[Equiangular Lines and Covers of the Complete Graph]. §3, Thm. 3.1(b).

  T. B. Hughes. #link("https://doi.org/10.5281/zenodo.25367339")[Structural, Spectral, Imprimitivity, and Automorphism Obstructions for a Moore Graph of Degree 57]. #link("https://mathdiscoveries.org/results/moore-graph-57")[Math Discoveries], 5 Dec 2026, v6 listed 17 Dec 2026. Unrefereed preprint.]
})
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
