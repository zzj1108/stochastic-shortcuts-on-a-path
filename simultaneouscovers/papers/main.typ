#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([从正交阵与十五个覆盖构造 57 度摩尔图的充要条件],[A criterion for building a degree-57 Moore graph from an orthogonal array and fifteen covers])
  set document(title:if zh {"从正交阵与十五个覆盖构造 57 度摩尔图的充要条件"} else {"A criterion for building a degree-57 Moore graph from an orthogonal array and fifteen covers"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 66 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 66]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15.0pt,14.9pt))
#set par(leading:b(1.1em,0.85em))
#sub([摘要],[Abstract])
#b([若把 15 个两两分离的霍夫曼–辛格尔顿子图从一张假设存在的 57 度摩尔图中删去，剩下的 2500 个顶点构成一张 42 正则图。我们给出逆向构造的充要条件，并确定这张剩余图的全部特征值及其重数。],[Removing fifteen mutually separated Hoffman–Singleton subgraphs from a hypothetical degree-57 Moore graph leaves a 42-regular graph on 2,500 vertices. We give a criterion for reversing this operation and determine all eigenvalues and multiplicities of the remaining graph.])
#sub([构造的输入],[Inputs to the construction])
#b([取一个正交阵 $"OA"(2500,15,50,2)$，即每两列的 2500 个有序符号对各出现一次。以各列的 50 个符号为顶点，分别指定霍夫曼–辛格尔顿图 $H_i$。各列的符号集互不相交。再以各行为顶点指定一张 42 正则图 $X$。所有图都是有限简单无向图。],[Take an $"OA"(2500,15,50,2)$, an array in which every pair of columns contains all 2,500 ordered symbol pairs once each. Put a Hoffman–Singleton graph $H_i$ on the fifty symbols of column $i$, using disjoint alphabets. Put a 42-regular graph $X$ on the rows. All graphs are finite, simple and undirected.])
#b([记 $p_i(x)$ 为行 $x$ 在第 $i$ 列的符号。从这些图的不交并出发，对每行 $x$ 和每列 $i$ 加边 $x p_i(x)$，得到图 $G$。],[Let $p_i(x)$ be the entry in row $x$ and column $i$. Start with the disjoint union of these graphs. For each row $x$ and column $i$ add the edge $x p_i(x)$ to obtain $G$.])
#boxy[#b([*重构定理。* $G$ 是 57 度直径二摩尔图，当且仅当 $X$ 无三角形和四边形，且每个 $p_i$ 都是从 $X$ 到 $H_i$ 的补图的覆盖映射。具体说，$x$ 的 42 个行邻点在该列恰好遍历与 $p_i(x)$ 相异且不相邻的 42 个符号。],[*Reconstruction theorem.* $G$ is a degree-57 Moore graph of diameter two if and only if $X$ has no triangles or 4-cycles and every $p_i$ is a covering map onto the complement of $H_i$. In each column the 42 neighbors of $x$ in $X$ must visit the 42 distinct nonneighbors of $p_i(x)$ other than itself, once each.])]
#b([霍夫曼–辛格尔顿图是唯一的 7 度直径二摩尔图（Hoffman 与 Singleton，1960）。Dalfó（2019，图 3、命题 4.2）给出嵌入后的分层参数及分离族的上界 15。我们考察达到上界时，如何从正交阵恢复整张图。],[The Hoffman–Singleton graph is the unique degree-seven Moore graph of diameter two (Hoffman and Singleton, 1960). Dalfó (2019, Figure 3 and Proposition 4.2) gives the layer counts and the bound of fifteen for separated copies. We study reconstruction from the array when the bound is attained.])
#note(b([两子图分离指它们无公共顶点，彼此之间也没有边。本文只研究含这类分离族的情形，不断言其存在，也不假设所有 57 度解都能这样构造。],[Separated subgraphs are vertex-disjoint with no edge between them. The result concerns this configuration only. It leaves open its existence and whether every degree-57 solution must have this form.]))
#pagebreak()
#top([1],[为什么局部检查已经充分],[Why the local tests suffice])
#b([将长度为一或二、两端相异的路径称为短路径。本文用每对异点间恰有一条短路径刻画摩尔图的路径条件。先给出与正交阵无关的引理。],[A short path has length one or two and distinct endpoints. The Moore path condition requires exactly one short path between each pair of distinct vertices. We start with a lemma independent of the array.])
#boxy[#b([设 $G$ 为 $k^2+1$ 点 $k$ 正则图，$R$ 为任意顶点子集。摩尔路径条件等价于以下两项同时成立。$G[R]$ 无三角形和四边形，且每个 $R$ 外的点都能在两步内到达其余各点。],[Let $G$ be $k$-regular of order $k^2+1$ and let $R$ be any subset of its vertices. The Moore path condition is equivalent to having no triangles or 4-cycles in $G[R]$ and reaching all other vertices within two steps from every vertex outside $R$.])]
#b([必要性直接成立。反过来，任一点发出的短路径条数都是 $k+k(k-1)=k^2$。从外点出发，因已覆盖全部 $k^2$ 个可能终点，每个终点恰好出现一次。所以经过外点的三角形或四边形均不可能存在，否则该点到某个顶点有两条短路径。内部也已排除这两类圈，所以任意异点间至多有一条短路径。再次计数即得唯一性。],[Necessity is immediate. Conversely, each vertex starts $k+k(k-1)=k^2$ short paths. From an outside vertex all $k^2$ possible endpoints occur, so each occurs once. A triangle or 4-cycle through that vertex would give two short paths to some endpoint. Neither cycle is allowed inside $R$ either. Thus there is at most one short path between distinct vertices anywhere, and counting again gives equality.])
#sub([一般参数与充分性],[General parameters and sufficiency])
#b([取整数 $r>=1$，令 $s=r^2+1$，$m=2r+1$，$d=r^2-r$，$k=s+r$。下文将重构定理推广至 $"OA"(s^2,m,s,2)$、每列一张满足摩尔路径条件的 $r$ 正则图及一张 $d$ 正则行图。把行集记作 $R$。每个符号与另一列配对可知它出现 $s$ 次。因此],[For an integer $r>=1$ put $s=r^2+1$, $m=2r+1$, $d=r^2-r$ and $k=s+r$. The same theorem holds for an $"OA"(s^2,m,s,2)$, $r$-regular symbol graphs satisfying the Moore path condition, and a $d$-regular graph on the rows $R$. Pairing with another column shows that each symbol occurs $s$ times. Hence])
$ |V(G)|=s^2+m s=k^2+1, quad d+m=r+s=k. $
#tab((1fr,1fr,1fr,1fr,1fr,1fr),[$r$],[$s$],[$m$],[$d$],[$k$],[$|V(G)|$],[1],[2],[3],[0],[3],[10],[2],[5],[5],[2],[7],[50],[7],[50],[15],[42],[57],[3250])
#b([同列符号间在列内两步可达。异列符号共现于一行。从行 $x$ 到第 $i$ 列的符号 $b$，若 $b$ 等于 $p_i(x)$ 或与之相邻，经该项就能到达。否则只要某个行邻点填有 $b$ 即可。这就验证了引理的外点条件。],[Symbols in one column are within two steps internally. Symbols in different columns share a row. From row $x$ we reach a symbol $b$ of column $i$ through $p_i(x)$ if equal or adjacent to it. Otherwise it suffices that some row neighbor carries $b$. This proves the outside condition of the lemma.])
#pagebreak()
#top([2],[覆盖、行距与反向提取],[Covers, distances and extraction])
#b([假设 $G$ 满足摩尔路径条件。显然行图 $X$ 无三角形和四边形。取行 $x$、列 $i$，令 $a=p_i(x)$。在该列中若 $b$ 与 $a$ 相异且不相邻，则 $x$ 与 $b$ 不相邻。二者唯一的公共邻点只能是一行，因 $x$ 在本列只邻接 $a$，其余列没有到 $b$ 的边。],[Suppose $G$ satisfies the Moore path condition. Clearly $X$ has no triangles or 4-cycles. Fix a row $x$ and column $i$, with $a=p_i(x)$. If $b$ in that column is distinct from and nonadjacent to $a$, then $x$ and $b$ are nonadjacent. Their unique common neighbor must be a row, since $x$ sees only $a$ in this column and no other column has an edge to $b$.])
#b([这样的 $b$ 恰有 $s-1-r=d$ 个，已用尽 $x$ 的全部行邻点。这就证明覆盖的必要性，也说明充分性中只需检查每个这样的 $b$ 都出现过。对于给定列，符号类 $p_i^(-1)(a)$ 与 $p_i^(-1)(b)$ 之间的边恰构成完美匹配。同类内或符号相邻的两类间都没有行边。],[There are $s-1-r=d$ such choices of $b$, accounting for all row neighbors of $x$. This proves necessity and explains why testing mere occurrence suffices. Between the two fibers $p_i^(-1)(a)$ and $p_i^(-1)(b)$ the edges form a perfect matching. There are no edges within one fiber or between fibers of adjacent symbols.])
#b([因此可在构造前筛选行对。仅保留所有列中符号均相异且不相邻的行对。若任一行剩下不足 $d$ 个候选邻点，或者任一对需要匹配的符号类之间不存在完美匹配，这组输入即无解。],[This gives a preliminary test. Retain only row pairs whose entries are distinct and nonadjacent in every column. Reject the input if any row has fewer than $d$ candidates or if any required pair of fibers admits no perfect matching.])
#sub([哪些行对在两步之外],[Which rows lie beyond two steps])
#boxy[#b([两行 $x,y$ 不同，则它们至多在一列相同。它们在一列相同，当且仅当 $X$ 中没有从 $x$ 到 $y$ 的短路径。],[Distinct rows $x,y$ agree in at most one column. They agree in one column exactly when there is no short path between them in $X$.])]
#b([第一句由正交性得到。第二句源于全图中的唯一短路径。若它经过符号，该符号就是共同项，否则路径在 $X$ 内。因此 57 度时，每行到其余 2499 行中恰好 $15 dot 49=735$ 行的距离大于二，另外 $42^2=1764$ 行都在两步以内。],[The first assertion follows from orthogonality. The unique short path in $G$ either passes through a common entry or lies in $X$, proving the second. At degree 57, exactly $15 dot 49=735$ of the other 2,499 rows lie beyond two steps, leaving $42^2=1764$ within two steps.])
#sub([从分离族提取输入],[Recovering the inputs])
#b([由 #prior("57")，14 个分离的霍夫曼–辛格尔顿子图唯一补成 15 个。固定一个成员，其 700 个既不属于也不邻接该成员的点恰被另 14 个成员占满。剩余 2500 点对每个成员各有一个邻点，诱导度数为 42。两列间每对符号的唯一公共邻点必为行，故得到所需正交阵，重构完整恢复原图。],[By #prior("57"), fourteen separated Hoffman–Singleton subgraphs extend uniquely to fifteen. Fixing one, the other fourteen occupy all 700 vertices outside it with no neighbor in it. The remaining 2,500 vertices have one neighbor in each member and induced degree 42. For symbols in distinct columns their unique common neighbor must be a row. This yields the array and recovers the original graph exactly.])
#pagebreak()
#set text(size:b(14.5pt,14.4pt))
#set par(leading:b(1.0em,0.78em))
#top([3],[行图的谱判据],[A spectral test for the row graph])
#b([回到 $r=7$ 的输入，保留全部十五个覆盖条件。此时可以把行图无三角形和四边形的条件，等价地换成以下邻接谱。],[Return to $r=7$ and retain all fifteen covering conditions. We can replace the exclusion of triangles and 4-cycles in the row graph by the following equivalent condition on its adjacency spectrum.])
#tab((1.45fr,1fr,1fr,1fr,1fr,1fr),b([特征值],[Eigenvalue]),[42],[7],[2],[$-3$],[$-8$],b([重数],[Multiplicity]),[1],[980],[315],[420],[784])
#sub([各列贡献的特征空间],[Eigenspaces from the columns])
#b([设构造成功。令 $A$ 为行图邻接矩阵，$B_i$ 为第 $i$ 列的符号图邻接矩阵。用 $E_i$ 表示该列的行与符号关联矩阵，每行恰有一个 1。以 $I,J$ 表示相应阶数的单位矩阵、全一矩阵。由正交性及覆盖条件，],[Suppose construction succeeds. Write $A$ for the row adjacency matrix, $B_i$ for the symbol adjacency matrix in column $i$, and $E_i$ for its row-symbol incidence matrix with one unit entry per row. With $I,J$ the identity and all-ones matrices of appropriate sizes, orthogonality and the covers give])
$ E_i^⊤ E_i=50 I, quad E_i^⊤ E_j=J " " (i!=j), quad A E_i=E_i(J-I-B_i). $
#b([于是各 $E_i$ 将实数零和向量空间单射为两两正交的 49 维子空间，都垂直于常向量。由 $B_i^2+B_i=6I+J$，在零和空间上 $B_i$ 只有特征值 2 和 $-3$。因总迹为零，除常向量上的 7 之外，这两者重数分别为 28 和 21。故 $A$ 在各列对应的子空间上分别贡献 28 个 $-3$ 和 21 个 2。],[Each $E_i$ embeds the real zero-sum space into a 49-dimensional subspace. These subspaces are mutually orthogonal and orthogonal to constants. Since $B_i^2+B_i=6I+J$, the only eigenvalues on the zero-sum space are 2 and $-3$. Trace zero and the constant eigenvalue 7 give multiplicities 28 and 21. Thus each column contributes 28 copies of $-3$ and 21 copies of 2 to $A$.])
#sub([剩余维数与逆命题],[The remaining dimensions and converse])
#b([对不同的行，$A^2+A$ 记录行内短路径数，$sum_i E_i E_i^⊤$ 记录相同项数。由第 2 节两者之和为 1，对角线上则为 $42+15=57$，故],[Off the diagonal, $A^2+A$ counts short row paths and $sum_i E_i E_i^⊤$ counts agreements. Their sum is 1 by Section 2, and $42+15=57$ on the diagonal. Hence])
$ A^2+A=56I+J-sum_(i=1)^15 E_i E_i^⊤. $
#b([除去常向量及上述空间，正交补维数为 $2500-1-15 dot 49=1764$。该空间在对称矩阵 $A$ 下不变，且 $A^2+A=56I$。故余下的特征值是 7 和 $-8$。其和由总迹为零得 $-42+3 dot 420-2 dot 315=588$，解得表中重数。],[The orthogonal complement of the constants and those subspaces has dimension $2500-1-15 dot 49=1764$. It is invariant under the symmetric matrix $A$, with $A^2+A=56I$. Thus the remaining eigenvalues are 7 and $-8$. Their sum is $-42+3 dot 420-2 dot 315=588$ by trace zero, giving the displayed multiplicities.])
#b([反之，由表算出 $"tr"(A^3)=0$，故无三角形。又有 $"tr"(A^4)=8715000=2500 dot 42 dot 83$。每点出发的四步闭游走中，第二步回到起点的有 $42^2$ 条，第二步未回到起点而第三步退回第一步所到顶点的有 $42 dot 41$ 条。总数已经用尽，故没有四边形。],[Conversely the table gives $"tr"(A^3)=0$, excluding triangles, and $"tr"(A^4)=8715000=2500 dot 42 dot 83$. At each vertex, $42^2$ closed four-step walks return after two steps. Another $42 dot 41$ do not, but retrace the second edge at step three. These exhaust the count, leaving no 4-cycles.])
#pagebreak()
#set text(size:b(14.5pt,14.2pt))
#set par(leading:b(1.03em,0.83em))
#top([4],[算例、证明范围与文献],[Example, proof scope and references])
#sub([一个可穷举的逆问题],[A reconstruction problem small enough to exhaust])
#b([取 $r=2$，固定模 5 的行 $(u,v)$ 和列 $i$，填入 $p_i(u,v)=v+i u$。指定不同两列的符号后，由两式相减即可唯一解出 $u,v$。每列在五个固定符号上可选 $4! / 2=12$ 种无向五边形。哪几种组合能补成 7 度摩尔图？],[For $r=2$, use rows $(u,v)$ and columns $i$ modulo five with $p_i(u,v)=v+i u$. Two prescribed entries in distinct columns determine $u,v$ by subtraction. On five fixed symbols each column admits $4! / 2=12$ undirected pentagons. Which choices extend to a degree-seven Moore graph?])
#b([不同 $u$ 的两行一定同列相遇，故行边只能在固定 $u$ 内。此时每列只容许其五边形的补图平移后给出的边。行图度数为 2，所以五列容许的边集必须完全相同。取 $u=0$ 得五列的五边形一致，取 $u=1$ 得此五边形在平移 1 下不变。故只能统一用差值 $±1$ 或统一用 $±2$。这两种选择都可行，行图在固定 $u$ 内取另一种差值即可。],[Rows with different $u$ agree somewhere. For fixed $u$, each column allows only a translate of the complement of its pentagon. Degree two forces all five allowed edge sets to coincide. Taking $u=0$ makes the column pentagons identical. Taking $u=1$ makes this pentagon translation-invariant. Its differences must be either $±1$ or $±2$. Both choices work, using the other difference on each fixed-$u$ row set.])
#boxy[#b([独立程序穷举 $12^5=248832$ 组带标号的列图。只有两组保留了必需的 25 条行边，均通过全部 1225 对顶点的短路径检查。这个计数只针对固定的正交阵，保留了各列的符号标号。此为经典五边形与五角星构造的逆向检验（Hafner，2004，定义 1）。],[An independent program tests $12^5=248832$ labelled inputs. Only two retain the required 25 row edges. Both pass the short-path test on all 1,225 vertex pairs. The count uses fixed labels and a single array. This reverses the classical pentagon–pentagram construction (Hafner, 2004, Definition 1).])]
#sub([Lean 4.19.0],[Lean 4.19.0])
#b([#code[ArrayMain.lean] 在 #code[Shortcuts.Horizon.Embedded] 中以图及其分区记录输入。#code[partial_test] 验证引理。#code[ArrayData.hits_iff] 与 #code[ArrayData.cover_iff] 验证两个版本的重构定理，#code[ArrayData.agreement] 验证行距，#code[array_from_pack57] 从 14 个分离子图提取输入。谱论和小例子的分类为书面证明。57 度程序只核对谱的算术。],[In #code[Shortcuts.Horizon.Embedded], #code[ArrayMain.lean] records inputs as a graph with a partition. #code[partial_test] proves the lemma. #code[ArrayData.hits_iff] and #code[ArrayData.cover_iff] verify both reconstruction criteria, #code[ArrayData.agreement] the distance test, and #code[array_from_pack57] the extraction from fourteen separated copies. The spectrum and the small classification are proved in prose. At degree 57 the program checks spectral arithmetic only.])
#block({
 set text(size:11.4pt)
 set par(justify:false,leading:0.55em)
 [A. J. Hoffman & R. R. Singleton (1960). #link("https://people.orie.cornell.edu/dpw/orie6334/HoffmanS60.pdf")[On Moore graphs with diameters 2 and 3]. _IBM Journal of Research and Development_ 4, 497–504.

 P. R. Hafner (2004). #link("https://www.combinatorics.org/ojs/index.php/eljc/article/view/v11i1r77")[On the graphs of Hoffman-Singleton and Higman-Sims]. _Electronic Journal of Combinatorics_ 11, R77.

 C. Dalfó (2019). #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph]. _Linear Algebra and its Applications_ 569, 1–14.]
})
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
