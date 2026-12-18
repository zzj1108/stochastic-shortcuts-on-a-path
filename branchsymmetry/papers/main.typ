#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([57 度摩尔图的不变子空间与迹整除条件],[Invariant subspaces and trace divisibility in degree-57 Moore graphs])
  set document(title:if zh {"57 度摩尔图的不变子空间与迹整除条件"} else {"Invariant subspaces and trace divisibility in degree-57 Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 58 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 58]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #set text(size:b(15.6pt,15.3pt))
  #set par(leading:b(1.19em,0.99em))
  #sub([摘要],[Abstract])
#b([如果一张 57 度、直径二的摩尔图能按各类邻点数划分成若干独立集，类数只能为 $10,25,40,dots,3250$。这里要求同类顶点在每一类中有同样多的邻点，各类的顶点数可以不同。我们用两个有理投影证明这个限制，并求出十个等大类时唯一可能的商矩阵。],[Suppose a degree-57 Moore graph of diameter two admits a partition into independent cells such that vertices in the same cell have identical neighbor counts in every cell. The number of cells must be $10,25,40,dots,3250$. The sizes may differ. We prove the restriction using two rational projections and determine the only possible quotient up to relabeling for ten equal cells.])
#sub([从二步游走到投影],[From two-step walks to projections])
#b([设 $G$ 是这样的摩尔图，$A$ 为邻接矩阵，$J$ 为全一矩阵。图是简单无向的，每个顶点恰有 57 个邻点。图有 $3250=1+57+57 dot 56$ 个顶点。从任一顶点出发，一步及不折返的两步路线恰好覆盖每个其他顶点一次。另有 57 条折返路线，故],[Let $A$ be the adjacency matrix of such a Moore graph and $J$ the all-ones matrix. There are $3250=1+57+57 dot 56$ vertices. From each vertex the direct and nonreturning two-step routes cover every other vertex exactly once. Adding the 57 returns gives])
$ A^2+A=56I+J, quad x^2+x-56=(x-7)(x+8). $
#boxy[#b([*迹判据*　取非零有理数 $s$ 和有理矩阵 $P$，满足],[*Trace criterion.* For a nonzero rational $s$ and a rational matrix $P$ satisfying])
$ P^2=s P, quad J P=0, quad A P=P A, $
#b([则存在非负整数 $n,m$ 使],[there are nonnegative integers $n,m$ for which])
$ "tr"(P)=s(n+m), quad "tr"(A P)=s(7n-8m). $]
#b([矩阵 $P/s$ 是投影，其像空间在 $A$ 的作用下不变，每个向量的坐标和为零。判据无需假定 $P$ 对称。],[The image of the projection $P/s$ is invariant under $A$ and consists of vectors of coordinate sum zero. The criterion allows nonsymmetric $P$.])
#note(b([下面先证明迹判据，再把它用于类内平均矩阵的补投影。全文的 57 度结论均以该图存在为前提。谱方法的经典来源见文末文献 1。],[All degree-57 statements are conditional. Reference 1 gives the classical spectral argument for Moore graphs.]))
#pagebreak()
#set text(size:b(16.1pt,16.0pt))
#set par(leading:b(1.28em,1.12em))
#top([1],[在有理数域上分解迹],[Splitting the trace over the rationals])
#b([令 $T=A P$。把游走等式右乘 $P$，再用交换条件，得到],[Put $T=A P$. Multiply the walk identity on the right by $P$ and use commutation to obtain])
$ A T=56P-T, quad T P=P T=s T, quad T^2=s(56P-T). $
#b([令 $X=T+8P$，$Y=7P-T$。直接展开可得],[Define $X=T+8P$ and $Y=7P-T$. Direct expansion gives])
$ X^2=s(56P-T+16T+64P)=15s X, $
$ Y^2=s(49P-14T+56P-T)=15s Y. $
#b([同样可算出 $X Y=Y X=0$。因此 $X/(15s)$ 与 $Y/(15s)$ 是两个投影，其和为 $P/s$。由第一式可知 $A X=7X$，$A Y=-8Y$，从而分出了特征值 7 与 $-8$ 的两个子空间。],[The same products give $X Y=Y X=0$. Thus $X/(15s)$ and $Y/(15s)$ are projections summing to $P/s$. The identity for $A T$ gives $A X=7X$ and $A Y=-8Y$, so the images belong to the two indicated eigenspaces.])
#b([若取 $P$ 的像空间中的向量 $w$，则 $P w=s w$。当 $A w=7w$ 时，$X w=15s w$；当 $A w=-8w$ 时，$Y w=15s w$。故两个投影都取到了相应的整个特征子空间。],[For $w$ in the image of $P$ we have $P w=s w$. If $A w=7w$ there, then $X w=15s w$. If $A w=-8w$, then $Y w=15s w$. This identifies the full eigenspaces within the image.])
#sub([整数从何而来],[Why integers appear])
#b([任一幂等矩阵 $D$ 的像和核直和分解整个空间，因为每个向量 $v$ 都能写成 $D v+(v-D v)$，而 $D$ 在像上等于恒等，在核上为零。故投影的迹就是像的维数。记上述两个维数为 $n,m$，则],[An idempotent $D$ splits the space into its image and kernel. Indeed $v=D v+(v-D v)$, and $D$ acts as the identity on the image and as zero on the kernel. Its trace is therefore its image dimension. Writing $n,m$ for the two dimensions gives])
$ "tr"(T)+8 "tr"(P)=15s n, quad 7 "tr"(P)-"tr"(T)=15s m. $
#b([相加再代回即得首页判据。特别地，当 $s=56$ 时，第一个左端量是 840 的非负整数倍。],[Adding and substituting proves the criterion. In particular, for $s=56$ the first left-hand side is a nonnegative integer multiple of 840.])
#boxy[#b([*总重数核对*　取 $P=I-J/3250$，$s=1$。正则性给出 $A J=J A=57 J$。于是两个迹为 $3249$ 和 $-57$，得到 $n=1729$、$m=1520$。余下的一维是常向量空间。],[*Full multiplicities.* Take $P=I-J/3250$, $s=1$. Regularity gives $A J=J A=57 J$. The traces are $3249$ and $-57$, yielding $n=1729$ and $m=1520$. The remaining dimension belongs to the constants.])]
#pagebreak()
#set text(size:b(15.9pt,15.7pt))
#set par(leading:b(1.28em,1.08em))
#top([2],[按邻点数划分顶点],[Equitable partitions])
#b([把顶点划分为 $r$ 个非空类 $C_i$。对每个 $i,j$，若所有 $x in C_i$ 的 $|N(x) ∩ C_j|$ 都等于同一个数 $b_(i j)$，就称此划分为均衡划分。记商矩阵 $B=(b_(i j))$，$d="tr"(B)$。每个类的内部度数对 $d$ 仅贡献一次。],[Partition the vertices into $r$ nonempty cells $C_i$. The partition is equitable when $|N(x) ∩ C_j|$ is a fixed number $b_(i j)$ for all $x in C_i$, for each $i,j$. Write $B=(b_(i j))$ for the quotient and $d="tr"(B)$. Each cell contributes its internal degree once to $d$.])
#b([采用文献 2 的类内平均矩阵 $E$。它 在每个对角块 $C_i times C_i$ 上恒为 $1/abs(C_i)$，其余为零。故 $E$ 对称，$E^2=E$，行列和均为一。每个对角块贡献一个单位的迹，故 $"tr"(E)=r$。对 $x in C_i$、$y in C_j$ 有],[The averaging matrix $E$ of Ref. 2 is $1/abs(C_i)$ on each diagonal block $C_i times C_i$ and zero elsewhere. It is symmetric and idempotent with row and column sums one. Each block contributes one to the trace, so $"tr"(E)=r$. For $x in C_i$, $y in C_j$,])
$ (A E)_(x y)=b_(i j)/abs(C_j), quad "tr"(A E)=d. $
#b([同类顶点对应的行相同，故 $E A E=A E$。转置得 $E A E=E A$。令 $P=I-E$，则 $J P=0$ 且 $A P=P A$。由迹判据和 $"tr"(A)=0$ 得],[Rows indexed by the same cell agree, so $E A E=A E$. Transposing gives $E A E=E A$. Hence $P=I-E$ satisfies $J P=0$ and $A P=P A$. The criterion and $"tr"(A)=0$ give])
$ 3250-r=n+m, quad d=8m-7n. $
#sub([与经典商矩阵公式的对应],[The classical quotient formula])
#b([依照文献 3，类指示向量组成的矩阵 $S$ 满足 $A S=S B$，其列构成 $E$ 的像的一组基。因此商矩阵的谱从全谱扣除上述两个重数即可得到。除常向量的 57 外，7 和 $-8$ 的重数分别为],[As in Ref. 3, the cell indicators form a matrix $S$ with $A S=S B$. Its columns are a basis of the image of $E$. Subtracting the complementary multiplicities from the full ones leaves 57 on the constants and the following quotient multiplicities for $7$ and $-8$, respectively.])
$ f=1729-n=(d+8(r-1)-57)/15, quad g=1520-m=r-1-f. $
#boxy[#b([每类独立时 $d=0$，故 $8m=7n$，$15$ 整除 $n+m=3250-r$。于是 $r ≡ 10 space ("mod" 15)$。一般的正常着色缺少邻点数条件，不能直接使用此结论。],[For independent cells $d=0$, so $8m=7n$ and $15$ divides $n+m=3250-r$. Thus $r ≡ 10 space ("mod" 15)$. A proper coloring alone need not have the required neighbor counts.])]
#pagebreak()
#set text(size:b(15.9pt,15.8pt))
#set par(leading:b(1.29em,1.12em))
#top([3],[十个等大独立类的商矩阵],[Ten independent cells of equal size])
#b([设均衡划分恰有十个独立类，且每类有 325 个顶点。按两个方向数类间边得 $325b_(i j)=325b_(j i)$，故 $B$ 对称。代入上一页的公式得 $f=1$，$g=8$。这一个特征值 7 的方向已经足以决定商矩阵。],[Suppose the equitable partition has ten independent cells of 325 vertices each. Counting edges between cells in both directions gives $325b_(i j)=325b_(j i)$, so $B$ is symmetric. The formulas give $f=1$ and $g=8$. The single direction for eigenvalue 7 determines the quotient up to relabeling.])
#b([取该方向的实单位向量 $v$，其坐标和为零。现在 $J$ 为十阶全一矩阵。把 $B+8I$ 写成两个正交投影的线性组合，有],[Let $v$ be a real unit vector in this direction. Its coordinates sum to zero. With $J$ now of order ten, resolve $B+8I$ into its two nonzero spectral components.])
$ B+8I=65 J/10+15v v^"T". $
#b([对角元满足 $8=65/10+15v_i^2$，故 $v_i^2=1/10$。坐标中必有五正五负。将同号类排在一起，由非对角元立即得到下表。],[On the diagonal $8=65/10+15v_i^2$, so $v_i^2=1/10$. Exactly five signs are positive and five negative. Grouping cells by sign gives the following entries.])
#tab((1.6fr,1fr,1fr),b([目标类],[Target cell]),b([类数],[Cells]),b([每类邻点数],[Neighbors each]),b([本类],[Own cell]),[1],[0],b([同号的其他类],[Same sign, other cell]),[4],[8],b([异号的类],[Opposite sign]),[5],[5])
#b([行和为 $4 dot 8+5 dot 5=57$。又因 $A S=S B$ 和 $J_(3250) S=325 S J$，游走等式要求 $B^2+B=56I+325 J$。所得矩阵确实满足它，在常向量上两边均作用为 $3306$，在正交补上均为 56。],[The row sum is $4 dot 8+5 dot 5=57$. Since $A S=S B$ and $J_(3250) S=325 S J$, the walk identity requires $B^2+B=56I+325 J$. The matrix satisfies it. Both sides act by $3306$ on constants and by 56 on their orthogonal complement.])
#b([另一种核对方法是对固定的源类分类计数。回到本类的二步游走数为 $4 dot 8^2+5 dot 5^2=381$，与 $56+325$ 相等。若到达另一同号类，二步游走有 $3 dot 8^2+5 dot 5^2=317$ 条，再加八条直达边恰为 325 条。],[For example, the two-step count back into the source cell is $4 dot 8^2+5 dot 5^2=381=56+325$. Another cell of the same sign receives $3 dot 8^2+5 dot 5^2=317$ two-step walks and eight direct edges.])
#boxy[#b([这个商只指定了每个顶点在各类中的邻点个数。要把它实现为摩尔图，还需选出实际的边，并证明每对不同顶点之间恰有一条短路线。],[The quotient prescribes how many neighbors each vertex has in every cell. A realization still requires actual edges meeting these counts and a unique short route for every distinct pair.])]
#pagebreak()
#set text(size:b(15.3pt,15.2pt))
#set par(leading:b(1.14em,0.97em))
#top([4],[独立复算与证明范围],[Independent tests and proof scope])
#b([在彼得森图上，程序枚举全部 115,975 个集合划分，直接逐点比较各类邻点数。共有 93 个均衡划分，其中 21 个的每个类都独立，类数为 4、7 或 10。另对霍夫曼–辛格尔顿图检查所有 50 个根的距离划分，以及一个分成十个五边形的划分。],[On the Petersen graph the script enumerates all 115,975 set partitions and compares neighbor counts vertex by vertex. Of 93 equitable partitions, 21 have independent cells, with 4, 7 or 10 cells. On the Hoffman–Singleton graph it checks the distance partition at each of 50 roots and one partition into ten pentagons.])
#b([对受限特征值 $a,-b$，两投影的分子改为 $T+b P$ 与 $a P-T$，分母改为 $(a+b)s$。程序清除分母后逐项检查矩阵平方与迹。],[For restricted eigenvalues $a,-b$ the projection numerators become $T+b P$ and $a P-T$, with denominator $(a+b)s$. The script clears denominators and checks the matrix squares and traces exactly.])
#tab((1.7fr,0.8fr,0.65fr,0.9fr),b([划分],[Partition]),[$a,-b$],[$d$],[$n,m$],b([彼得森图，单点类],[Petersen, singletons]),[$1,-2$],[0],[$0,0$],b([距离划分，7 度],[Distance, degree 7]),[$2,-3$],[6],[$27,20$],b([十个五边形],[Ten pentagons]),[$2,-3$],[20],[$20,20$])
#b([57 度时，独立类的两个重数检验都在 3250 种类数中留下 217 种。对于十个等大类，同时翻转所有符号得到相同的矩阵。 252 种平衡符号排列给出 126 张有标号商矩阵，逐一通过游走等式。],[At degree 57 the complementary and quotient tests for independent cells both retain 217 of 3250 counts. For ten equal cells, opposite sign patterns give the same quotient. The 252 balanced sign patterns give 126 labeled quotients, each satisfying the walk identity.])
#sub([形式化与来源],[Formalization and sources])
#b([Lean 4.19.0 用 #code[Moore.spectral_split] 证明迹判据，用 #code[Cells.criterion]、#code[Cells.count_cells] 和 #code[Cells.color_count] 推出类数同余。商谱解释与十类分析为文中推导。这项形式化把经典谱理论具体化为有理数运算，类数由有限集合去重得到，无需另行假设平均矩阵的迹。],[Lean 4.19.0 proves the trace test in #code[Moore.spectral_split] and the cell congruence via #code[Cells.criterion], #code[Cells.count_cells] and #code[Cells.color_count]. The quotient interpretation and ten-cell analysis are paper proofs. The method specializes classical theory to rational calculations.])
#note[1. A. J. Hoffman & R. R. Singleton, #link("https://people.orie.cornell.edu/dpw/orie6334/HoffmanS60.pdf")[_On Moore Graphs with Diameters 2 and 3_] (1960). \
2. A. Chan & C. D. Godsil, #link("https://www.math.uwaterloo.ca/~cgodsil/pdfs/mont.pdf")[_Symmetry and Eigenvectors_], Lemma 11.1. \
3. A. E. Brouwer & W. H. Haemers, #link("https://aeb.win.tue.nl/2WF02/spectra.pdf")[_Spectra of Graphs_], §2.3, Lemma 2.3.1.]
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
