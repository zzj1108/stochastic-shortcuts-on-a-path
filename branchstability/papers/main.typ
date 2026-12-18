#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([57 度摩尔图失配分支对的端点度数与统一下界],[Endpoint degrees and lower bounds for failed matchings in degree-57 Moore graphs])
  set document(title:if zh {"57 度摩尔图失配分支对的端点度数与统一下界"} else {"Endpoint degrees and lower bounds for failed matchings in degree-57 Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 70 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 70]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([假设存在 57 度直径二摩尔图。给每个第二层分支指定等分块，若分支间的完美匹配破坏分块，就把这对分支连成一条边。我们证明每条边的两个端点的度数对总边数有直接限制。结合前文的分支数、分块平均与叶点约束，得到六种块数的统一下界。],[Suppose a diameter-two Moore graph of degree 57 exists. Partition each second-layer branch into equal blocks. Join two branches by an edge if their perfect matching fails to preserve the partition. We bound the total edge count in terms of the degrees at either end of each edge. Combining this with support, averaging and leaf bounds treats all six block counts.])
#sub([主定理],[Main theorem])
#b([固定任意根。每支分为 $b$ 块，每块 $d=56/b$ 点，$1<b<56$。记失配图的边数为 $e$，非孤立分支数为 $s$，分支 $a$ 的度为 $g_a$。],[Fix any root. Split each branch into $b$ blocks of size $d=56/b$, with $1<b<56$. Write $e$ for the number of failed pairs, $s$ for the number of nonisolated branches and $g_a$ for the degree of branch $a$.])
#boxy[#b([对每条失配边 $a c$，均有],[Every failed pair $a c$ satisfies])
$ 55 + g_a + g_c <= 2e. $]
#tab((2.08fr,1fr,1fr,1fr,1fr,1fr,1fr),[$b$],[2],[4],[7],[8],[14],[28],[$d$],[28],[14],[8],[7],[4],[2],[#b([第 60 篇],[Paper 60])],[14],[23],[29],[29],[29],[29],[#b([本篇 $e >=$],[Here $e >=$])],[32],[34],[38],[38],[38],[43],[$s<57$#linebreak()$e >=$],[32],[34],[40],[45],[54],[56])
#b([最后一行适用于至少有一支与其余各支全部相容的情形。每条边只计一次，即使有多组顶点见证其失配。],[The last row applies when one branch is compatible with every other branch. A failed pair counts only once, irrespective of the number of witnesses.])
#note(b([这些是必要下界。第 4 节给出前两列取等所需的结构，不断言有实例取等。],[These are necessary lower bounds. Section 4 gives conditions for equality in the first two columns. Attainment remains undecided.]))
#pagebreak()
#set text(size:b(14.55pt,14.35pt))
#set par(leading:b(1.04em,0.84em))
#top([1],[端点度数如何进入矩阵计数],[How endpoint degrees enter the count])
#b([设 $G$ 为有限简单无向的 57 正则图，相邻点无公共邻点，不相邻的异点有唯一公共邻点。由 #prior("51")，对任意根 $r$，第二层分成 57 个独立分支 $B_a=N(a) without {r}$，其中 $a in N(r)$。任意两支间存在由图的边给出的完美匹配。],[Let $G$ be a finite simple undirected 57-regular graph. Adjacent vertices have no common neighbor and distinct nonneighbors have exactly one. By #prior("51"), around any root $r$ the second layer splits into 57 independent branches $B_a=N(a) without {r}$ for $a in N(r)$. The edges between any two branches form a perfect matching.])
#b([用 $B(x)$、$C(x)$ 表示点 $x$ 所在的分支和块，第二层以外均取空集。用邻接矩阵 $A$ 及指示函数定义],[Let $B(x)$ and $C(x)$ be the branch and block of $x$, both empty off the second layer. With adjacency matrix $A$ and indicator brackets, define])
$ P_(x y)= b[y in C(x)]-[y in B(x)], quad D=A P-P A. $
#b([由 #prior("60")，$D$ 反对称，支内及第二层以外的条目为零。对于 $x in B_c$ 和 $y in B_a$，$c!=a$，记 $pi$ 为从 $B_a$ 到 $B_c$ 的匹配。则],[By #prior("60"), $D$ is skew-symmetric, with zero entries within branches and off the second layer. For $x in B_c$ and $y in B_a$ with $c!=a$, let $pi$ be the matching from $B_a$ to $B_c$. Then])
$ D_(x y)/b=[x in pi(C(y))]-[x in C(pi(y))]. $
#b([故每个非零元的绝对值为 $b$，而 $a c$ 失配恰好意味着对应矩形有非零元。令 $J$ 为全一矩阵。因 $A^2+A=56I+J$ 且 $J P=P J=0$，有 $J D=0$ 及 $A D+D A=-D$。],[Every nonzero entry has magnitude $b$. The pair $a c$ fails precisely when the corresponding rectangle is nonzero. With $J$ the all-ones matrix, $A^2+A=56I+J$ and $J P=P J=0$ give $J D=0$ and $A D+D A=-D$.])
#boxy[$ A D A = -A D - A^2 D = -56D. $]
#b([这条恒等式同时考察两个端点的邻域。它使一个失配见证转化为对其他分支对的计数要求。],[This identity examines the neighborhoods of both endpoints. It converts a single witness into a counting requirement on branch pairs.])
#pagebreak()
#top([2],[从有向计数扣除两组边],[Removing two sets of oriented edges])
#b([固定失配边 $a c$，选 $x in B_c$ 和 $y in B_a$，使 $D_(x y)!=0$。记 $S$ 为非孤立分支的集合。对 $i in S without {c}$，记 $x_i$ 为 $x$ 在 $B_i$ 的匹配点。类似定义 $y_j$。第 1 节的恒等式给出],[Take any failed pair $a c$ and choose $x in B_c$ and $y in B_a$ with $D_(x y)!=0$. Write $S$ for the nonisolated branches. For $i in S without {c}$ let $x_i$ be the mate of $x$ in $B_i$, and define $y_j$ similarly. Section 1 gives])
$ -56 D_(x y) = sum_(i in S without {c}) sum_(j in S without {a}) D_(x_i y_j). $
#b([每个有向分支对 $(i,j)$ 只出现一次。父节点对应的行列为零，孤立分支也无贡献。若 $i=j$ 或 $i j$ 匹配相容，对应项为零。因此只需清点右侧仍可出现的有向失配边。],[Each ordered pair $(i,j)$ occurs once. Parent rows and columns vanish, as do contributions from isolated branches. Terms with $i=j$ or a compatible matching are zero. It remains to count the oriented failures still available on the right.])
#tab((2.55fr,1fr),[#b([有向边集合],[Oriented edges])],[#b([数量],[Count])],[#b([全部有向失配边],[All oriented failures])],[$2e$],[#b([删去从 $c$ 发出的边],[Remove those leaving $c$])],[$-g_c$],[#b([删去指向 $a$ 的边],[Remove those entering $a$])],[$-g_a$],[#b([加回重复删去的 $(c,a)$],[Correct the double removal of $(c,a)$])],[$+1$])
#boxy[$ 56 b <= (2e-g_c-g_a+1)b. $]
#b([因 $b>0$，约去后得到端点不等式。取最小正度 $m$，每条边连接两个度至少为 $m$ 的点。再对非孤立点求度数和，合并为],[Cancel $b>0$ to obtain the endpoint inequality. Let $m$ be the smallest positive degree. Both ends of every edge have degree at least $m$. Summing degrees on $S$ gives the second term below.])
$ 2e >= max(55+2m, s m). $
#note(b([例如若两端的度都为 6，则 $2e>=67$，所以至少有 34 对失配。],[For example, two endpoints of degree six require $2e>=67$, hence at least 34 failed pairs.]))
#pagebreak()
#set text(size:b(14.1pt,14pt))
#set par(leading:b(0.97em,0.77em))
#top([3],[六种分块数的下界],[Bounds for all six block counts])
#sub([有孤立分支时],[When some branch is isolated])
#b([由 #prior("63")，$s>=10$。#prior("61") 的平均不等式和 #prior("68") 的乘积界给出下列条件。置 $q=floor(d/b)$，$H=d^2-(2q+1)d+b q(q+1)$，则],[By #prior("63"), $s>=10$. Use the average inequality of #prior("61") and the product bound of #prior("68"). With $q=floor(d/b)$ and $H=d^2-(2q+1)d+b q(q+1)$, these give])
$ d(57-s) <= (m-1)H, quad m(s-1) >= 56. $
#b([对 $m=1,dots,55$，令 $L=max(10,m+1,1+ceil(56/m),57-floor(((m-1)H)/d))$。若 $L>56$，则不可能存在孤立分支。否则将 $s=L$ 代入第 2 节末式取下界。下表给出使该整数下界最小的一组参数。],[For $m=1,dots,55$ take $L=max(10,m+1,1+ceil(56/m),57-floor(((m-1)H)/d))$. Discard $L>56$ and substitute $s=L$ in the last bound of Section 2. The table gives one minimizer of the resulting rounded bound for each block count.])
#tab((1.55fr,1fr,1fr,1fr,1fr,1fr,1fr),[$b$],[2],[4],[7],[8],[14],[28],[$H$],[392],[146],[54],[42],[12],[2],[$(L,m)$],[(15,4)],[(11,6)],[(10,8)],[(10,9)],[(54,2)],[(56,2)],[$e >=$],[32],[34],[40],[45],[54],[56])
#sub([所有分支均参与失配时],[When all branches are affected])
#b([由 #prior("69")，没有分量只含一条边。每个非平凡连通分量有 $v>=3$ 个顶点和至少 $v-1>=2v/3$ 条边。因此 $s=57$ 时有 $e>=38$，等号要求恰为 19 条互不相交的三顶点路径。],[By #prior("69") no component is an isolated edge. Each nontrivial connected component has $v>=3$ vertices and at least $v-1>=2v/3$ edges. Hence $s=57$ gives $e>=38$, with equality only for nineteen disjoint three-vertex paths.])
#b([若 $d=2$，度为一的分支称为叶点。若有两个不同的叶点中心，由 #prior("69") 的叶点上界，每个中心至多有一个叶点。中心本身不是叶点，故叶点至多 28 个，$2e>=114-28=86$。若只有一个中心，只有含它的分量可能少一条边才达到顶点数，故 $e>=56$。无叶时 $e>=57$。两类支数的下界取小即得首页表格。],[For $d=2$, if leaves have at least two different parents, the leaf bound of #prior("69") permits only one leaf per parent. Parents are not leaves, so there are at most 28 leaves and $2e>=114-28=86$. With a single parent only its component can have fewer edges than vertices, so $e>=56$. With no leaves $e>=57$. Taking the weaker bound across the two support cases proves the opening table.])
#pagebreak()
#top([4],[排除十五个活跃分支的取等情形],[Excluding equality on fifteen branches])
#b([设 $b=2$ 且 $e=32$。第 3 节的整数条件只剩 $m=4$ 和 $s in {15,16}$。实际上，$55+2m<=64$ 迫使 $m<=4$。若 $m<=3$，结合 $s>=57-14(m-1)$ 与 $s m<=64$ 及 $s<57$ 即得矛盾。若 $m=4$，由 $m(s-1)>=56$ 和 $s m<=64$ 即得上述支数。],[Suppose $b=2$ and $e=32$. The integer conditions leave $m=4$ and $s in {15,16}$. Indeed $55+2m<=64$ gives $m<=4$. For $m<=3$, the inequalities $s>=57-14(m-1)$, $s m<=64$ and $s<57$ contradict one another. For $m=4$ use $m(s-1)>=56$ and $s m<=64$.])
#sub([度为四的分支只能连接更高的度],[Neighbors of a degree-four branch])
#b([设 $s=15$，取 $g_a=4$ 和任一失配邻支 $i$。另选失配邻支 $c!=i$，在 $B_c times B_a$ 中取非零元 $D_(x y)$。令 $f$ 为第 $y$ 列，$F=(A+I)f$。因 $F$ 是 $-D A$ 的一列，只在非孤立分支上可能非零。由 $A F=56 f$ 得],[Assume $s=15$. Choose $g_a=4$ and any failed partner $i$. Take another failed partner $c!=i$ and a nonzero $D_(x y)$ in $B_c times B_a$. Write $f$ for column $y$ and $F=(A+I)f$. As a column of $-D A$, $F$ vanishes off nonisolated branches. Since $A F=56 f$,])
$ 56 b = abs(sum_(j in S without {c}) F(x_j)) <= 14 dot 4b. $
#b([每个求和项至多为 $4b$，因为闭邻域在 $f$ 可能非零的四支各取一点。两端相等，故 $abs(F(x_i))=4b$。但计算 $-(D A)_(x_i y)$ 时，$y$ 在本支 $a$ 没有邻点，$i$ 的 $g_i$ 个失配邻支中有一个无贡献。因此 $4b<=(g_i-1)b$，即 $g_i>=5$。],[Each summand has magnitude at most $4b$ since a closed neighborhood takes one vertex from each of the four possible support branches. Equality forces $abs(F(x_i))=4b$. In $-(D A)_(x_i y)$, however, $y$ has no neighbor in its own branch $a$. One of the $g_i$ failed partners of $i$ contributes nothing. Hence $4b<=(g_i-1)b$ and $g_i>=5$.])
#boxy[#b([总度 64，最小度 4，故至多四支度数超过 4。每个度为 4 的分支都必须连接这四支。于是四支各有至少 11 个邻支，违反 $55+11+4<=64$ 的必要条件。],[With degree sum 64 and minimum four, at most four degrees exceed four. Every degree-four branch must meet all four. Each of those four then has at least eleven partners, contradicting the required inequality $55+11+4<=64$.])]
#b([故 $s=16$，度数和恰为 $16 dot 4$，所有非孤立分支的度均为四。],[Thus $s=16$. The degree sum is exactly $16 dot 4$, forcing every positive degree to equal four.])
#pagebreak()
#top([5],[四块取等与核验范围],[Four blocks and scope of verification])
#b([设 $b=4$ 且 $e=34$。端点界给出 $m<=6$。若 $m=1$ 则 $s=57$，与第 3 节矛盾。对 $m=2,3,4,5$，平均不等式分别给出 $s>=47,37,26,16$，从而 $s m>68$。故 $m=6$，由 $m(s-1)>=56$ 及 $s m<=68$ 得 $s=11$。],[Let $b=4$ and $e=34$. The endpoint inequality gives $m<=6$. If $m=1$ then $s=57$, contradicting Section 3. For $m=2,3,4,5$, averaging gives $s>=47,37,26,16$, respectively, and $s m>68$. Hence $m=6$. The inequalities $m(s-1)>=56$ and $s m<=68$ force $s=11$.])
#boxy[#b([每条边的端点度数和至多为 13，故没有度为 8 或更高的分支。由 $68=11 dot 6+2$，恰有两支度为 7，两者之间的匹配必须相容。其余九支度为 6。],[Every edge has endpoint degrees summing to at most 13, excluding degrees eight or higher. Since $68=11 dot 6+2$, exactly two branches have degree seven. Their matching must be compatible. The other nine have degree six.])]
#sub([形式化与独立复算],[Formalization and independent checks])
#tab((1fr,1.38fr),[#b([结论],[Statement])],[Lean 4.19.0 · Split],[#b([端点不等式],[Endpoint inequality])],[#code("sandwich70, endpoint70")],[#b([两点块与十五支],[Pairs and fifteen branches])],[#code("pair_blocks70, tight70")],[#b([总下界],[Combined bounds])],[#code("minimum70, rooted70")],[#b([取等时的度数],[Degrees at equality])],[#code("degree32, degree34")])
#b([独立程序在 7 度霍夫曼–辛格尔顿图上，按 #prior("68") 的方法选取 300 组分块，核对 $A D A=-6D$ 的 750,000 个条目和 3,727 对失配边。57 度部分枚举标量不等式，仍保留 $s=15$ 的算术候选。第 4 节用矩阵等号条件排除它。],[Using 300 systems selected as in #prior("68") on the degree-seven Hoffman–Singleton graph, an independent program checks 750,000 entries of $A D A=-6D$ and 3,727 failed pairs. For degree 57, scalar enumeration retains the candidate $s=15$ at 32 edges. Section 4 excludes it using matrix equality.])
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
