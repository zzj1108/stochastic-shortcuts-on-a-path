#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([57 度摩尔图十个独立类的商矩阵分类],[Quotients of degree-57 Moore graphs with ten independent cells])
  set document(title:if zh {"57 度摩尔图十个独立类的商矩阵分类"} else {"Quotients of degree-57 Moore graphs with ten independent cells"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 67 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 67]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #set text(size:b(15.6pt,15.1pt))
  #set par(leading:b(1.2em,1em))
  #sub([摘要],[Abstract])
#b([若一张 57 度直径二摩尔图可以按邻点数划分成十个独立类，各类能有多大？#prior("58") 说明十是通过迹检验的最小类数，并处理了十类等大的情形。本文去掉等大假设。各类大小只有三种可能，连同类间邻点数一起考虑，重排类标号后只剩四张商矩阵。],[Which cell sizes can occur in an equitable partition of a degree-57 Moore graph of diameter two into ten independent cells? #prior("58") found ten to be the smallest count passing a trace test and treated the case of equal sizes. Removing the size assumption leaves three size profiles and four quotient matrices up to relabeling.])
#sub([问题与结论],[Problem and classification])
#b([设顶点集分成十个非空独立类 $C_i$，大小为 $s_i$。要求每个 $x in C_i$ 在 $C_j$ 中都有恰好 $b_(i j)$ 个邻点。这就是均衡划分条件，商矩阵记为 $B=(b_(i j))$。各类大小之和为 $3250$。],[Partition the 3250 vertices into ten nonempty independent cells $C_i$ of sizes $s_i$. Equitability requires every $x in C_i$ to have exactly $b_(i j)$ neighbors in $C_j$. Write $B=(b_(i j))$ for the quotient matrix.])
#tab((0.65fr,2.25fr,0.95fr),b([类型],[Type]),b([大小与个数],[Sizes and counts]),b([商矩阵数],[Quotients]),[I],[$10 times 325$],[1],[II],[$6 times 375+4 times 250$],[2],[III],[$8 times 399+57+1$],[1])
#boxy[#b([*定理*　所有满足条件的划分均落在表内。四张商矩阵均满足行和、边数平衡和二步游走等式，其中两张来自同一种大小分布。具体条目见第 4 页。],[*Theorem.* Every such partition occurs in the table. All four quotients pass the row sum, edge balance and two-step walk tests. Two share the same sizes. Page 4 specifies their entries.])]
#b([这四种解只给出类间的邻点数。要实现其中任意一种，仍需构造实际的边并检查每对顶点之间的路线。],[These four solutions prescribe neighbor counts. Realization still requires a choice of edges satisfying the route conditions for individual vertex pairs.])
#note(b([例如，两个大小不同的类 $C_i,C_j$ 之间，可能有 $b_(i j)!=b_(j i)$。若误把商矩阵当作对称矩阵，就会漏掉第 II、III 型。],[For unequal cells $b_(i j)$ can differ from $b_(j i)$. Imposing symmetry on the quotient would discard types II and III.]))
#pagebreak()
#set text(size:b(15.5pt,15.3pt))
#set par(leading:b(1.16em,1em))
#top([1],[秩一矩阵如何限制两类之间的边],[A rank-one constraint on cell pairs])
#b([设 $A$ 是邻接矩阵，$J$ 是全一矩阵。每对异点间恰有一条一步或两步路线，每点另有 57 条折返路线，故 $A^2+A=56I+J$。记 $E$ 为类内平均矩阵，类内各项为 $1/abs(C_i)$，其他项为零。由均衡条件，$A E$ 的同类行相同，故 $E A E=A E$，转置又得 $E A E=E A$。],[Let $A$ be the adjacency matrix and $J$ the all-ones matrix. Unique short routes between distinct vertices and 57 returns at each vertex give $A^2+A=56I+J$. Let $E$ average over each cell with entries $1/abs(C_i)$ inside the cell and zero elsewhere. Rows of $A E$ agree within cells, so $E A E=A E$ and transposition gives $E A E=E A$.])
$ R=(A+8I)E, quad H=50R-J. $
#b([因 $E^2=E$、$J E=E J=J$，有 $R^2=15R+J$、$R J=J R=65J$。各类独立，故 $A E$ 的对角线为零。又 $"tr"(E)=10$、$J^2=3250J$，于是],[Since $E^2=E$ and $J E=E J=J$, we get $R^2=15R+J$ and $R J=J R=65J$. Independence makes the diagonal of $A E$ zero. Using $"tr"(E)=10$ and $J^2=3250J$ yields])
$ H^2=750H, quad "tr"(H)=750, quad H J=0. $
#b([故 $H/750$ 是迹为一的对称投影，秩为一。它来自特征值 7 的方向，因为 $A H=7H$。在每个类对上 $H$ 为常数，记作 $h_(i j)$。则],[Thus $H/750$ is a symmetric projection of trace and rank one. It selects the direction for eigenvalue 7 since $A H=7H$. Write $h_(i j)$ for the common entry of $H$ on $C_i times C_j$. Then])
$ h_(i i)=400/s_i-1 >= 0, quad h_(i j)=50b_(i j)/s_j-1 quad (i!=j). $
#b([取两个不同的类，令 $s=s_i,t=s_j,u=b_(i j),v=b_(j i)$。边数平衡和秩一条件 $h_(i i)h_(j j)=h_(i j)h_(j i)$ 给出],[For distinct cells put $s=s_i,t=s_j,u=b_(i j),v=b_(j i)$. Edge balance and the rank-one condition $h_(i i)h_(j j)=h_(i j)h_(j i)$ give])
$ s u=t v, quad (400-s)(400-t)=(50u-t)(50v-s). $
#boxy[#b([展开并消去 $t v$ 得到后面使用的整系数等式。],[Expanding and eliminating $t v$ gives the integer equations used below.])
$ s u=t v, quad 25u v+4(s+t)=1600+s u. $]
#b([还可以完全避开选取特征向量。固定顶点 $x$，从 $H^2=750H$ 和迹公式直接展开下式。各项非负，故下式中每个二阶子式都为零。],[For a rational proof, fix a vertex $x$. Expanding the sum below using $H^2=750H$ and the trace gives zero, so each displayed minor vanishes.])
$ sum_(y,z) (H_(x x) H_(y z)-H_(x y) H_(x z))^2=0. $
#pagebreak()
#set text(size:b(15.4pt,15.2pt))
#set par(leading:b(1.11em,0.94em))
#top([2],[最大类与总人数的限制],[The largest cell and the total size])
#b([选最大类，记其大小为 $s$，则 $325<=s<=400$。任取另一类，$t<=s$ 故 $u<=v$。若 $u>8$，上一页乘积等式右边的两个因子分别大于 $400-t$ 和 $400-s$，矛盾。故 $u<=8$。行和 57 为奇数，至少有一个 $u$ 为奇数。],[Choose a largest cell, so $325<=s<=400$. For any other cell $t<=s$ implies $u<=v$. If $u>8$, the two factors on the right of the product identity strictly exceed $400-t$ and $400-s$, respectively. Thus $u<=8$. The row sum 57 forces at least one odd $u$.])
#b([下表的复算方法如下。对 $1<=u<=8$、$u<=v<=57$，令 $D=4(u+v)-u v$，$L=1600-25u v$。消去变量得 $D s=v L$ 和 $D t=u L$。若 $D!=0$，保留范围内的整数组合。若 $D=0$，须 $L=0$，故 $u=v=8$、$s=t$。另计 $u=v=0$ 时的 $t=400-s$。只列出容许奇数项的行。],[To reproduce the table, loop over $1<=u<=8$ and $u<=v<=57$. Put $D=4(u+v)-u v$ and $L=1600-25u v$. Elimination gives $D s=v L$ and $D t=u L$. For $D!=0$ retain integral sizes in range. For $D=0$ we need $L=0$, hence $u=v=8$ and $s=t$. Include $t=400-s$ for $u=v=0$. Keep only rows admitting an odd entry.])
#tab((0.65fr,1.9fr,1fr),[$s$],b([可能的其他类大小],[Possible other sizes]),[$10s-3250$],[325],[75, 325],[0],[330],[15, 70, 330],[50],[350],[50, 175, 350],[250],[375],[25, 150, 250, 375],[500],[399],[1, 57, 399],[740],[400],[$50,100,dots,400$],[750])
#b([末列为各项 $s-t$ 的总和。325 行要求所有类等大。330 行的最小正差为 260，350 行用 175 和 300 凑不出 250。375 行令 $a,b,c$ 分别为大小 25、150、250 的类数，得 $14a+9b+5c=20$。模 5 可知 $a+b$ 是 5 的倍数，又 $a+b<=2$，故 $a=b=0,c=4$。399 行只可取 $398+342=740$。],[The last column sums the deficits $s-t$. For 325 all sizes must agree. For 330 the smallest positive deficit is 260. For 350, neither 175 nor 300 nor any sum of them gives 250. For 375 the counts $a,b,c$ of sizes 25, 150, 250 satisfy $14a+9b+5c=20$. Thus $5$ divides $a+b$ and $a+b<=2$, giving $a=b=0,c=4$. For 399 only $398+342=740$ works.])
#b([若有大小为 400 的类，所有类大小均为 50 的倍数。取较小类的一行及其中奇数项，重新记 $s=50i,t=50j$。由整数等式得 $i u(u-2j)=8j(8-i-j)$，迫使 $8$ 整除 $i$，与 $1<=i<=7$ 矛盾。],[If a cell has size 400, all sizes are multiples of 50. Take an odd entry in a smaller cell’s row and reset $s=50i,t=50j$. The equations give $i u(u-2j)=8j(8-i-j)$, forcing $8$ to divide $i$, contrary to $1<=i<=7$.])
#pagebreak()
#set text(size:b(15.4pt,15.1pt))
#set par(leading:b(1.23em,0.99em))
#top([3],[如何恢复四张商矩阵],[Recovering all four quotients])
#b([对称半正定矩阵 $H$ 秩为一，且同一类的行相同，所以可取实数 $r_i$ 使 $h_(i j)=r_i r_j$。定义 $w_i=s_i r_i$，则由对角元和 $H J=0$ 得],[The positive semidefinite matrix $H$ has rank one and identical rows in each cell. Thus $h_(i j)=r_i r_j$ for real numbers $r_i$. Set $w_i=s_i r_i$. The diagonal entries and $H J=0$ give])
$ w_i=epsilon_i sqrt(s_i(400-s_i)), quad epsilon_i in {+1,-1}, quad sum_i w_i=0. $
#boxy[#b([固定每类的符号后，商矩阵就完全确定。整体反号保持矩阵不变。],[The signs determine the entire quotient. Reversing all signs preserves it.])
$ b_(i i)=0, quad b_(i j)=(s_i s_j+w_i w_j)/(50s_i) quad (i!=j). $]
#b([*I　十个大小为 325 的类。* 各 $w_i$ 绝对值相同，故五正五负。两个不同类同号时有 8 个邻点，异号时有 5 个。],[*I　Ten cells of size 325.* Equal magnitudes force five signs of each kind. Distinct cells give 8 neighbors for equal signs and 5 for opposite signs.])

#b([*II　六个大小为 375 的类和四个大小为 250 的类。* 两种绝对值分别为 $25sqrt(15)$ 和 $50sqrt(15)$。设两种类中正号个数为 $a,b$，则 $a+2b=7$。解为 $(5,1),(3,2),(1,3)$，首尾整体反号等价。下表列出不同类间的邻点数。],[*II　Six cells of size 375 and four of size 250.* The magnitudes are $25sqrt(15)$ and $50sqrt(15)$. If $a,b$ count positive signs of the two sizes then $a+2b=7$. The solutions are $(5,1),(3,2),(1,3)$. Reversal identifies the first and last. Entries between distinct cells follow.])
#tab((1.05fr,1fr,1fr,1fr,1fr),b([源到目标],[From / to]),[$375 arrow.r 375$],[$375 arrow.r 250$],[$250 arrow.r 375$],[$250 arrow.r 250$],b([同号],[Same]),[8],[6],[9],[8],b([异号],[Opposite]),[7],[4],[6],[2])
#b([在大小为 375 的类之间，条目为 8 的无序对数分别是 10 和 6，故两解不同构。固定各组的正负号个数后，只能通过重排同大小的类来改变正负号的位置。],[Among the 375-cells, the numbers of unordered pairs with entry 8 are 10 and 6. The two quotients are inequivalent. Within each sign count, permuting equal-sized cells accounts for every assignment.])

#b([*III　八个大小为 399 的类、一个大小为 57 的类和一个单点类。* 绝对值之比是 $1:7:1$。两个 399 类异号会给出非整数 $398/50$，故八类同号，其余两类取反号。单点的邻点恰好是整个 57 类。],[*III　Eight cells of size 399, one of size 57 and one singleton.* Magnitudes are in ratio $1:7:1$. Opposite signs on two 399-cells would give $398/50$, so all eight agree and the other two have opposite sign to them. The singleton sees precisely the 57-cell.])
#pagebreak()
#set text(size:b(15.5pt,15.3pt))
#set par(leading:b(1.16em,0.89em))
#top([4],[商矩阵核验与形式化边界],[Quotient tests and formal scope])
#b([把各类大小写成列向量 $s$，全一列向量记为 $e$。对第 4 页的四种符号选择，令 $U=e s^"T"$，$W=r w^"T"$。因为 $s^"T" r=w^"T" e=0$、$w^"T" r=4000-3250=750$，有],[Write $s$ for the column of sizes and $e$ for the all-ones column. For each of the four choices put $U=e s^"T"$ and $W=r w^"T"$. Since $s^"T" r=w^"T" e=0$ and $w^"T" r=4000-3250=750$,])
$ B+8I=(U+W)/50, quad U^2=3250U, quad W^2=750W, quad U W=W U=0. $
#b([故 $B e=57e$，且 $B^2+B=56I+U$。条目公式直接给出边数平衡。第三型中，每个 399 类的点在其余七个大类各有 8 个邻点，在 57 类有一个；57 类的点在八个大类各有 7 个邻点，还与单点相连。四张矩阵的条目均为非负整数。],[It follows that $B e=57e$ and $B^2+B=56I+U$. The entry formula gives edge balance. In type III each vertex of a 399-cell sees eight in each other large cell and one in the 57-cell. Each vertex of the latter sees seven in every large cell and the singleton. All four matrices have nonnegative integer entries.])
#boxy[#b([第三型还有直接的几何解释。以单点为根，它的 57 个邻点正好构成第二个类。每个邻点的其余 56 个邻点按八个大类均分，每类七点。],[Type III also has a rooted description. Take the singleton as root. Its 57 neighbors form the second cell. The other 56 neighbors of each such vertex split evenly among the eight large cells, seven per cell.])]
#sub([独立复算],[Independent enumeration])
#b([程序从最大类大小 325 到 400 逐一出发，按大小不增的顺序添加带符号的类，逐对用整数平方根及除法验证两个方向的条目。按类重排及整体反号合并后，总数为 3250 且两两通过的列表有 40 种，其中四种通过行和检验。再对四张矩阵逐项核对边数平衡与二步游走等式。],[The script tries largest sizes 325 through 400 and adds signed cells in nonincreasing size order. Integer square roots and division test both directions of every pair. After relabeling and global sign reversal, 40 lists total 3250 and pass the pair tests. Four pass the row sums. Direct matrix multiplication checks the walk identity, and each pair is checked for edge balance.])
#b([Lean 4.19.0 中，#code[Cells.kernel_minors] 用平方和证明秩一等式，#code[Cells.pair_test] 推出整数条件。#code[Cells.profiles] 从图和划分的假设证明三种大小分布，有限算术由内核检查。符号分类和四张商矩阵的核验另见正文与程序。],[In Lean 4.19.0, #code[Cells.kernel_minors] proves the rank-one identities by sums of squares. #code[Cells.pair_test] yields the integer conditions. #code[Cells.profiles] proves the three size profiles from the graph and partition assumptions, with kernel-checked arithmetic. The sign classification and four quotient checks are proved here and tested separately.])
#note[#b([均衡划分的投影方法见],[For the classical projection method see]) A. Chan & C. D. Godsil, #link("https://www.math.uwaterloo.ca/~cgodsil/pdfs/mont.pdf")[_Symmetry and Eigenvectors_], Lemma 11.1. #b([关于 57 度图中的距离划分，见],[For distance partitions at degree 57 see]) C. Dalfó, #link("https://upcommons.upc.edu/server/api/core/bitstreams/d914c5d2-c2e2-430b-aa8a-8cd8b484deff/content")[_A survey on the missing Moore graph_], Fig. 1.]
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
