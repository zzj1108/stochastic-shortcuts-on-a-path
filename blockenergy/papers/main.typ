#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([摩尔图失配图的支数与局部度数乘积界],[A support–degree product bound for failed matchings in Moore graphs])
  set document(title:if zh {"摩尔图失配图的支数与局部度数乘积界"} else {"A support–degree product bound for failed matchings in Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 68 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 68]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([在假设存在的 57 度直径二摩尔图中，较少的分支参与失配时，每个分支至少要有多少个失配邻支？我们对一个函数及其闭邻域和分别限制支集。由两步路计数，两种支集涉及的分支数满足乘积下界。它对单个非零列也成立，不依赖于分块的块数。],[In a hypothetical diameter-two Moore graph of degree 57, how many partners must each affected branch fail with when failures involve few branches? We bound the supports of a function and its closed neighborhood sum together. A two-step count gives a product inequality that applies even to a single nonzero column, independently of the number of blocks.])
#sub([失配图],[The graph of failed matchings])
#b([在任意根的第二层，将 57 个分支各自均分为 $b$ 块，每块 $d=56/b$ 点，$1<b<56$。若两支间的匹配不能把整块映到整块，就在这两支之间连边。令 $s$ 为非孤立分支数，$e$ 为边数。],[Around any root, partition each of the 57 second-layer branches into $b$ blocks of size $d=56/b$ with $1<b<56$. Join branches if their matching fails to carry whole blocks to whole blocks. Let $s$ count nonisolated branches and $e$ count edges.])
#boxy[#b([定理　每个正度数 $g$ 满足],[Theorem　Every positive degree $g$ satisfies])
$ g (s-1) >= 56. $
#b([因此 $e>=29$。若 $s<57$，则 $e>=30$，且 $b>=4$ 时 $e>=33$。],[Consequently $e>=29$. If $s<57$, then $e>=30$, and $e>=33$ when $b>=4$.])]
#sub([少数分支时的代价],[The cost of a small support])
#tab((1.45fr,1fr,1fr,1fr,1fr,1fr,1fr),[$s$],[10],[11],[12],[15],[20],[29],[$g >=$],[7],[6],[6],[4],[3],[2],[$e >=$],[35],[33],[36],[30],[30],[29])
#note(b([表中仅代入乘积界。其他约束可继续排除某些参数。],[This table uses the product bound alone. Other restrictions may exclude some parameters.]))
#pagebreak()
#set text(size:b(14.8pt,14.6pt))
#set par(leading:b(1.07em,0.88em))
#top([1],[两次求和的支集不等式],[A support inequality for two sums])
#b([设 $G$ 为有限简单无向的 57 正则图，相邻点无公共邻点，不相邻的异点有唯一公共邻点。对根 $r$，记 $B_i=N(i) without {r}$，其中 $i in N(r)$。由 #prior("51")，这些分支是第二层的划分。每支独立，异支之间都有完美匹配。],[Let $G$ be a finite simple undirected 57-regular graph. Adjacent vertices have no common neighbor and distinct nonneighbors have exactly one. At root $r$ put $B_i=N(i) without {r}$ for $i in N(r)$. By #prior("51") these independent branches partition the second layer, with a perfect matching between any two.])
#sub([一般形式],[General form])
#b([设 $T subset.eq S subset.eq N(r)$。非零有理函数 $f$ 的支集包含在 $T$ 所指的各支内。另一个函数 $F$ 的支集包含在 $S$ 所指的各支内，且两者满足],[Let $T subset.eq S subset.eq N(r)$. A nonzero rational function $f$ is supported on the branches indexed by $T$. A second function $F$ is supported on those indexed by $S$. Suppose])
$ F=(A+I)f, quad A F=56 f, $
#b([其中 $A$ 为邻接矩阵。取 $x$ 使 $M=abs(f(x))$ 最大，故 $M>0$ 且 $x$ 在某个 $T$ 分支。],[where $A$ denotes adjacency. Choose $x$ maximizing $M=abs(f(x))$. Then $M>0$ and $x$ belongs to a branch of $T$.])
#b([若 $z$ 在某个 $S$ 分支，它的闭邻域在本支只含 $z$ 本身，在其余每支含一个匹配点。因此 $abs(F(z))<=abs(T)M$。在计算 $A F(x)$ 时，只需考虑 $x$ 在其余 $S$ 分支的 $abs(S)-1$ 个匹配点。它的父节点没有贡献。],[For $z$ in any branch of $S$, the closed neighborhood meets its own branch just at $z$ and each other branch at one mate. Hence $abs(F(z))<=abs(T)M$. In computing $A F(x)$, only the $abs(S)-1$ mates of $x$ in the other branches of $S$ can contribute. Its parent contributes zero.])
#boxy[$ 56 M = abs(sum_(z in N(x)) F(z)) <= (abs(S)-1) abs(T) M. $]
#b([消去 $M$ 即得结论。若等号成立，则上述每个匹配点的闭邻域中，所有来自 $T$ 的值都等于 $f(x)$。这是因为两次三角不等式和每项的最大值界都必须取等。],[Cancel $M$. At equality, for every such mate, all values from $T$ in its closed neighborhood must equal $f(x)$. Both triangle inequalities and every pointwise bound have to be tight.])
#pagebreak()
#top([2],[在失配矩阵上应用乘积界],[Applying the inequality to failures])
#b([记 $B(x)$、$C(x)$ 为点 $x$ 的分支和块，在第二层之外均取空集。方括号表示指示函数。由 #prior("60")，矩阵],[Let $B(x)$ and $C(x)$ denote the branch and block of $x$, both empty outside the second layer. Brackets denote indicators. As in #prior("60"), use])
$ P_(x y)= b[y in C(x)]-[y in B(x)], quad D=A P-P A. $
#b([若 $y in B_a$ 且 $x$ 在另一支，记两支间从 $B_a$ 出发的匹配为 $pi$。则],[If $y in B_a$ and $x$ belongs to another branch, write $pi$ for the matching from $B_a$ to that branch. Then])
$ D_(x y)/b = [x in pi(C(y))] - [x in C(pi(y))]. $
#b([所以异支对应的矩形非零恰好表示失配。支内矩形为零。根和第一层各行列也为零，因为它们只看到整支或空集，且 $P$ 在每支上和为零。],[Thus a nonzero rectangle detects precisely a failed pair. Within a branch the rectangle vanishes. Rows and columns at the root and first layer vanish too, as these vertices see whole branches or none, and $P$ sums to zero on every branch.])
#sub([一个非零列看见多少个分支],[How many branches can one column see?])
#b([设 $J$ 是全一矩阵。由 $A^2+A=56I+J$，$J P=P J=0$ 及 $J A=57J$，得],[Write $J$ for the all-ones matrix. From $A^2+A=56I+J$, $J P=P J=0$ and $J A=57J$ we obtain])
$ J D=0, quad (A+I)D = -D A, quad A(A+I)D=56D. $
#b([取 $y in B_a$ 对应的非零列 $f$。令 $T$ 为此列非零的分支集，$S$ 为所有非孤立分支的集合。$F=(A+I)f$ 为 $-D A$ 的一列，故支集位于 $S$。而 $T$ 包含在 $a$ 的失配邻集内。],[Take a nonzero column $f$ indexed by $y in B_a$. Let $T$ be the branches where that column is nonzero and $S$ all nonisolated branches. Since $F=(A+I)f$ is a column of $-D A$, it is supported on $S$. Also $T$ lies in the set of failed partners of $a$.])
#boxy[#b([每个非孤立分支都含这样的列。由第 1 节，],[Every nonisolated branch contains such a column. Section 1 gives])
$ 56 <= abs(T)(s-1) <= g(s-1). $]
#pagebreak()
#set text(size:b(14.2pt,14pt))
#set par(leading:b(0.99em,0.8em))
#top([3],[结合分块平均得到对数界],[Pair counts using block averages])
#b([令 $m$ 为最小正度。由 #prior("63")，$s>=10$。每条失配边计两次，故 $2e>=s m>=56+m$，立即得到 $e>=29$。若 $s<57$，还可使用 #prior("61") 的平均不等式。令 $q=floor(d/b)$，$H=d^2-(2q+1)d+b q(q+1)$。],[Let $m$ denote the minimum positive degree. By #prior("63"), $s>=10$. Every edge counts twice, so $2e>=s m>=56+m$, giving $e>=29$. When $s<57$ we also use the average inequality of #prior("61"). Set $q=floor(d/b)$ and $H=d^2-(2q+1)d+b q(q+1)$.])
#b([对每个 $m$，支数的下界是],[For each $m$ a lower bound on the number of branches is])
$ L_m=max(10,m+1,1+ceil(56/m),57-floor(((m-1)H)/d)). $
#b([舍去 $L_m>56$，取 $m L_m$ 的最小值。只需试 $m=1,dots,11$，更大时乘积不低于 120。表中给出最小乘积的位置和取半后向上舍入的对数界。],[Discard $L_m>56$ and minimize $m L_m$. Only $m=1,dots,11$ need testing since larger products are at least 120. The table gives minimizers and the half-products rounded up.])
#tab((1.6fr,1fr,1fr,1fr,1fr,1fr,1fr),[$b$],[2],[4],[7],[8],[14],[28],[$H$],[392],[146],[54],[42],[12],[2],[$L_m$],[15],[11],[10],[10],[54],[56],[$m$],[4],[6],[8],[9],[2],[2],[$e >=$],[30],[33],[40],[45],[54],[56])
#sub([乘积取等的候选],[Candidates for equality])
#b([若 $g(s-1)=56$，则 $g$ 整除 56，并且 $s=1+56/g$。由 $s>=10$，只剩 $g=1,2,4$。当 $g=2$ 时 $s=29$，与 $57-s<=(g-1)(d-1)<=27$ 矛盾。若 $g=4$，则 $s=15$，平均不等式要求 $H/d>=14$，仅两块情形可行。],[Equality $g(s-1)=56$ requires $g$ to divide 56 and $s=1+56/g$. Since $s>=10$, only $g=1,2,4$ remain. For $g=2$, $s=29$ contradicts $57-s<=(g-1)(d-1)<=27$. For $g=4$ we obtain $s=15$ and the average inequality requires $H/d>=14$, possible only for two blocks.])
#note(b([这些只是参数检验。还没有 57 度实例实现上述数值。],[The parameter test supplies no realizing degree-57 example.]))
#pagebreak()
#top([4],[复算与形式化范围],[Independent checks and formal scope])
#b([在 7 度霍夫曼–辛格尔顿图中，相应的乘积界为 $g(s-1)>=6$。每个根有七支，每支六点。对每种块数、每个根，程序分别检验按标号分块、从基准支复制、复制后改变一个目标支这三种分法。],[On the degree-seven Hoffman–Singleton graph the analogous bound is $g(s-1)>=6$. Each root has seven branches of size six. For both block counts and every root, the program checks three choices. It partitions by label, transports from a base branch, then separately tests a change at one target.])
#tab((1fr,1fr,1fr,1fr),[$b$],[#b([分法数],[Systems])],[#b([正元],[Positive entries])],[#b([取等正元],[At equality])],[2],[150],[31,632],[400],[3],[150],[19,720],[260])
#b([另行穷举带标记分支的等号情形。由 $g<s<=7$，只需考虑 $(4,2)$ 和 $(7,1)$ 两组 $(s,g)$。前者包含孤立支，必由该支复制而来，但所有 8,750 个复制实例均有六个非孤立分支。后者由标记支复制后仅改一支即可穷尽。两块和三块时分别计得 189,000 和 441,000 个带标记实例。],[A separate exhaustive check marks one branch at equality. Since $g<s<=7$, only $(s,g)=(4,2),(7,1)$ are possible. The first would require an isolated branch, so all partitions would be transported from it. All 8,750 transported systems have six nonisolated branches. The second is exhausted by changing one target after transport from the marked branch, giving 189,000 and 441,000 marked cases for two and three blocks.])
#sub([核验范围],[Verification])
#b([Lean 4.19.0 从图的局部条件出发。第 1 节末的取等描述及第 3 节末的候选筛选为书面推论。],[Lean 4.19.0 starts from local graph conditions. The equality description at the end of Section 1 and candidate screening in Section 3 are written corollaries.])
#tab((1fr,1.35fr),[#b([结论],[Statement])],[Lean],[#b([一般乘积界],[General inequality])],[#code("Moore.support_product")],[#b([列与分支],[Columns and branches])],[#code("Split.visible_product")#linebreak()#code("Split.degree_product")],[#b([无序对下界],[Pair counts])],[#code("Split.degree_floor")])
#note(b([背景与图的参数],[Background and parameters]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
