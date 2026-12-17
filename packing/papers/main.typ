#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三条随机捷径的四端点分离尺度#linebreak()与三点布局代价],[Four-endpoint separation and#linebreak()the cost of three-site layouts for#linebreak()stochastic shortcuts])
  set document(title:if zh {"三条随机捷径的四端点分离尺度与三点布局代价"} else {"Four-endpoint separation and the cost of three-site layouts for stochastic shortcuts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 17 日],[WORKING MANUSCRIPT   /   17 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(13.9pt,14pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(.92em,.67em),justify:true,spacing:.91em)
  show math.equation.where(block:true): set block(above:.88em,below:.88em)
  let sub(c,e)=block(above:13pt,below:6pt,inset:(top:6pt,bottom:4pt),sans(b(c,e),sz:13.5pt))
  let top(i,c,e) = block(above:0pt,below:14pt, [#sans(i,sz:17pt)#h(12pt)#sans(b(c,e),sz:17.4pt,color:deep)])
  let boxy(it)=block(width:100%,fill:rgb("#edf6f5"),stroke:(left:2.4pt+teal),inset:(x:12pt,y:10pt),above:12pt,below:12pt,it)
  let tab(_n,..items) = block(width:100%,above:12pt,below:12pt,{
    set text(size:b(11.25pt,12pt))
    table(columns:(1.9fr,1fr,1fr,1fr),inset:6pt,align:center+horizon,stroke:(x,y)=>(bottom:.45pt+linecol),fill:(x,y)=>if y==0 {rgb("#e1f0ee")},..items)
  })
  let note(body)=block(above:7pt,below:10pt,inset:(top:7pt),text(size:b(10.8pt,11.4pt),fill:teal,body))
  let ref(num,label)=link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-"+num+"-v1",text(fill:teal,label))
  [
  #sans(b([组合数学  /  随机图优化  ·  第 23 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION     ·     PAPER 23]),sz:10pt)
  #v(11pt)
  #block(width:100%,{set par(justify:false,leading:.36em); sans(title,sz:b(24pt,21.8pt),color:deep)})
  #v(4pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))

  #sub([摘要],[Abstract])
  #b([在单位区间上预先放置三条捷径。每条以相同概率 $p$ 独立开通，一旦开通即可免费通过。目标是最小化两个独立均匀点之间的期望最短距离。我们问，六个端点能否集中在三个位置附近？],[Place three shortcuts on the unit interval. Each opens independently with probability $p$ and then has zero traversal cost. We minimize the expected shortest distance between two independent uniform points. Can the six endpoints concentrate near just three sites?])
  #boxy[
    #b([*主定理*　对每个 $0<p<=1$，若布局的代价不超过最优值加 $p^3/4000$，则能从六个端点中选出四个，按位置排列后，相邻间距均严格大于],[*Main theorem.* For every $0<p<=1$, any layout within $p^3/4000$ of the minimum admits four endpoints whose successive gaps, in increasing order, all exceed])
    $ p / 100000. $
    #b([对精确最优布局，此间距的最佳保证为 $Theta(p)$。将端点限制在至多三个位置，最小代价会增加 $Theta(p^3)$。两项阶数均指 $p$ 趋于零时。],[For exact minimizers the largest attainable minimum gap has order $Theta(p)$. Restriction to at most three sites raises the optimum by $Theta(p^3)$. Both orders refer to $p$ tending to zero.])
  ]
  #image("split.svg",width:100%)
  #note(b([图 1　将重复的端点 $x$ 拆成 $x-t$ 与 $x+t$。图中橙色虚线与绿色实线代表两条独立开通的捷径。],[Figure 1. Splitting a repeated leaf $x$ into $x-t$ and $x+t$. Two independent labels may have identical endpoints. The arcs are schematic.]))
  #b([有限路径上，若 $n p^2>=180000$，最优布局中四个端点的相邻间距可同时超过 $n p/100000$。证明采用显式比较、重合端点拆分和对称扰动。主要不等式及有限转移均经 Lean 4 核验。],[For a finite path, $n p^2>=180000$ suffices for successive gaps above $n p/100000$ in an optimum. The proof combines explicit competitors, splitting and reflection. Lean 4 verifies the bounds and the finite transfer.])

  #pagebreak()
  #top([01],[模型与三个结论],[Model and three results])
  #b([布局 $u$ 由三对带标签的端点 $(a_i,b_i)$ 构成，$0<=a_i<=b_i<=1$。允许端点重合、重复边与自环。沿线行走按长度计费。开通的捷径双向免费，关闭的捷径不可用。设 $D_A$ 为恰好开通标签集 $A$ 后的最短路距离在单位正方形上的积分。],[A layout $u$ consists of three labelled pairs $(a_i,b_i)$ with $0<=a_i<=b_i<=1$. Coincident endpoints, repeated edges and loops are allowed. Walking costs length. Open edges are free in both directions and closed edges are unavailable. Write $D_A$ for the integral over the unit square of the shortest distance with precisely the labels in $A$ open.])
  $ S=sum_(|A|=1) D_A , quad T=sum_(|A|=2) D_A , quad U=D_{1,2,3}. $
  #b([令 $q=1-p$。空状态积分为 $1/3$。按开通标签数展开得到],[Put $q=1-p$. The empty state contributes the integral $1/3$. Conditioning on the active set gives])
  $ E_(p)(u)=q^3/3 + p(q^2 S + p q T + p^2 U). $ <expansion>
  #b([记 $m_p$ 为所有布局的最小代价，$m_p^((3))$ 为使用至多三个端点位置时的下确界。紧性和连续性保证前者取到。记 $rho(u)$ 为从六个端点中选四个时，相邻最小间距的最大值。若不同位置不足四个，则取零。],[Let $m_p$ be the minimum cost and $m_p^((3))$ the infimum over layouts with at most three endpoint sites. Compactness and continuity give the unrestricted minimum. Let $rho(u)$ maximize the least successive gap over choices of four endpoints. It is zero if there are fewer than four distinct sites.])
  #sub([定理 A　三个位置的代价],[Theorem A. Cost of three sites])
  $ p^3/1000 <= m_p^((3))-m_p <= 96p^3. $
  #sub([定理 B　四端点分离],[Theorem B. Four separated endpoints])
  $ E_(p)(u)<=m_p+p^3/4000 quad ==> quad rho(u)>p/100000. $
  #b([若 $u$ 精确最优，还有 $rho(u)<=384p$。],[An exact minimizer also satisfies $rho(u)<=384p$.])
  #sub([定理 C　有限路径],[Theorem C. Finite paths])
  #b([在 $n$ 点路径上添加三条互不相同的单位长度非边。若 $n p^2>=180000$，则任一最优布局中有四个端点，相邻的原路径距离均大于 $n p/100000$。第 8 节给出近优版本。],[Add three distinct unit-length nonedges to an $n$-vertex path. If $n p^2>=180000$, every optimum has four endpoints separated successively by more than $n p/100000$ path edges. Section 8 gives a version with tolerance.])

  #pagebreak()
  #top([02],[把每个状态写成距离代价],[Costs of the open states])
  #b([先记录后文会反复使用的两个三次多项式。若 $a<=x<=y$，定义],[We use two cubics throughout. For $a<=x<=y$ define])
  $ L(s)=s^2-2s^3/3, quad G(s)=s^2/2-s^3/4, $
  $ J(a,x)=L(a)+G(x-a)+L(1-x), $
  $ F(a,x,y)=L(a)+G(x-a)+G(y-x)+L(1-y). $
  #b([将 $a,x$ 两点免费连通时，代价为 $J$。三点免费连通时代价为 $F$。证明可将连通的点视为同一点。长 $s$ 的尾段内两点距离积分为 $s^3/3$，跨段时它贡献 $2(1-s)s^2/2$，合计 $L(s)$。中间段闭合成环，段内积分为 $s^3/4$，跨段贡献 $2(1-s)s^2/4$，合计 $G(s)$。],[Identifying $a,x$ costs $J$. Identifying all three costs $F$. To see this, contract the connected sites to a point. A tail of length $s$ contributes $s^3/3$ from pairs inside it and $2(1-s)s^2/2$ from its share of cross terms, giving $L(s)$. An internal segment becomes a circle, contributing $s^3/4$ internally and $2(1-s)s^2/4$ across segments, giving $G(s)$.])
  #sub([两个通用下界],[Two universal lower bounds])
  #b([第 XVII 篇的单边及三点估计给出],[The one-edge and three-site estimates of Paper XVII give])
  $ J >= j = 0.19526, quad F >= h = 0.14155. $
  #b([固定跨度 $s=x-a$ 时，单边代价可写为下式，其中偏离中心的代价非负。居中后求导，最优跨度为 $2-sqrt(2)$。 ],[For span $s=x-a$, the centering penalty is nonnegative. Differentiation at the center gives the optimal span $2-sqrt(2)$.])
  $ J(a,x)=1/3-s(1-s)/2-s^3/12+s(a+x-1)^2/2. $
  #b([三点下界可令 $s=a+1-y$，两侧尾段等长且两内段等长时最小。此时],[For the three-site bound fix $s=a+1-y$. Equal tails and equal inner lengths minimize the sum, yielding])
  $ F >= (-5s^3+27s^2-15s+9)/48. $
  #b([该式在 $s=(9-2sqrt(14))/5$ 取最小值。等分结论由两对三次式在各自中点展开得到，平方项系数分别为 $2(1-s)$ 与 $(1+3s)/4$。因此，若六个端点至多占三处，将三处全部连通只会缩短距离，从而 $U>=h$ 且 $T>=3U$。],[The minimum occurs at $s=(9-2sqrt(14))/5$. Expanding the pairs of cubics at their respective means gives nonnegative square coefficients $2(1-s)$ and $(1+3s)/4$. Thus, for any three-site support, connecting all sites can only shorten distances, so $U>=h$ and $T>=3U$.])
  #note(b([第 XVII 篇中的相关引理为 one_num17、three17 与 low_num17。下文所有有限小数均按精确有理数使用。],[The imported bounds are one_num17, three17 and low_num17. All terminating decimals used as bounds are exact rationals.]))

  #pagebreak()
  #top([03],[至多三个位置的分类],[Classifying three-site supports])
  #b([选定四个位置 $a<b<c<d$，用三条边 $(a,c),(a,d),(b,d)$ 作为比较布局。下表为状态和的上界。第 9 节给出复算方法。],[Use the edges $(a,c),(a,d),(b,d)$ at four sites $a<b<c<d$ as competitors. The bounds below are rounded upward. Section 9 explains how to reproduce them.])
  #tab(4,[$(a,b,c,d)$],[$S$],[$T$],[$U$],
    [$(.15,.35,.62,.85)$],[0.62030],[0.46290],[0.11350],
    [$(.174771,.281289,.681191,.832689)$],[0.59914],[0.49181],[0.13181])
  #b([称两行为 $V$ 和 $W$。对任意候选 $u$，将 $E_(p)(u)-E_(p)(V)$ 除以 $p$，所得差额记为 $Delta$。目标为 $Delta>=p^2/1000$。],[Call the rows $V$ and $W$. For a candidate $u$ put $Delta=(E_(p)(u)-E_(p)(V))/p$. We seek $Delta>=p^2/1000$.])
  #sub([情形一　两个跨度内部不交],[Case 1. Spans with disjoint interiors])
  #b([若有 $b_i<=a_j$，允许 $i=j$，则 $S>=0.67014$。若有自环，单边代价已达 $1/3$，再加另外两条边即足够。否则两条边必在中点位置相接，记三处为 $a<b<c$。由 $L(b)+L(1-b)=1/3$，有 $J(a,b)+J(b,c)=1/3+F(a,b,c)$。再加第三条边的下界 $j$。于是],[If $b_i<=a_j$, allowing $i=j$, then $S>=0.67014$. A loop costs $1/3$, so this follows at once if any loop occurs. Otherwise two edges must touch at the middle of three sites $a<b<c$. Since $L(b)+L(1-b)=1/3$, we get $J(a,b)+J(b,c)=1/3+F(a,b,c)$. Add the third lower bound $j$. Thus])
  $ Delta >= .04984q^2-.03825p q+.02805p^2 >= .001p^2. $
  #b([最后一步可减去 $.04984(q-.4p)^2$ 后逐项比较。],[Subtract $.04984(q-.4p)^2$ and compare coefficients.])
  #sub([情形二　左端点都在右端点之前],[Case 2. All left endpoints precede all right endpoints])
  #b([三处位置中，至少一侧只有一个位置。必要时反射路径并重新编号，可写成 $(a,x),(a,x),(a,y)$，其中 $a<=min(x,y)$。令 $H=F(a,min(x,y),max(x,y))$，则],[Among three sites at least one side is a singleton. Reflect and relabel as needed to obtain $(a,x),(a,x),(a,y)$ with $a<=min(x,y)$. Put $H=F(a,min(x,y),max(x,y))$. Then])
  $ S=2J(a,x)+J(a,y), quad T=J(a,x)+2H, quad U=H. $
  #b([若 $S>=.62772$，三个差额项的系数至少为 $0,.01546,.02805$。若 $p>=1/2$，由 $S>=3j$ 和 $q<=p$，差额至少为 $-.03452q^2+.01546p q+.02805p^2 >=.00899p^2$。剩余情况用局部拆分处理。],[When $S>=.62772$ the three coefficients are at least $0,.01546,.02805$. When $p>=1/2$, use $S>=3j$ and $q<=p$ to get $Delta>=-.03452q^2+.01546p q+.02805p^2 >=.00899p^2$. We handle the remaining case by splitting.])

  #note(b([这里的两条重复边有不同的开通标签。它们同时开通时只提供一次连接，恰好一条开通时也提供同一次连接，所以 $T$ 中会出现一项单边代价。],[Repeated edges have distinct labels. When both open they provide the same connection as either one alone. This accounts for the single cost in $T$.]))

  #pagebreak()
  #top([04],[拆开重合的端点],[Splitting a repeated leaf])
  #b([现设 $0<p<=1/2$ 且 $S<.62772$。因 $J(a,y)>=j$，有 $J(a,x)<=.21623$。于是],[Assume $0<p<=1/2$ and $S<.62772$. Since $J(a,y)>=j$, we have $J(a,x)<=.21623$. Consequently])
  $ x-a>=.30, quad x<=.98. $
  #b([第一式由第 2 节单边居中公式在 $0<=s<=.30$ 的下界得到。为证第二式，注意 $0<=G'(s)<=1/3$ 且],[The first bound follows by minimizing the centered cost on $0<=s<=.30$. For the second, use $0<=G'(s)<=1/3$ on the unit interval and])
  $ J(a,1)=17/75+(7-5a)(5a-1)^2/300. $
  #b([故 $J(a,x)>=17/75-(1-x)/3$。令 $t=p/50$，将两条重复边的末端改为 $x-t,x+t$，保留第三条边。以下略写 $J(x)=J(a,x)$，用 $H(x,y)$ 表示叶端按大小排序后的三点代价。],[Hence $J(a,x)>=17/75-(1-x)/3$. Set $t=p/50$ and move the two repeated leaves to $x-t,x+t$, keeping the third edge unchanged. Write $J(x)=J(a,x)$ and let $H(x,y)$ denote the three-site cost after sorting the leaves.])
  #sub([跨过第三个端点时的处理],[When a leaf passes the third site])
  #b([即使 $x>y$，也按原多项式定义 $F(a,x,y)$。实际代价等于两种代入顺序中较小的一项。理由是 $x<=y$ 时，$G(x-a)<=G(y-a)$、$G(y-x)<=G(x-y)$、$L(1-y)<=L(1-x)$。],[Evaluate the polynomial $F(a,x,y)$ even for $x>y$. The true cost is the smaller of the two polynomials obtained by swapping the leaves. Indeed for $x<=y$, we have $G(x-a)<=G(y-a)$, $G(y-x)<=G(x-y)$ and $L(1-y)<=L(1-x)$.])
  #boxy[
    $ J(x-t)+J(x+t)<=2J(x)+3t^2, $
    $ H(x-t,y)+H(x+t,y)<=2H(x,y)+3t^2. $
  ]
  #b([固定在 $x$ 处较小的多项式，向两侧代入即可得到上界。三次多项式的对称二阶差恰为 $t^2$ 乘中心处的二阶导数。对 $J$ 该导数至多为 $1+2$，对 $F$ 按变量所在位置至多为 $1+1$ 或 $1+2$。],[Use the minimizing polynomial at $x$ on both sides for an upper bound. A cubic has central second difference equal to $t^2$ times its second derivative at the center. The second derivative bound for $J$ is $1+2$. For $F$ it is $1+1$ or $1+2$, depending on the position of the moving leaf.])

  #note(b([若 $x=y$，两种多项式在中心处相等，可以任选一个作为上界。这涵盖三条边完全重合的情形，无需假设第三条边与重复边之间存在正的间隔。],[At $x=y$ the two polynomials agree at the center. Either one supplies the bound. This also covers three identical edges without imposing any positive clearance from the third leaf.]))

  #pagebreak()
  #top([05],[为什么拆分会带来收益],[Why splitting improves the cost])
  #b([两个重复标签都开通时，拆分后两叶之间多出一段长 $2t$ 的内段，其代价至多 $2t^2$。原有内段和右尾段都缩短了 $t$。在 $[.30,1]$ 上 $G'(s)=s-3s^2/4>=.23$，且 $L'(s)>=0$。在原长度处展开，利用 $G''<=1$ 与 $L''<=2$，得到],[With both repeated labels open, splitting creates a new internal interval of length $2t$ at cost at most $2t^2$. The old inner interval and right tail each shrink by $t$. On $[.30,1]$ we have $G'(s)=s-3s^2/4>=.23$, and $L'(s)>=0$ on $[0,1]$. Expand at the original lengths using $G''<=1$ and $L''<=2$ to obtain])
  $ H(x-t,x+t)<=J(x)-.23t+4t^2. $
  #b([令撇号表示拆分后的量。三个开通层次的变化满足],[Primes denote the split layout. The three state sums satisfy])
  #tab(4,[#b([开通标签数],[Open labels])],[#b([一次项],[Linear])],[#b([二次项],[Quadratic])],[#b([变化量],[Change])],
    [1],[$0$],[$3t^2$],[$S'-S$],
    [2],[$-.23t$],[$7t^2$],[$T'-T$],
    [3],[$0$],[$2t^2$],[$U'-U$])
  #b([表中每行的上界是中间两列之和。最后一行用到，三条边全开时代价不超过分别删去两个拆分标签之一所得代价的平均值。按第 1 节的权重相加，得],[Add the two middle columns for each upper bound. For the last row, the all-open cost is at most the average after deleting either one of the split labels. Weighting the rows as in Section 1 gives])
  $ (E_(p)(u)-E_(p)(u'))/p >= .23p q t - (3q^2+7p q+2p^2)t^2. $
  #b([因 $q>=1/2$ 且 $3+p-2p^2<=25/8$，代入 $t=p/50$，右侧至少为 $.00105p^2$。这就证明了定理 A 的下界。],[Since $q>=1/2$ and $3+p-2p^2<=25/8$, substitution of $t=p/50$ gives at least $.00105p^2$. This proves the lower bound of Theorem A.])
  #sub([一次项如何保留下来],[The surviving linear term])
  #b([在单边开通层，两次方向相反的位移使一次项抵消。两边开通层有三种情况，其中两种包含第三条边，这两种情况的一次项也抵消。唯有两条重复边同时开通、第三条关闭时，原来同一个位置变成两个，得到上面的线性节省。],[In the single-open layer the displacements cancel to first order. Two of the three double-open states use the third edge, so their linear terms cancel as well. The remaining state opens the repeated pair alone. It turns one site into two and provides the linear saving above.])
  #note(b([收益的来源是两条重复捷径同时开通。同时开通的概率为 $p^2$，拆分距离与 $p$ 成正比，合起来给出三次量级。],[The key saving occurs when both repeated edges open. That event has probability $p^2$ and the displacement is proportional to $p$, producing the cubic scale.]))

  #pagebreak()
  #top([06],[从三个位置到三个短区间],[From three sites to three short intervals])
  #b([令 $r=p/100000$。假设 $rho(u)<=r$。从最左端点开始，将它和右侧距离不超过 $r$ 的所有端点归为一组。在剩余端点上重复。若有第四组，四个起点已经满足要求。因此至多需要三组。把每组移到其起点，得到布局 $v$。这一操作保持顺序，各端点移动不超过 $r$。],[Set $r=p/100000$ and suppose $rho(u)<=r$. Start at the leftmost endpoint and group it with every point within $r$ to its right. Repeat on the remaining points. A fourth group would already give four separated starting points. Snap each group to its start to obtain a three-site layout $v$. Order is preserved and no endpoint moves by more than $r$.])
  #boxy[
    #b([若 $E_(p)(u)<=m_p+p^3/4000$，由定理 A 得],[If $E_(p)(u)<=m_p+p^3/4000$, Theorem A gives])
    $ E_(p)(v)-E_(p)(u)>=3p^3/4000. $
  ]
  #b([含 $k$ 条开通捷径的最短路可取为每条捷径最多使用一次。用移动后的捷径模拟原路，至多增加 $2k r$。反向也成立。故 $|E_(p)(v)-E_(p)(u)|<=6p r$。若 $p>=1/12$，该式与上式矛盾。],[A shortest route with $k$ open shortcuts need use each at most once. Following it with the displaced edges costs at most $2k r$ extra. Reverse the comparison for the other direction. Thus $|E_(p)(v)-E_(p)(u)|<=6p r$, contradicting the displayed inequality for $p>=1/12$.])
  #note(b([当 $p$ 很小时，直接估计的误差与 $p^2$ 同阶，超过要保留的 $p^3$ 量级。第 7 节只对单条开通时的代价作二阶估计，其余状态已有至少两次开通的概率因子。],[For small $p$, the direct error is of order $p^2$, too large for the cubic gap. Section 7 needs a second-order estimate only in the single-open layer. The other states already carry at least two powers of $p$.]))
  #sub([小概率下的第一种情形],[First case at small probability])
  #b([设 $p<=1/12$。有 $U(u)>=U(v)-6r>=.1415$，且 $T(u)>=3U(u)$。若 $S(u)>=.60675$，使用第 3 节的第二个比较布局 $W$，得到],[Suppose $p<=1/12$. We have $U(u)>=U(v)-6r>=.1415$ and $T(u)>=3U(u)$. If $S(u)>=.60675$, compare with the second layout $W$ from Section 3 to obtain])
  $ (E_(p)(u)-E_(p)(W))/p >= .00761q^2-.06731p q+.00969p^2. $
  #b([因 $q>=11p$，右侧至少为 $.001p^2$，与近优假设矛盾。剩下 $S(u)<=.60675$ 的情形。此时逐条捷径的代价均不超过 $.60675-2j=.21623$，可以对压缩操作作反向扰动。],[As $q>=11p$, the right side is at least $.001p^2$, contradicting near-optimality. It remains to consider $S(u)<=.60675$. Every single cost is now at most $.60675-2j=.21623$, allowing an opposite displacement.])

  #pagebreak()
  #top([07],[对称扰动与阶数上界],[Reflection and matching orders])
  #b([由第 4 节的边界估计及左右反射，$u$ 的每条边满足 $a>=.02$、$b<=.98$、$b-a>=.30$。因此逐坐标定义的 $w=2u-v$ 仍是合法连续布局。],[By Section 4 and left-right reflection, each edge in $u$ satisfies $a>=.02$, $b<=.98$ and $b-a>=.30$. The coordinatewise reflection $w=2u-v$ is therefore feasible.])
  $ S(v)+S(w)-2S(u)<=24r^2. $
  #b([每条边的两个尾段各贡献至多 $2r^2$，跨度变化至多 $2r$，内段贡献至多 $4r^2$。对另外两层，分别沿用第 6 节的距离界，得],[For each edge, the two tails contribute at most $2r^2$ each, and the span changes by at most $2r$, contributing at most $4r^2$. For the other two layers apply the distance bound of Section 6 to each displacement. Thus])
  $ E_(p)(v)+E_(p)(w)-2E_(p)(u) <= 24p q^2 r^2 + 24p^2 q r + 12p^3 r $
  $ <= p^3/4000. $
  #b([但 $E_(p)(w)>=m_p$，第 6 节给出左侧至少为 $2p^3/4000$。矛盾证明了定理 B 的下界。],[Yet $E_(p)(w)>=m_p$, so Section 6 bounds the left side below by $2p^3/4000$. This proves the lower bound of Theorem B.])
  #sub([两项上界],[Upper bounds for both orders])
  #b([令 $u_0$ 为最优单边重复三次的布局。记 $R$ 为六个端点与 $u_0$ 对应端点的绝对偏差之和。第 X 篇的单边二次下界和开通状态移动界给出],[Let $u_0$ repeat the optimal single edge three times. Write $R$ for the sum of the six absolute coordinate deviations from $u_0$. The single-edge quadratic bound and state motion estimate of Paper X give])
  $ E_(p)(u)-E_(p)(u_0) >= p q^2 R^2/24-p^2(2-p)R. $
  #b([具体地，若第 $i$ 条边的两端总偏差为 $R_i$，则单边代价超额至少为 $R_i^2/8$（第 X 篇，coercive）。三项相加至少为 $R^2/24$。其余两层的代价和至多分别减少 $2R$ 和 $R$，因为每个标签在两种双开状态和一种全开状态出现。],[Indeed, if $R_i$ is the sum of the two endpoint deviations of edge $i$, its excess single cost is at least $R_i^2/8$ (Paper X, coercive). The three contributions sum to at least $R^2/24$. The remaining sums decrease by at most $2R$ and $R$, since each label occurs in two pairs and in the full set.])
  #b([若 $p<=1/2$，配方得下界 $-96p^3$。对最优 $u$，左侧非正，故 $R<=192p$。若 $p>=1/2$，直接用 $R<=6$ 即得同样两界。因 $u_0$ 只用两处，定理 A 得证。任选四个端点，其中至少两个对应同一参考位置，距离不超过 $2R$。定理 B 得证。],[For $p<=1/2$, completing the square gives $-96p^3$. At an optimum the left side is nonpositive, forcing $R<=192p$. For $p>=1/2$ use $R<=6$ for both bounds. Since $u_0$ uses only two sites this proves Theorem A. Any four endpoints contain two assigned to the same reference site, at distance at most $2R$. This finishes Theorem B.])

  #pagebreak()
  #top([08],[有限路径上的间距],[Spacing on the finite path])
  #b([顶点编号 $0,...,n-1$。每条路径边恒开，三条捷径为不同非边，所有边长度均为一。用 $V_p$ 表示所有有序点对的期望距离之和除以 $n^3$。精确最优解与无序点对距离和的最优解相同。令 $hat(u)$ 表示各端点编号除以 $n$ 后的布局。],[Use vertices $0,...,n-1$. Path edges are permanent, shortcuts are distinct nonedges, and all lengths are one. Normalize the expected sum of ordered pair distances by $n^3$ to define $V_p$. This preserves the exact minimizers for unordered sums. Write $hat(u)$ for the layout with indices divided by $n$.])
  #boxy[
    #b([*定理 C 的近优版本*　设 $n>=5$，且 $V_(p)(u)$ 超过有限最小值至多 $epsilon$。若],[*Theorem C with tolerance.* Suppose $n>=5$ and $V_(p)(u)$ is within $epsilon$ of the finite minimum. If])
    $ 45p/n+epsilon<=p^3/4000, $
    #b([则存在四个端点编号 $i_1<i_2<i_3<i_4$，均满足 $i_(j+1)-i_j>n p/100000$，其中 $j=1,2,3$。],[there are four endpoint indices $i_1<i_2<i_3<i_4$ with $i_(j+1)-i_j>n p/100000$ for $j=1,2,3$.])
  ]
  #sub([证明],[Proof])
  #b([对任意连续布局，将每对端点 $(a,b)$ 映到四个备选位置对。左端编号取 $floor((n-5)a)+i$，$i in {0,1}$，右端取 $floor((n-5)b)+j$，$j in {3,4}$。依次避开已用的边即可。坐标误差至多 $6/n$，移动损失至多 $36p/n$。],[Round each continuum pair $(a,b)$ to one of four choices. Use $floor((n-5)a)+i$ with $i in {0,1}$ on the left and $floor((n-5)b)+j$ with $j in {3,4}$ on the right. Avoid previously selected edges in turn. Coordinate errors are at most $6/n$, costing at most $36p/n$.])
  #b([比较两个网格布局，空状态误差抵消。开通 $k>=1$ 条时，每个布局的积分离散误差至多 $1/n$，捷径通行费使成本增加至多 $k/n$。对差值只需计一次通行费，总误差至多 $(2+k)/n<=3k/n$。取期望再加舍入损失，得],[In comparing two grid layouts, empty-state errors cancel. For $k>=1$ open edges each quadrature costs at most $1/n$, and positive tolls add at most $k/n$. A difference needs the toll correction on one side only, giving $(2+k)/n<=3k/n$. Taking expectations and adding the rounding loss gives])
  $ E_(p)(hat(u)) <= m_p+45p/n+epsilon. $
  #b([应用定理 B，乘以 $n$。令 $epsilon=0$ 即得定理 C。],[Apply Theorem B and multiply by $n$. Set $epsilon=0$ for Theorem C.])
  #sub([积分误差为何至多为 $1/n$],[Why the quadrature error is at most $1/n$])
  #b([把两个独立均匀点分别移到它们所在网格小区间的左端。每点平均移动 $1/(2n)$。最短距离的绝对变化至多为两点移动量之和，因为可以先后沿原路径补足首尾两段。],[Round the two independent uniform points down to the left ends of their mesh intervals. The expected shift of each point is $1/(2n)$. The absolute change in distance is at most the sum of the two shifts, by walking along the original path at either end.])

  #pagebreak()
  #top([09],[比较布局的独立复算],[Independent check of the competitors])
  #b([两个比较布局的精确状态代价由随稿程序重新计算。表中为第 3 节的 $V$。编号 1、2、3 依次指 $(a,c),(a,d),(b,d)$。],[The accompanying program recomputes both competitors. The table gives exact costs for $V$ of Section 3. Labels 1, 2, 3 denote $(a,c),(a,d),(b,d)$ in that order.])
  #tab(4,[#b([开通集],[Open set])],[$D_A$],[#b([开通集],[Open set])],[$D_A$],
    [$emptyset$],[$1/3$],[$ {1,2} $],[$59361/400000$],
    [$ {1} $],[$510151/2400000$],[$ {1,3} $],[$64859/400000$],
    [$ {2} $],[$799/4000$],[$ {2,3} $],[$609/4000$],
    [$ {3} $],[$499/2400$],[$ {1,2,3} $],[$363/3200$])
  #b([对每个开通集，先在站点上做全点对最短路计算，记结果为 $d(i,j)$。把单位正方形沿站点横纵坐标切开。在 $x<=y$ 的每个小块上，点对距离为],[For each active set compute the matrix $d(i,j)$ of shortest distances on the sites. Cut the unit square at the site coordinates in both axes. On the part $x<=y$ of each cell the distance is])
  $ min(y-x, min_(i,j) (|x-i|+d(i,j)+|y-j|)). $
  #b([绝对值在每个小块内符号固定。相同斜率只保留最低截距，用半平面裁剪求出每个仿射函数取最小值的多边形。逐三角形积分，利用对称性乘二。全过程用分数运算，另检查每个状态的多边形总面积为 $1/2$。],[Absolute-value signs are fixed within a cell. Keep the lowest intercept for each slope. Clip by half-planes to obtain the polygon where each affine form is minimal. Integrate over triangles and double by symmetry. Rational arithmetic also checks that the polygons cover area $1/2$ in each state.])
  #boxy[
    #b([对 $V$，将同一开通层的分数相加可得],[For $V$, summing the fractions within each layer gives])
    $ S=1488551/2400000, quad T=1157/2500, quad U=363/3200. $
    #b([其中双开状态 $ {1,3} $ 使用两条交叉捷径。对 $W$ 的逐项分数见随稿文件 #raw("checks/audit.txt")。],[State $ {1,3} $ uses two crossing edges. The exact fractions for $W$ are listed in #raw("checks/audit.txt").])
  ]
  #sub([结果如何使用],[How to read the bound])
  #b([以 $p=1/4$ 为例，定理 C 的充分门槛是 $n=2880000$。恰在此门槛处，间距严格大于 $7.2$，故至少为 8 条路径边。这个例子说明界的保守程度。第 XXII 篇在接近必开时可能给出更好的有限界。],[For $p=1/4$, Theorem C suffices from $n=2880000$. At that threshold the gaps exceed $7.2$, hence contain at least eight path edges. This illustrates the conservative constants. Paper XXII can give a better finite estimate for availability near one.])

  #pagebreak()
  #top([10],[形式化范围与前序工作],[Formal scope and earlier work])
  #b([Lean 4.19.0 与 Mathlib v4.19.0 核验了连续最优值比较、端点选取、近优容差和有限路径转移。$rho$ 在形式化中用“四端点存在”的谓词表示。定理 A 用对所有三点布局的下界和一个具体上界见证表示。],[Lean 4.19.0 and Mathlib v4.19.0 verify the cost comparisons, endpoint selection, near-optimal tolerance and finite transfer. The formal statement for $rho$ uses existence of four endpoints. Theorem A uses a universal lower bound and a concrete witness for the upper bound.])
  #block(fill:rgb("#f2f6f7"),width:100%,inset:10pt,{
    set text(size:10.3pt)
    raw("A     support_loss23   cost_order23\nB     packing23        sharp_packing23\nC     finite_near23    finite_packing23\n\nlake exe cache get\nlake env python3 verify.py --jobs 4\npython3 checks/audit.py",block:true)
  })
  #b([完整构建含 152 个模块，其中 10 个为本篇新增。281 份公理报告覆盖 269 个不同声明。独立积分程序与文稿排版在证明核之外。],[The build contains 152 modules, including ten new ones. The 281 axiom reports cover 269 distinct declarations. The independent integration program and typeset exposition sit outside the proof kernel.])
  #sub([本系列引用与范围],[References within this series])
  #block({
    set text(size:b(12.4pt,12.6pt))
    set par(justify:false,leading:.6em)
    [Z. Zhang (2026). _Stochastic Shortcuts on a Path_. #b([下列链接指向各篇固定版本。],[The following links lead to versioned manuscripts.])

    #ref("09",[IX]) · #ref("10",[X])  #b([连续极限、空状态抵消与单边二次下界。],[Continuum limit, cancellation of the empty state and single-edge coercivity.])

    #ref("15",[XV]) · #ref("17",[XVII])  #b([四点比较布局、状态多项式与三点下界。],[Four-site competitors, state polynomials and the three-site bound.])

    #ref("22",[XXII])  #b([高开通概率下的有限端点分离。本文给出全概率尺度，未确定最优常数，也未分类全部最优布局。],[Finite separation at high availability. The present bounds cover all positive probabilities. Optimal constants and a full classification remain open here.])]
  })
  #sub([还缺少什么],[What remains to determine])
  #b([下一步可固定只有三个位置的约束，精确优化重复边及第三条边在低开通概率下的位置。若能确定三点代价超额除以 $p^3$ 的极限，就能把本文的量级估计推进到首项系数。],[A next step is to optimize the repeated edge and the third leaf under the three-site restriction at low availability. Determining the limit of the excess cost divided by $p^3$ would give the leading coefficient behind Theorem A.])
  #note(b([Zijia Zhang 发起并指导本项目。ChatGPT 协助选题、数学推导、Lean 证明、计算、插图和双语写作。研究工作稿，未经同行评审，不主张文献优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with formulation, derivations, Lean proofs, computation, illustration and bilingual writing. Working manuscript without peer review or a claim of priority.]))

  ]
}
