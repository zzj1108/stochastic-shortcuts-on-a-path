#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([路径上随机捷径的替换判据#linebreak()与最优端点分离界],[Exchange bounds and endpoint#linebreak()separation for stochastic shortcuts#linebreak()on a path])
  set document(title:if zh {"路径上随机捷径的替换判据与最优端点分离界"} else {"Exchange bounds and endpoint separation for stochastic shortcuts on a path"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXII  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 17 日],[WORKING MANUSCRIPT   /   17 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(13.9pt,14pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(.89em,.67em),justify:true,spacing:.9em)
  show math.equation.where(block:true): set block(above:.88em,below:.88em)
  let sub(c,e)=block(above:13pt,below:6pt,inset:(top:6pt,bottom:4pt),sans(b(c,e),sz:13.5pt))
  let top(i,c,e) = block(above:0pt,below:14pt, [#sans(i,sz:17pt)#h(12pt)#sans(b(c,e),sz:17.4pt,color:deep)])
  let boxy(it)=block(width:100%,fill:rgb("#edf6f5"),stroke:(left:2.4pt+teal),inset:(x:12pt,y:10pt),above:12pt,below:12pt,it)
  let tab(n,..items) = block(width:100%,above:12pt,below:12pt,{
    set text(size:b(11.25pt,12pt))
    table(columns:n,inset:6pt,align:center+horizon,stroke:(x,y)=>(bottom:.45pt+linecol),fill:(x,y)=>if y==0 {rgb("#e1f0ee")},..items)
  })
  let note(body)=block(above:7pt,below:10pt,inset:(top:7pt),text(size:b(10.8pt,11.4pt),fill:teal,body))
  let ref(num,label)=link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-"+num+"-v1",text(fill:teal,label))
  [
  #sans(b([组合数学  /  随机图优化  ·  第 22 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION     ·     PAPER 22]),sz:10pt)
  #v(11pt)
  #block(width:100%,{set par(justify:false,leading:.36em); sans(title,sz:b(25pt,24pt),color:deep)})
  #v(4pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #v(8pt)
  #sub([摘要],[Abstract])
  #b([如果两种随机捷径布局会互相反超，怎样判断另一种布局是否能始终胜过它们？我们给出一个只需替换一条边的检验。它比较这条边开通时的额外收益。在最强的情形下，替换对其他边的每一种开通状态都严格有利。],[When two layouts exchange rank, can a different layout defeat them throughout the probability range? We give a test based on changing a single shortcut. It compares the extra distance saved when that edge opens. In its strongest form, the replacement improves every active state, regardless of which other edges open.])
  #boxy[
    #b([设路径有 $n>=7$ 个顶点，三条单位长度捷径分别以同一概率 $0<p<=1$ 独立开通。若布局使所有无序点对的期望距离之和最小，每条捷径在原路径上跨过的边数 $h$ 都满足],[On a path of order $n>=7$, let three unit shortcuts open independently with common probability $0<p<=1$. In a layout minimizing the expected sum of distances over unordered vertex pairs, the span $h$ of every shortcut satisfies])
    $ 98h>n+89. $
    #b([若 $n>=106$，任一跨度为 2 的捷径都有一条固定替代边，只要该边开通就能严格改善布局。],[For $n>=106$, every span-two shortcut admits a fixed replacement that strictly improves all states in which that slot opens.])
  ]
  #b([此外，若非负整数 $w$ 满足],[Furthermore, if a nonnegative integer $w$ satisfies])
  $ (98p-97)n>=294w+107, $
  #b([则可从六个端点中选出四个，按位置排列后相邻间距都大于 $w$。对固定的 $p>97/98$，这保证了随 $n$ 线性增长的间距。],[four of the six endpoints can be chosen with every successive gap greater than $w$. This guarantees linear separation for each fixed $p>97/98$ as $n$ grows.])
  #v(4pt)
  #b([证明的起点适用于任意捷径数。给定少于 $k$ 条背景边，将路径划出 $k$ 个等长整段，至少一段在所有开通状态下都保持内部距离。它让替换判据也能处理相关开通。],[The underlying construction works for any budget. Given fewer than $k$ background edges, one of $k$ consecutive equal blocks preserves all internal distances in every state. This also yields an exchange test for correlated availability.])
  #note(b([关键词　图增广，距离和，随机捷径，等距子路径，Lean 4],[Keywords  ·  Graph augmentation, Wiener index, stochastic shortcuts, isometric subpaths, Lean 4]))
  #pagebreak()
  #top("01",[始终保持原距离的一段路径],[A block that stays isometric])
  #b([原路径有顶点 $0,dots,n-1$，所有原边始终可用。捷径是连接不相邻顶点的无向单位边。对背景捷径集合 $B$ 和开通子集 $F subset.eq B$，记当前距离为 $d_F$。称一段路径等距，若其中每对顶点间的当前距离仍为原路径距离。],[The path on $0,dots,n-1$ has permanent unit edges. Shortcuts are distinct undirected unit nonedges. Write $d_F$ for distance when the active background is $F subset.eq B$. A block is isometric if all distances within it agree with the original path distances.])
  #boxy[
  #b([*定理 1*　设 $abs(B)<k$，$s>=2$ 且 $k s<n$，其中 $k,s$ 是正整数。下面 $k$ 个区间中至少有一个对所有 $F subset.eq B$ 同时等距。],[*Theorem 1.* Let $k,s$ be integers with $abs(B)<k$, $s>=2$ and $k s<n$. At least one of the following $k$ blocks is isometric simultaneously for all $F subset.eq B$.])
  $ I_j=[j s,(j+1)s], quad 0<=j<k. $
  ]
  #b([*证明*　在第 $j$ 段赋予斜率 $u_j$，在末尾余段赋予斜率零。得到分段线性函数],[*Proof.* Assign slope $u_j$ to block $j$ and slope zero to the remaining tail. The resulting piecewise linear function is])
  $ P(t)=sum_(j=0)^(k-1) u_j (min(t,(j+1)s)-min(t,j s)). $
  #b([对每条背景边 $(a,b)$，要求 $P(a)=P(b)$。齐次方程数少于未知量数，故有非零有理解。清除分母得到整数解。取 $i$ 使 $M=abs(u_i)=max_j abs(u_j)>0$。在原边上函数值至多变化 $M$，在任一背景边上变化为零。],[Impose $P(a)=P(b)$ for each background edge $(a,b)$. There are fewer homogeneous equations than unknowns. Take a nonzero rational solution and clear denominators. Choose $i$ with $M=abs(u_i)=max_j abs(u_j)>0$. The change in $P$ across each original edge is at most $M$ and across each background edge it is zero.])
  #v(4pt)
  #b([若 $x,y in I_i$，从 $x$ 到 $y$ 的任一条 $m$ 步走法满足 $M abs(x-y)=abs(P(x)-P(y))<=M m$。沿原路径即可达到等号。所选的段只依赖 $B$，与实际开通状态无关。],[For $x,y in I_i$, every walk of $m$ steps between them satisfies $M abs(x-y)=abs(P(x)-P(y))<=M m$. The original path attains equality. The block was chosen using $B$ alone, before observing the active set.])
  #sub([为什么可用段内的任意非边],[Why any internal nonedge works])
  #b([选取该段内任意一条跨度至少为 2 的边。它不属于 $B$，否则两端距离已为 1。加边后，段内点对至少能取得在孤立路径段上加同一条边时的节省，段外点对也不会变差。],[An internal edge of span at least two is absent from $B$, since otherwise its endpoints are already at distance one. On insertion, each inside pair saves at least as much as in the isolated block. No other pair loses.])
  #image("block.svg",width:100%,alt:b("两条背景边和中间段内的替换边","Two background edges and an internal replacement in the middle block"))
  #note(b([例　$n=31$，背景边为 $(0,7),(22,30)$。中间的 $[10,20]$ 始终等距。橙色边 $(12,18)$ 为一种选择。],[Example with $n=31$. For background edges $(0,7),(22,30)$, the middle block $[10,20]$ stays isometric. The orange edge $(12,18)$ is one possible insertion.]))
  #pagebreak()
  #top("02",[一条边的边际收益],[The marginal value of one edge])
  #b([把捷径 $e=(a,b)$ 插入已开通背景 $F$。令 $a<b$，$h=b-a$，$d=d_F(a,b)$。总节省量为 $S(F)=sum_(i<j)(j-i-d_F(i,j))$。令 $Delta_F(e)=S(F union {e})-S(F)$。],[Insert $e=(a,b)$ into the active background $F$. Put $a<b$, $h=b-a$, $d=d_F(a,b)$ and $S(F)=sum_(i<j)(j-i-d_F(i,j))$. The marginal gain is $Delta_F(e)=S(F union {e})-S(F)$.])
  #boxy[
  #b([*定理 2*　对 $d>=2$ 有下列界。下界在单独一条长为 $d$ 的路径上连接两端时取等。],[*Theorem 2.* For $d>=2$ the following bounds hold. Closing the two ends of a bare path of length $d$ attains the lower bound.])
  $ F_0(d):=sum_(j=0)^floor((d-2)/2) (j+1)(d-1-2j) <= Delta_F(e) <= n^2/4 (d-1). $
  ]
  #b([*上界*　若点对 $i,j$ 因沿 $a$ 到 $b$ 的方向使用新边而获益，则 $i$ 严格更靠近 $a$，$j$ 严格更靠近 $b$。否则经同一端点的旧路线已不长于新路线。把等距点任意分配到两侧，有收益的点对最多为两侧大小之积，即至多 $n^2/4$。用旧的 $d$ 步走法替换新边可知，每对至多节省 $d-1$。],[*Upper bound.* If a pair benefits by traversing the new edge from $a$ to $b$, its first vertex is strictly closer to $a$ and its second strictly closer to $b$. Otherwise an old route through one endpoint is already as short. Assign ties to either side. At most $n^2/4$ pairs cross the cut. Substituting an old $d$-step route for the new edge bounds each saving by $d-1$.])
  #v(4pt)
  #b([*下界*　取非负整数 $u,v$ 满足 $u+v=j$，考察原路径点对 $(a+u,b-v)$。因 $d<=h$ 且所求和中 $2j<=d-2$，这些点对有序且互不相同。原距离至少为 $d-j$，经新边的距离至多为 $j+1$。按 $j$ 累加即得下界。在裸路径上，其余点对不获益。],[*Lower bound.* For nonnegative $u,v$ with $u+v=j$, use the pair $(a+u,b-v)$. Since $d<=h$ and $2j<=d-2$, these pairs are ordered and distinct. The old distance is at least $d-j$. The new route costs at most $j+1$. Summing gives the bound. On the bare path no other pairs benefit.])
  #b([分奇偶求和，或对 $d$ 递增 2 归纳，可得],[Summation, or induction in steps of two, gives])
  $ F_0(2t)=(t(t+1)(2t+1))/6, quad F_0(2t+1)=(t(t+1)(t+2))/3. $
  #note(b([因此 $24F_0(d)>d^3$。若 $d=1$，新边无收益，约定 $F_0(1)=0$。],[Thus $24 F_0(d)>d^3$ for $d>=2$. Set $F_0(1)=0$ for a redundant edge.]))

  #sub([允许相关开通的替换判据],[Exchange with dependent openings])
  #b([选定一条开通概率为正的捷径，替换其位置时保持各位置的联合开通分布。以该边已开通为条件取期望。若任何合法替代边都不能改善期望距离总和，则由定理 1 的整段两端连边方案，],[Fix a slot with positive opening probability. Keep the joint law of the slots unchanged when moving its edge. Take expectation conditional on that slot opening. If no replacement improves expected total distance, joining the ends of the block in Theorem 1 gives])
  $ 4 F_0(s) <= 4 E[Delta_F(e)] <= n^2 E[d_F(a,b)-1] <= n^2(h-1). $
  #b([若最后一项小于第一项，同一替代边在该位置开通的每个状态下都严格更好。],[If the last term is below the first, the same substitute improves every state with that slot open.])
  #pagebreak()
  #set par(leading:b(.97em,.79em),justify:true,spacing:1em)
  #top("03",[把替代边往段内移动],[Moving the substitute inwards])
  #b([现在固定另外两条边，令 $n>=7$，$s=floor((n-1)/3)$。定理 1 给出一段长度 $s$ 的等距子路径。我们可同时利用两端未被替代边跨过的部分。],[Fix the other two edges. Take $n>=7$ and $s=floor((n-1)/3)$. Theorem 1 provides an isometric block of length $s$. A shorter substitute can use the parts of the block on either side of it.])
  #boxy[
    #b([*定理 3*　设 $t>=1$，$l,r>=0$ 为整数且 $l+2t+r=s$。在段内局部坐标 $l$ 与 $l+2t$ 之间连边，每个背景状态的边际收益至少为],[*Theorem 3.* For integers $t>=1$ and $l,r>=0$ with $l+2t+r=s$, join the local coordinates $l$ and $l+2t$. Its marginal gain in every background state is at least])
    $ M(t,l,r)=(t(t+1)(2t+1))/6+(l+r)t^2+l r(2t-1). $
  ]
  #b([*证明*　先只看孤立的这一段。替代边两端之间有 $2t$ 步，核心内部节省 $F_0(2t)$。从核心左端到各点的节省之和为 $1+3+dots+(2t-1)=t^2$。核心左方每个点到核心各点的节省与此相同，右方亦然。左右各取一个外点时节省 $2t-1$，同侧外点之间没有节省。合计即得 $M$。定理 1 将这个下界转移到完整路径。],[*Proof.* Work first in the isolated block. Its core of length $2t$ contributes $F_0(2t)$. The savings from its left end to the core sum to $1+3+dots+(2t-1)=t^2$. Every vertex to the left of the core has the same savings to the core, and the right side is symmetric. Each pair of outside vertices on opposite sides saves $2t-1$. Same-side pairs save nothing. The sum is $M$. Theorem 1 transfers this lower bound to the full path.])
  #sub([一组可直接计算的参数],[An explicit choice of integers])
  $ t=floor((n+4)/10), quad l=floor((n-1)/6)-t, quad r=s-2t-l. $
  #b([此时 $l,r$ 非负且至多相差 1。可逐一检查 $7<=n<=36$，之后 $n$ 每增加 30，三者 $t,l,r$ 分别增加 $3,2,2$。记对应收益为 $M_n$。下页证明],[Here $l,r$ are nonnegative and differ by at most one. Check $7<=n<=36$ directly. Increasing $n$ by 30 adds $3,2,2$ to $t,l,r$ respectively. Denote the resulting gain by $M_n$. We prove on the next page that])
  $ 392 M_n > n^2(n-9). $
  #b([跨度约为整段的六成。选择这组参数是为了得到简短的统一估计。没有假定或证明它是每一段里的最佳选择。],[The inserted edge spans about three fifths of the block. This choice gives a short uniform estimate. No claim of optimality within the block is needed.])
  #note(b([局部最优的必要条件为 $4 M_n<=n^2 E[d_F(a,b)-1]$，条件期望与第 2 节相同。],[A necessary local condition is $4 M_n<=n^2 E[d_F(a,b)-1]$, with the conditional law of §2.]))
  #pagebreak()
  #top("04",[取整证明与跨度下界],[Rounding and the span bound])
  #b([写 $n=30q+b$，$7<=b<=36$，$q>=0$。令 $P_b(q)=6(392M_n-n^2(n-9))$。由第 3 节的增量，$P_b$ 是至多三次多项式。令 $a_i=P_b(i)$，$i=0,1,2,3$。直接展开 $6P_b(q)=sum_(j=0)^3 c_j q^j$ 得],[Write $n=30q+b$ with $7<=b<=36$ and $q>=0$. Set $P_b(q)=6(392M_n-n^2(n-9))$. By the increments in §3, this is a polynomial of degree at most three. Put $a_i=P_b(i)$ for $i=0,1,2,3$. Expanding $6P_b(q)=sum_(j=0)^3 c_j q^j$ gives])
  $ c_0=6a_0, quad c_1=-11a_0+18a_1-9a_2+2a_3, $
  $ c_2=6a_0-15a_1+12a_2-3a_3, quad c_3=-a_0+3a_1-3a_2+a_3. $
  #b([逐行把 30 个 $b$ 代入，得到以下各列的最小值。Lean 内核逐项检查常数项为正、其余系数非负。由此对所有 $q>=0$ 成立。],[Substitution for the 30 values of $b$ gives the following column minima. Lean checks positivity of the constant and nonnegativity of the other coefficients for every row. This proves the inequality for all $q>=0$.])
  #tab((1fr,1fr,1fr,1fr),[$c_0$],[$c_1$],[$c_2$],[$c_3$],[7 848],[18 576],[2 448],[1 728])
  #boxy[
    #b([*定理 4*　若改变单条边不能改善期望距离，且该边有正概率开通，则在该边开通的条件下],[*Theorem 4.* If a slot opens with positive probability and changing its edge cannot improve expected distance, then, conditional on its opening,])
    $ n-9 < 98 E[d_F(a,b)-1] <= 98(h-1). $
    #b([因此 $98h>n+89$。若 $n>=106$，则 $h>=3$。],[Consequently $98h>n+89$. For $n>=106$ we have $h>=3$.])
  ]
  #b([*证明*　把 $392 M_n>n^2(n-9)$ 与第 3 节末的不等式合并，利用 $d_F(a,b)<=h$。对于 $n>=107$，前式还给出 $4 M_n>n^2$。当 $n=106$ 时，$(t,l,r)=(11,6,7)$，$M_n=2961$，仍有 $4M_n=11844>11236$。跨度为 2 的边至多节省 $n^2/4$，所以在所有状态下都可用同一替代边严格改进。],[*Proof.* Combine $392M_n>n^2(n-9)$ with the last inequality of §3 and use $d_F(a,b)<=h$. For $n>=107$ we also obtain $4M_n>n^2$. At $n=106$ we have $(t,l,r)=(11,6,7)$ and $M_n=2961$, so $4M_n=11844>11236$. An edge of span two saves at most $n^2/4$. One fixed replacement therefore improves every active state.])
  #note(b([当 $n=105$ 时，$4M_n=10864<11025$。106 是这条估计的充分门槛。实际排除跨度 2 的最小规模仍可能更小。],[At $n=105$, $4M_n=10864<11025$. The sufficient threshold of 106 may exceed the smallest order that excludes span two.]))
  #pagebreak()
  #top("05",[从最优性排除短绕行],[Ruling out short detours])
  #b([本节起三条捷径 $e,a,b$ 独立地以相同概率 $0<p<=1$ 开通。固定 $e$，其端点记为 $u<v$，令 $h=v-u$，$d_A=d_A(u,v)$。以 $e$ 开通为条件，背景状态 $emptyset,{a},{b},{a,b}$ 的概率为],[From here the three shortcuts $e,a,b$ open independently with common probability $0<p<=1$. Fix $e$ with endpoints $u<v$ and write $h=v-u$, $d_A=d_A(u,v)$. Given that $e$ opens, the probabilities for $emptyset,{a},{b},{a,b}$ are])
  $ (1-p)^2, quad p(1-p), quad p(1-p), quad p^2. $
  #b([将 $e$ 换成 $f$，期望总节省量的变化为 $p E[Delta_F(f)-Delta_F(e)]$，因为 $e$ 未开通时前后完全相同。若原布局全局最优，则这一变化非正。因此第 4 节可用于每条边，也适用于 $p=1$。],[Replacing $e$ by $f$ changes expected saving by $p E[Delta_F(f)-Delta_F(e)]$, since the networks coincide when the slot is closed. At a global optimum this change is nonpositive. Section 4 therefore applies to each of the three edges, including at $p=1$.])
  #sub([一个或两个替代通道],[One or two other edges])
  #b([设 $D=E[d_F-1]$。若 $a$ 已开通，当前距离至多为 $d_a$，否则至多为 $h$。若同时开通 $a,b$，则可用更短的路线。于是],[Let $D=E[d_F-1]$. When $a$ opens the distance is at most $d_a$, and otherwise at most $h$. We may also condition on both background edges opening. With subscripts listing active edges,])
  $ D <= (1-p)(h-1)+p(d_a-1), $
  $ D <= (1-p^2)(h-1)+p^2(d_(a b)-1). $
  #b([两式的右端都必须严格大于 $(n-9)/98$。这给出随概率变化的必要条件，无需计算所有点对的距离。],[Each right side must exceed $(n-9)/98$. These tests use only endpoint distances.])
  #boxy[
    #b([*定理 5*　设 $n>=7$，$w$ 为非负整数。若],[*Theorem 5.* For $n>=7$ and an integer $w>=0$, suppose])
    $ (98p-97)n>=294w+107. $
    #b([则任一全局最优布局的六个端点中，可选取四个 $x_1<x_2<x_3<x_4$，使 $x_(i+1)-x_i>w$，$i=1,2,3$。],[Every global optimum has four endpoints $x_1<x_2<x_3<x_4$ with $x_(i+1)-x_i>w$ for $i=1,2,3$.])
  ]
  #note(b([在 $n=10000$ 时，$p=1$ 可保证相邻间距至少为 34，$p=0.995$ 时至少为 17。],[At $n=10000$ this guarantees gaps of at least 34 for $p=1$ and at least 17 for $p=0.995$.]))
  #pagebreak()
  #top("06",[三个短区间为何不够],[Why three short intervals cannot suffice])
  #b([*定理 5 的证明*　从最左端点 $x$ 起，用 $[x,x+w]$ 覆盖端点。每次从最左侧未覆盖端点继续。若第四次仍有端点可选，四次起点即为所求。否则所有端点都落在至多三个有序区间内，各区间宽度至多为 $w$。把区间视为三个位置。],[*Proof of Theorem 5.* Start at the leftmost endpoint $x$ and cover endpoints in $[x,x+w]$. Repeat at the first uncovered endpoint. If a fourth choice is possible, the four starts suffice. Otherwise all endpoints lie in at most three ordered intervals of width at most $w$. Treat the intervals as three sites.])
  #image("sites.svg",width:100%,alt:b("从左到右为区间内边、平行连接、三角形连接","An internal edge, two parallel connections and a triangle, from left to right"))
  #sub([同一区间内的边],[An edge within one site])
  #b([若某边两端同处一个区间，则 $h<=w$，与 $98h>n+89$ 及假设 $n>=294w+107$ 矛盾。],[If an edge is internal to a site, $h<=w$. This contradicts $98h>n+89$ because the hypothesis implies $n>=294w+107$.])
  #sub([连接同一对区间的两条边],[Two edges joining the same sites])
  #b([若 $e,a$ 连接同一对区间，只要 $a$ 开通，就能沿原路径走至多 $w$ 步，利用 $a$，再走至多 $w$ 步。于是 $d_a<=2w+1$。由第 5 节的单边绕行界，$D<=(1-p)n+2w$。],[If $e,a$ join the same two sites, walk at most $w$ steps, take $a$, then walk at most $w$ more. Hence $d_a<=2w+1$. The first estimate of §5 gives $D<=(1-p)n+2w$.])
  #sub([三角形连接],[A triangle of sites])
  #b([剩下的唯一可能是在三个区间两两之间各连一条边。连接相邻区间的两边，跨度之和至多为 $n-1+w$，因为中间的两端点相差至多 $w$。选较短的边为 $e$，则 $h<=(n+w)/2$。经另外两条边及三次区间内移动，得到 $d_(a b)<=3w+2$。因此],[The only remaining pattern joins each pair once. The spans of the two edges joining consecutive sites sum to at most $n-1+w$, since their middle endpoints differ by at most $w$. Choose the shorter for $e$. Then $h<=(n+w)/2$. The other two edges and three within-site walks give $d_(a b)<=3w+2$. Thus])
  $ D <= (1-p^2)(n+w)/2+p^2(3w+1) <= (1-p)n+3w+1. $
  #b([后两种情形均推出 $n-9<98((1-p)n+3w+1)$，即 $(98p-97)n<294w+107$，与假设矛盾。至此证明完毕。],[In either of the last two cases $n-9<98((1-p)n+3w+1)$, or $(98p-97)n<294w+107$, contrary to the hypothesis. This completes the proof.])
  #note(b([证明允许端点恰好重合。区间的宽度按原路径边数计，宽度零时只覆盖一个顶点。],[Endpoints may coincide. Width counts path edges, so a band of width zero contains a single vertex.]))
  #pagebreak()
  #top("07",[回归必须通过两次检验],[Two tests for a returning layout])
  #b([取 $0<p<q<r<=1$。同一布局在 $p,r$ 处全局最优，在 $q$ 处严格落败，称为全局回归。若六个端点中选不出相邻间距都大于 $w$ 的四点，则由定理 5 在最后一次胜出时可得],[For $0<p<q<r<=1$, a global return means that the same layout wins at $p,r$ and loses strictly at $q$. If four endpoints with gaps greater than $w$ cannot be chosen, Theorem 5 at the final win requires])
  $ r < 97/98+(294w+107)/(98n). $
  #b([首尾并列均算胜出。上式也适用于单次胜出。第 #ref("21",[XXI]) 篇给出了回归起始赔率的上界，要求 $r<1$。本文的末次胜出检验只需最优性，能处理 $r=1$。若 $w$ 很大，上式可能没有排除力。],[Tied wins are allowed. This test also applies to a single win. Paper #ref("21",[XXI]) bounds initial odds for returns with $r<1$. Our final-win test needs only optimality, even at $r=1$. It can be vacuous for large $w$.])
  #sub([106 点上的直接替换],[A direct substitution at order 106])
  #b([取第 XXI 篇的参数 $L=18$。两布局都有 $e=(18,20)$ 和 $a=(18,24)$。第三条边 $b$ 在 $V$ 中为 $(19,23)$，在 $W$ 中为 $(20,23)$。代入定理 3，选择 $[35,70]$ 内的 $f=(41,63)$。下表用广度优先搜索计算两种边的边际收益。],[Take $L=18$ in Paper XXI. Both layouts include $e=(18,20)$ and $a=(18,24)$. Their third edge $b$ is $(19,23)$ for $V$ and $(20,23)$ for $W$. Theorem 3 gives $f=(41,63)$ in the block $[35,70]$. Breadth-first search gives these marginal gains.])
  #tab((1.1fr,1fr,1fr,1.3fr),[$F$],[$V$, $e$],[$W$, $e$],[$V,W$, $f$],
   [$emptyset$],[1 634],[1 634],[46 711],[$a$],[120],[120],[46 711],[$b$],[38],[1 634],[46 711],[$a,b$],[120],[38],[46 711])
  #b([只要被替换的边开通，同一替换在每种背景状态下至少再节省 45 077 步，期望改善至少为 $45077p$。数值是对所有无序点对求和的结果。这里只需改动一条边，也无需枚举其他完整布局。],[Whenever the tested slot opens, either layout saves at least 45 077 additional steps in aggregate, an expected improvement of at least $45077p$. The same replacement works without enumerating competing triples.])
  #note(b([仍未解决的问题是，能否在无穷多个规模上实现全局回归？本文排除了含固定短边的一类构造。],[Can global returns occur at infinitely many orders? The fixed-short-edge construction is excluded. The general question remains open here.]))
  #pagebreak()
  #top("08",[形式化范围与文献],[Verification and references])
  #b([Lean 4.19.0 和 Mathlib v4.19.0 的干净构建覆盖 22 个本地模块。52 条公理依赖报告涉及 51 个不同声明。最短路按逐边加入的精确递推计算，另证它等于最短走法的长度。],[A clean Lean 4.19.0 build with Mathlib v4.19.0 covers 22 local modules. The 52 axiom reports concern 51 distinct declarations. The incremental distance recurrence is proved to give the length of a shortest walk.])
  #block(inset:10pt,fill:rgb("#f0f4f7"),width:100%,[
    #set text(size:10.4pt)
    #raw("1   annihilate      protected_block   isometric\n2   upper           lower             sharp_lower    reply_floor\n3   insert_block    trial_exact       trial_reply\n4   check_all       refined_floor     replace_two    all_lengths\n5   high_cycle      no_bands          four_sites     return_test",block:true)
  ])
  #b([一般开通模型使用条件概率表，并直接比较改变单条边后的边际期望。三边独立模型另有完整得分差恒等式。表格中的程序复算、文献比较和渐近解释独立于 Lean 核验。检验脚本与证明入口见稿件随附目录。],[The general model compares marginal expectations under a fixed conditional law. The three-edge independent model also includes the identity for the full difference in expected gain. Numerical tables, literature comparisons and asymptotic interpretations are separate from the Lean checks. The accompanying directory contains the checker and proof entry point.])
  #sub([与已有问题的关系],[Relation to earlier work])
  #b([文献 1 研究删边后图直径可增加多少。这里需要在指定分段中选出在所有开通状态下均等距的一段。文献 2 研究树上加一条边对平均距离的影响。本文将段内计算用于有其他捷径的随机背景。],[Reference 1 bounds diameter growth under edge deletions. Here we select a prescribed block that stays isometric for every active subset. Reference 2 treats the effect of a single added edge on mean distance in trees. We use an internal calculation in a random background that may already contain shortcuts.])
  #block({
    set text(size:b(11.5pt,12pt))
    set par(justify:false,leading:.54em)
    [1. A. A. Schoone, H. L. Bodlaender & J. van Leeuwen (1987). #link("https://doi.org/10.1002/jgt.3190110315",text(fill:teal)[Diameter increase caused by edge deletion]). _Journal of Graph Theory_ 11, 409–427.

    2. M. H. Khalifeh & A.-H. Esfahanian (2023). #link("https://doi.org/10.1016/j.dam.2022.09.023",text(fill:teal)[Some results about the inset edge and average distance of trees]). _Discrete Applied Mathematics_ 325, 186–199.

    3. Z. Zhang (2026). _Stochastic Shortcuts on a Path_, #ref("05",[V]) #b([（路径模型与延长公式）],[ (path model and extension)]) #b([及],[and]) #ref("21",[XXI]) #b([（回归起点与七点核心）],[ (initial odds and seven-vertex core)]).]
  })
  #note(b([Zijia Zhang 发起并指导研究。ChatGPT 参与构思、推导、形式化、计算、插图和双语撰写。研究工作稿，未经同行评审，不主张文献优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with formulation, proofs, formalization, computation, illustration and bilingual writing. Working manuscript without peer review or priority claim.]))

  ]
}
