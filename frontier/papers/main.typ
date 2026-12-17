#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三条随机捷径的端点间距约束#linebreak()与精确渐近代价],[The exact asymptotic cost of limiting#linebreak()endpoint separation for three#linebreak()stochastic shortcuts])
  set document(title:if zh {"三条随机捷径的端点间距约束与精确渐近代价"} else {"The exact asymptotic cost of limiting endpoint separation for three stochastic shortcuts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 17 日],[WORKING MANUSCRIPT   /   17 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(13.9pt,14pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(.92em,.67em),justify:true,spacing:.91em)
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
  #sans(b([组合数学  /  随机图优化  ·  第 24 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION     ·     PAPER 24]),sz:10pt)
  #v(11pt)
  #block(width:100%,{set par(justify:false,leading:.36em); sans(title,sz:b(24pt,21.8pt),color:deep)})
  #v(4pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))


  #sub([摘要],[Abstract])
  #b([在单位区间上放置三条独立开通的免费捷径。每条的开通概率为 $p$。从六个端点选出四个，记这四点最小间距所能达到的最大值为 $rho$。若强制 $rho<=s p$，最优期望距离会增加多少？],[Place three independently available shortcuts on the unit interval, each free to traverse when open, with opening probability $p$. Let $rho$ be the largest minimum spacing achievable by choosing four of their six endpoints. How much does imposing $rho<=s p$ increase the optimal mean distance?])
  #boxy[
    #b([对所有 $s>=0$，代价增量为 $p^3 F(s)+O(p^4)$，余项对 $s$ 一致。其中],[For all $s>=0$ the cost increase is $p^3 F(s)+O(p^4)$, uniformly in $s$, where])
    $ F(s)=W/4 (max(0,1-s/V))^2, $
    $ V=(11sqrt(2)-12)/7, quad W=(148-103sqrt(2))/7. $
  ]
  #image("frontier.svg",width:100%)
  #note(b([图 1　横轴是间距上限与自然尺度 $V p$ 之比，纵轴是损失占无约束分散收益首项的比例。],[Figure 1. The cap relative to the natural scale $V p$ and the fraction of the leading gain from dispersion that is lost.]))
  #b([特别地，只允许三个端点位置会损失首项收益的四分之一。上限放宽到 $V p/2$，损失降至十六分之一。证明及右极限已用 Lean 4 核验。],[Restricting the support to three sites costs one quarter of the leading gain. A cap of $V p/2$ reduces that fraction to one sixteenth. Lean 4 verifies the estimates and the right-hand limit.])

  #pagebreak()
  #top([01],[问题与主定理],[Problem and main theorem])
  #b([三对带标签的端点 $u=((a_i,b_i))_(i=1)^3$ 满足 $0<=a_i<=b_i<=1$，允许重复。沿区间行走按长度计费。开通的捷径提供双向免费连接，未开通的捷径不可用。给定开通集 $I$，将相应最短距离在单位正方形上积分得 $D_I(u)$。目标为],[Take three labelled pairs $u=((a_i,b_i))_(i=1)^3$ with $0<=a_i<=b_i<=1$, allowing repetitions. Walking costs length. Open shortcuts provide free passage in both directions. Closed shortcuts are unavailable. For each active set $I$, integrate the induced shortest distance over the unit square to get $D_I(u)$. The objective is])
  $ E_(p)(u)=sum_(I subset.eq {1,2,3}) p^(|I|)(1-p)^(3-|I|)D_I(u). $
  #b([从六个端点中任选四个，递增排列为 $x_1<=dots.c<=x_4$。以 $rho(u)$ 表示 $min_(j<4)(x_(j+1)-x_j)$ 在所有选择上的最大值。用 $m(p)$ 表示全部布局的最小代价，$M(p,r)$ 表示 $rho(u)<=r$ 下的最小代价。],[For each choice of four endpoints sort their coordinates as $x_1<=dots.c<=x_4$. Define $rho(u)$ as the maximum of $min_(j<4)(x_(j+1)-x_j)$ over all choices. Let $m(p)$ minimize the cost without restriction and $M(p,r)$ minimize it subject to $rho(u)<=r$.])
  #sub([定理 1　一致误差界],[Theorem 1. Uniform error bound])
  #b([若 $0<p<=10^(-3)$、$s>=0$，则],[If $0<p<=10^(-3)$ and $s>=0$, then])
  $ abs((M(p,s p)-m(p))/p^3-F(s)) <= 8 dot 10^6 p. $
  #b([余项常数用于证明收敛，数值上很保守。特别地，$rho(u)=0$ 等价于只有至多三个不同端点位置。因此第 XXIII 篇中的三点代价有精确极限],[The constant serves to prove convergence and is numerically conservative. In particular $rho(u)=0$ is equivalent to at most three distinct endpoint sites. The cost in Paper XXIII therefore has the exact limit])
  $ lim_(p arrow.r 0^+) (M(p,0)-m(p))/p^3 = (148-103sqrt(2))/28 approx 0.08342868127. $
  #b([最小值都能取到。严格超过某个间距的四个端点在充分小的扰动后仍满足严格不等式，故受限集为紧集。把同一条捷径重复三次说明它非空。],[Both minima exist. A choice of four endpoints with strictly larger gaps persists under small perturbations, so the feasible set is compact. Repeating one edge three times shows nonemptiness.])

  #pagebreak()
  #top([02],[低概率展开],[The low-probability expansion])
  #b([设 $tau=2-sqrt(2)$，$A=(1-tau)/2$，$B=1-A$。最优单条捷径为 $(A,B)$。记重复它三次的代价为 $E_0^*(p)$。定义跨度及中点坐标和偏差],[Set $tau=2-sqrt(2)$, $A=(1-tau)/2$, $B=1-A$. The best single edge is $(A,B)$. Write $E_0^*(p)$ for the cost of three copies. Use the span and endpoint-sum deviations])
  $ t_i=b_i-a_i-tau, quad z_i=a_i+b_i-1. $
  #b([令 $R=sum_i (|a_i-A|+|b_i-B|)$。第 X 篇的下界为],[With $R=sum_i (|a_i-A|+|b_i-B|)$, Paper X gives])
  $ E_(p)(u)-E_0^*(p)>= p(1-p)^2 R^2/24-p^2 (2-p) R. $
  #b([受限最优解可与重复边比较，故 $R<=60p$。以下使用第 XI 篇已证的一致展开。只需每对端点的绝对偏差和不超过 $60p$。记],[Comparison with the repeated edge gives $R<=60p$ for every constrained optimum. We use the uniform expansion of Paper XI, valid when each pair has total deviation at most $60p$. Write])
  $ alpha=(2-tau)/4, quad beta=tau/2, quad mu=tau-1/2, quad nu=1-3tau/2, $
  $ X_(i j)=|t_i-t_j|, quad Y_(i j)=|z_i-z_j|, quad h=V p, $
  $ P(X,Y)=alpha V X+beta V Y-mu X-nu(Y+min(X,Y)). $
  #b([对向量 $w$，将分量排序为 $l<=m<=n$，令 $D(w)=(l+h)^2+m^2+(n-h)^2$。则],[For a vector $w$ with sorted entries $l<=m<=n$, set $D(w)=(l+h)^2+m^2+(n-h)^2$. Then])
  $ Q=p alpha D(t)+p beta D(z)+p^2 sum_(i<j) P(X_(i j),Y_(i j)), $
  $ abs(E_(p)(u)-E_0^*(p)+W p^3-Q)<=4 dot 10^6 p^4. $
  #note(b([导入的引理为 lower_cost、scaled_error 和 decompose。恒等式 $W=2(alpha+beta)V^2$ 及 $(alpha+beta)V=mu+2nu$ 可直接代入验证。],[The imported lemmas are lower_cost, scaled_error and decompose. Direct substitution gives $W=2(alpha+beta)V^2$ and $(alpha+beta)V=mu+2nu$.]))

  #pagebreak()
  #top([03],[间距约束迫使一对边靠近],[How the cap forces a close pair])
  #b([设 $0<=r<=h$ 且 $rho(u)<=r$。只需研究满足上节偏差界的布局。每个左端点与每个右端点之间的距离至少为 $tau-120p>r$。],[Suppose $0<=r<=h$ and $rho(u)<=r$. We need only consider layouts within the preceding localization bound. Every left endpoint precedes every right endpoint by at least $tau-120p>r$.])
  #boxy[
    #b([*引理 2*　存在两个不同的标签 $i,j$，同时满足],[*Lemma 2.* Two distinct labels $i,j$ satisfy both])
    $ |a_i-a_j|<=r, quad |b_i-b_j|<=r. $
  ]
  #b([若左右两侧各有一对距离大于 $r$ 的端点，把它们合起来即有四个合格点，矛盾。因此至少一侧的总跨度不超过 $r$。另一侧三个端点中必有一对距离不超过 $r$，否则取这一侧的三个点和对侧任一点，仍有四个合格点。这一对的标签满足引理。],[If each side had two points more than $r$ apart, their union would violate the cap. One side thus has total span at most $r$. The other has a pair at distance at most $r$, since otherwise those three points and any point from the opposite side would violate the cap. The labels of that pair work on both sides.])
  #sub([转到两个偏差坐标],[Passing to deviation coordinates])
  #b([固定这两个标签，简记它们的偏差差值为 $X,Y$。实数恒等式 $|a-b|+|a+b|=2 max(|a|,|b|)$ 给出],[Fix these labels and write $X,Y$ for their absolute differences in the two coordinates. The real identity $|a-b|+|a+b|=2 max(|a|,|b|)$ gives])
  $ X+Y=2 max(|a_i-a_j|,|b_i-b_j|)<=2r. $
  #b([这个约束只控制和，不能分别假定 $X<=r$、$Y<=r$。由于 $alpha>beta$，可能有利的偏移方向是增大 $X$、减小 $Y$。下一步要证明，展开中的耦合代价恰好足以阻止这种改进。],[This controls the sum alone. We cannot assume both $X<=r$ and $Y<=r$. Since $alpha>beta$, increasing $X$ at the expense of $Y$ might seem favorable. The next step shows why the coupling term in the expansion rules out this improvement.])

  #pagebreak()
  #top([04],[代价下界的关键不等式],[The key inequality])
  #b([令 $d=h-r>=0$。若向量 $w$ 中任选两项的距离为 $X$，则],[Let $d=h-r>=0$. For any pair of coordinates of $w$ at distance $X$,])
  $ D(w)>= d^2/2 + d(r-X). $
  #b([先取排序后相邻两项。用 $a^2+b^2>=(a-b)^2/2$，得 $D(w)>=(h-X)^2/2$，再减去 $(X-r)^2/2$ 即可。若取两个极端分量，则 $X$ 更大，右侧只会减小。],[For an adjacent pair in sorted order, $a^2+b^2>=(a-b)^2/2$ gives $D(w)>=(h-X)^2/2$. Subtract $(X-r)^2/2$. For the two extreme entries the distance is larger, so the right-hand side can only decrease.])
  #sub([不等权重的补偿],[Compensation for unequal weights])
  #b([按 $X$ 与 $Y$ 的次序展开最小值，得到],[Splitting according to the order of $X,Y$ gives])
  $ P(X,Y)=cases((alpha V-mu)(X-Y) & X>=Y, (beta V-nu)(Y-X) & X<=Y). $
  #b([两个系数都为正。还需要 $2(alpha V-mu)>=(alpha-beta)V$，这等价于 $2nu>=mu$。要证],[Both coefficients are positive. We also need $2(alpha V-mu)>=(alpha-beta)V$, equivalent to $2nu>=mu$. We claim])
  $ d(alpha(r-X)+beta(r-Y))+p P(X,Y)>=0. $
  #b([若 $X<=r$，括号等于 $beta(2r-X-Y)+(alpha-beta)(r-X)$，两项均非负。若 $X>r$，由 $X-Y>=2(X-r)$ 得],[If $X<=r$, the bracket equals $beta(2r-X-Y)+(alpha-beta)(r-X)$ and is nonnegative. If $X>r$, use $X-Y>=2(X-r)$ to get])
  $ p P(X,Y)>=(alpha-beta)h(X-r)>=(alpha-beta)d(X-r). $
  #b([这抵消了括号中的负项。将两个坐标的不等式相加，只保留这一对的耦合项，得],[This pays for the negative term. Sum the two coordinate estimates and retain just the selected pair's coupling to obtain])
  #boxy[$ Q>=p (alpha+beta)/2 (h-r)^2. $]
  #b([若 $r>=h$，直接使用 $Q>=0$。],[For $r>=h$ simply use $Q>=0$.])

  #pagebreak()
  #top([05],[达到下界的构造],[An attaining construction])
  #b([令 $r'=min(r,h)$，左端点全部放在 $A$，右端点从 $B$ 出发分别移动],[Put $r'=min(r,h)$. Place all left endpoints at $A$. Displace the three right endpoints from $B$ by])
  $ w_1=-(h+r')/2, quad w_2=-(h-r')/2, quad w_3=h. $
  #b([三个位移均在 $[-p,p]$，所以满足局部展开的适用条件。前两个右端点间距为 $r'$。若要选出四个不同位置，只能同时选中这两个点，故 $rho<=r$。此时 $t=z=w$，从而三个耦合项全为零，且],[All three displacements lie in $[-p,p]$, so the local expansion applies. The first two right endpoints are $r'$ apart. A choice of four distinct sites must use both, hence $rho<=r$. Here $t=z=w$, so every coupling vanishes and])
  $ D(w)=(w_1+h)^2+w_2^2+(w_3-h)^2=(h-r')^2/2. $
  #b([这使第 4 节对 $Q$ 的估计取等。令 $r=s p$，所得主项就是 $p^3 F(s)$。使用第 2 节的误差界，受限最优解满足],[This attains the bound on $Q$ in Section 4. Taking $r=s p$ gives $p^3 F(s)$. The expansion of Section 2 now bounds the constrained minimum by])
  $ abs(M(p,s p)-(E_0^*(p)-W p^3 +p^3 F(s)))<=4 dot 10^6 p^4. $
  #b([无约束时取 $r'=h$，相同误差界成立，且 $F(V)=0$。两式相减即得定理 1。],[For the unrestricted problem take $r'=h$. The same error estimate holds with $F(V)=0$. Subtracting proves Theorem 1.])
  #sub([上限对首项的影响],[Effect of the cap on the leading term])
  #tab((1fr,1fr,1fr),[$s/V$],[$F(s)$],[$F(s)/W$],
    [$0$],[0.08342868],[$1/4$],[$1/4$],[0.04692863],[$9/64$],
    [$1/2$],[0.02085717],[$1/16$],[$3/4$],[0.00521429],[$1/64$],[$1$],[0],[$0$])
  #note(b([中列四舍五入至八位小数。构造使展开的主项取等。对固定正 $p$，本文没有断言它精确最优。],[The middle column is rounded to eight decimals. Attainment concerns the leading term. We make no claim of exact optimality for this trial at fixed positive $p$.]))

  #pagebreak()
  #top([06],[近优容差的临界值],[A threshold for near-optimality])
  #b([给定 $b>=0$，把所有满足 $E_(p)(u)<=m(p)+b p^3$ 的布局视为可接受。何时每个可接受布局都必须含有四个相邻间距超过 $s p$ 的端点？],[For $b>=0$, accept every layout satisfying $E_(p)(u)<=m(p)+b p^3$. When must every accepted layout admit four endpoints with all successive gaps greater than $s p$?])
  #boxy[
    #b([*定理 3*　固定 $s>=0$ 和 $b!=F(s)$。对充分小的 $p>0$，上述保证成立当且仅当 $b<F(s)$。],[*Theorem 3.* Fix $s>=0$ and $b!=F(s)$. For all sufficiently small $p>0$ the guarantee holds exactly when $b<F(s)$.])
  ]
  #b([证明只需利用受限最小值能取到。某个可接受布局违反间距要求，等价于 $M(p,s p)<=m(p)+b p^3$。结合定理 1，得到适用于 $0<p<=10^(-3)$ 的两个判别式。],[The constrained minimum is attained. A violating layout is acceptable precisely when $M(p,s p)<=m(p)+b p^3$. Theorem 1 gives two tests valid for $0<p<=10^(-3)$.])
  $ b+8 dot 10^6 p<F(s) quad ==> quad forall u #b([可接受],[accepted]), quad rho(u)>s p. $
  $ F(s)+8 dot 10^6 p<=b quad ==> quad exists u #b([可接受],[accepted]), quad rho(u)<=s p. $
  #b([若 $b!=F(s)$，当 $p$ 足够小时恰有一个判别式可用。例如无约束分散收益的首项为 $W p^3$。若容忍损失为其 $1/20$，则充分小的 $p$ 下仍能保证 $rho>V p/2$。若容忍损失为其 $1/10$，同一保证便不再成立。],[If $b!=F(s)$, one of the two tests applies for sufficiently small $p$. For instance, the leading gain from dispersion is $W p^3$. Allowing a loss of $1/20$ of that amount still guarantees $rho>V p/2$ for sufficiently small $p$. Allowing $1/10$ does not.])
  #sub([临界情形],[The critical case])
  #b([若 $b=F(s)$，三次项不足以定向。特别地，$s=0$ 时重复较短的边和重复较长的边具有相同的三次代价。判断下一个量级是否打破这种对称性，需要继续分析。],[At $b=F(s)$, the cubic term alone cannot decide the comparison. In particular, for $s=0$ the cubic cost is the same whether the shorter or the longer edge is repeated. A finer analysis is needed to test whether the next order breaks the tie.])

  #pagebreak()
  #top([07],[核验与来源],[Verification and sources])
  #b([Lean 4.19.0 和 Mathlib v4.19.0 核验了受限最优解的存在性、统一误差界、三点代价的右极限和近优判别式。第 XI 篇的低概率展开及前序依赖随源代码一同提供。],[Lean 4.19.0 and Mathlib v4.19.0 verify existence of constrained minima, the uniform bound, the three-site right limit and the tolerance tests. The source bundle includes the low-probability expansion of Paper XI and its prerequisites.])
  #block(fill:rgb("#f2f6f7"),width:100%,inset:11pt,{
    set text(size:11pt)
    raw("Cover24        near_pair24       cap_exists24\nFee24          compensate24      pair_lower24\nTrial24        trial_exact24     realize24\nFrontierMain   frontier_bound24  three_limit24\nThreshold24    transition24      counter24\n\nlake exe cache get\nlake env python3 verify.py --jobs 4\npython3 checks/audit.py",block:true)
  })
  #b([完整构建共 59 个模块，其中 7 个为新增，131 份公理报告。复算脚本用 SymPy 展开两个比较族的八种开通状态，独立验证三次系数。最优性下界由 Lean 证明。],[The build covers 59 modules, seven new, with 131 axiom reports. The SymPy check expands all eight states for the two trial families and independently confirms the cubic coefficients. Lean proves the lower bound over all layouts.])
  #sub([同系列的前序工作],[Earlier work in this series])
  #block({
    set text(size:b(12.7pt,12.8pt))
    set par(justify:false,leading:.6em)
    [Z. Zhang (2026). _Stochastic Shortcuts on a Path_.

    #ref("10",[X])  #b([单边二次控制和最优分散尺度。],[Quadratic control and optimal spread.])

    #ref("11",[XI])  #b([低概率下的最优系数与两坐标展开。],[Low-availability optimum and two-coordinate expansion.])

    #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/2f277f8fad2613a9a5fd45653dd5fdd97f111c70/packing",text(fill:teal)[XXIII])  #b([全概率四端点分离与三点限制的阶数。],[All-probability separation and the order of the three-site loss.])]
  })
  #note(b([Zijia Zhang 发起并指导本研究。ChatGPT 参与构思、推导、Lean 形式化、计算、制图与双语写作。研究工作稿，未经同行评审，不主张文献优先权。],[Zijia Zhang initiated and directed this work. ChatGPT assisted with formulation, derivations, Lean formalization, computation, graphics and bilingual writing. Working manuscript without peer review or a priority claim.]))

  ]
}
