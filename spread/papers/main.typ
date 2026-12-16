#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([三条随机捷径的最优分散尺度与回归限制],[Optimal spread and limits on re-entry for three stochastic shortcuts])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第十篇],[STOCHASTIC SHORTCUTS ON A PATH  /  X])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.14]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(15.25pt,15pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(18.5pt,16.0pt),justify:true,spacing:0.72em)
  show math.equation.where(block:true): set block(above:0.85em,below:0.85em)
  let sec(t)=block(above:18pt,below:12pt,text(font:sans,weight:"bold",size:14pt,fill:teal,t))
  let top(t)=block(above:0pt,below:13pt,text(font:sans,weight:"bold",size:19.5pt,fill:navy,hyphenate:false,t))
  let tag(t)=text(font:sans,weight:"bold",fill:teal,t)
  let boxnote(t)=block(width:100%,inset:(x:11pt,y:8pt),fill:rgb("#eef7f6"),stroke:(left:2.3pt+teal),t)
  let small(t)=block(text(size:b(11.1pt,11.3pt),fill:muted,t))
  let tab(cols,..args)=block(width:100%,
    text(size:b(11.2pt,11.7pt),table(columns:cols,align:center+horizon,inset:6.5pt,stroke:none,
    fill:(x,y)=>if y==0 {rgb("#d9eae9")} else if calc.odd(y) {rgb("#f2f6f8")} else {white},..args)))
  [
    #top(title)
    #text(font:sans,size:11.6pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,size:9.5pt,fill:muted)[#b([组合优化 · 网络距离 · 形式化证明],[Optimization · Network distances · Formal proof])]
    #v(7pt)
    #b([在单位区间上放三条独立随机开通的免费捷径。如果开通概率很低，是否应该把三条都放在单条捷径的最佳位置？这样能保证任意一条单独开通时都最优，却浪费了同时开通的机会。],[Place three independently available zero-cost shortcuts on the unit interval. At low availability, should all three occupy the best location for a single shortcut? That choice works best whenever only one opens, but wastes opportunities when several open together.])
    #align(center,image("tails.svg",width:97%))
    #small[#b([图 1　绿色弧表示两条重合的捷径，橙色弧向外扩张。橙色线段标出保证受益的点对所在的两端。图中取 $s=0.1$，证明取 $s=p/10$。],[Fig. 1. The green arc represents two coincident shortcuts. The orange arc widens the third. Orange end segments locate pairs guaranteed to benefit. The drawing uses $s=0.1$ and the proof uses $s=p/10$.])]
    #sec(b([摘要],[Abstract]))
    #b([我们证明，当 $p$ 趋近零时，每个全局最优布局的端点分散程度与 $p$ 同阶。与三条捷径都放在单条最优位置相比，最优布局节省的成本与 $p^3$ 同阶。显式常数对最优布局的选择一致。],[As $p$ decreases to zero, the diameter of every optimal triple in endpoint distance has order $p$. The gain over three copies of the single best chord has order $p^3$. Constants are uniform over all choices of minimizer.])
    #boxnote[#b([这些界排除了部分概率范围内的全局回归。另一个必要条件规定中间的胜者必须在恰好两条开通时占优。连续模型中三条捷径的全局回归是否存在仍未解决。],[The bounds exclude global re-entry for some probability ranges. A rival that wins in the middle must do better conditional on exactly two openings. The existence of global re-entry in this continuum model remains unresolved.])]
  ]
  pagebreak()
  [
    #top(b([1　模型与主要结论],[1  Model and main bounds]))
    #b([布局 $u$ 有三个标签。第 $i$ 个标签给出捷径 $e_i=(x_i,y_i)$，其中 $0≤x_i≤y_i≤1$。允许重合和退化。各标签以概率 $p$ 独立开通。沿区间按长度行走，开通的捷径双向免费。状态 $A$ 的成本为],[A layout $u$ has three labelled shortcuts $e_i=(x_i,y_i)$ with $0≤x_i≤y_i≤1$. Coincidences and degeneracies are allowed. Each label opens independently with probability $p$. Travel along the interval at ordinary length and traverse open chords freely in either direction. For open set $A$ the cost is])
    $ C_A (u)=integral_0^1 integral_0^1 d_A^u (x,y) dif y dif x, quad E(u,p)=bb(E)_p C_A (u), $
    #b([其中 $d_A^u$ 是最短路伪度量。单条开通捷径的成本记作 $C(e)$。记 $M(p)=min_u E(u,p)$。连续性和紧致性保证最小值取到，见第九篇。定义],[where $d_A^u$ is shortest path pseudodistance. Write $C(e)$ for one open chord and $M(p)=min_u E(u,p)$. Continuity and compactness give attainment as in Paper IX. Put])
    $ tau=2-sqrt(2), quad alpha=(1-tau)/2, quad e_⋆=(alpha,1-alpha), $
    $ delta(e,f)=|x_e-x_f|+|y_e-y_f|, quad r_i=delta(e_i,e_⋆), $
    $ R=sum_i r_i, quad D=max_(i<j) delta(e_i,e_j). $
    #b([令 $B(p)$ 为三条都放在 $e_⋆$ 时的期望成本，记 $J=B(p)-M(p)$。],[Let $B(p)$ be the expected cost of three copies of $e_⋆$. Write $J=B(p)-M(p)$.])
    #boxnote[
      #tag(b([定理 1],[Theorem 1.])) #b([对任一全局最优布局及 $0<p≤1$，有],[For every minimizer at $0<p≤1$,])
      $ 9p ≤ 2000(3-p) D, quad D≤ R, $
      $ (1-p)^2 R < 24 p(2-p), $
      $ 9/2000 p^3 ≤ J, quad (1-p)^2 J ≤ 6 p^3 (2-p)^2. $
    ]
    #b([因此 $p→0^+$ 时 $D,R=Theta(p)$ 且 $J=Theta(p^3)$。直径只约束距离最大的一对，不要求三条互异。],[Thus $D,R=Theta(p)$ and $J=Theta(p^3)$ as $p→0^+$. The diameter controls the farthest pair. It does not require three distinct chords.])
  ]
  pagebreak()
  [
    #top(b([2　单条捷径节省多少距离],[2  Savings from one chord]))
    #b([固定 $e=(a,b)$，令 $t=b-a$。对于从 $x$ 到 $y$ 的行程，最短路可以不走捷径，或沿两个方向之一走一次。从左至右的节省写作],[Fix $e=(a,b)$ and put $t=b-a$. A shortest route from $x$ to $y$ can avoid the chord or use it once in either direction. The saving in the forward direction is])
    $ H(x,y)=max(0,y-x-|x-a|-|b-y|). $
    #b([当 $y≥x$ 时，反向跨越不可能缩短行程。当 $y<x$ 时，正向节省为零。交换两个变量，故总节省为 $H$ 的积分的两倍。],[When $y≥x$, crossing backward cannot improve the path. For $y<x$ the forward saving vanishes. Interchanging the variables shows that the total saving is twice the integral of $H$.])
    #sec(b([先固定出发点],[Hold the starting point fixed]))
    #b([记 $h=max(0,b-x-|x-a|)$。函数 $H$ 在 $y≤b-h/2$ 上为零，然后以斜率 2 线性增长至 $h$，此后恒等于 $h$。所以],[Let $h=max(0,b-x-|x-a|)$. As $y$ varies, $H$ is zero up to $b-h/2$, rises with slope two to $h$ at $b$, then stays at $h$. Thus])
    $ integral_0^1 H(x,y) dif y=h^2/4+(1-b)h. $
    #b([当 $x$ 从 0 增至 $a$ 时，$h=t$。此后 $h$ 以斜率 $-2$ 下降到零，直至 $x=(a+b)/2$，其余部分为零。积分得到],[For $0≤x≤a$ the height is $t$. It falls with slope $-2$ to zero at $x=(a+b)/2$ and vanishes thereafter. Integration gives])
    $ integral_0^1 integral_0^1 H(x,y) dif y dif x =
      a(t^2/4+(1-b)t)+t^3/24+(1-b)t^2/4. $
    #b([记 $C_0$ 为直线距离的平均值。整理得],[Writing $C_0$ for the mean line distance and collecting terms gives])
    #boxnote[
      $ C(e)=C_0-g(t)+t/2 (a+b-1)^2, $
      $ g(t)=t(1-t)/2+t^3/12. $
    ]
  ]
  pagebreak()
  [
    #top(b([3　唯一最优位置与偏移代价],[3  Uniqueness and the cost of moving]))
    #tag(b([引理 2],[Lemma 2.])) #b([任意合法单条捷径 $e=(a,b)$ 满足],[Every admissible chord $e=(a,b)$ satisfies])
    $ C(e)-C(e_⋆)≥delta(e,e_⋆)^2/8. $
    #b([令 $z=a+b-1$，$t=b-a$。由 $tau^2-4tau+2=0$ 及上页公式直接展开，得到],[Put $z=a+b-1$ and $t=b-a$. Expand the last formula using $tau^2-4tau+2=0$ to get])
    $ C(e)-C(e_⋆)=(t-tau)^2 (6-t-2tau)/12 + t z^2/2. $
    #b([由两坐标差的和与差，$delta(e,e_⋆)=max(|t-tau|,|z|)$。又 $29/50≤tau≤3/5$，故第一项中平方的系数至少为 $3/10$。只需再下界 $z^2/8$。],[Taking the sum and difference of the two coordinate changes gives $delta(e,e_⋆)=max(|t-tau|,|z|)$. Since $29/50≤tau≤3/5$, the first square has coefficient at least $3/10$. It remains to bound the gap below by $z^2/8$.])
    #b([若 $t≥1/4$，第二项即可。若 $t≤1/4$，第一项系数至少为 $3/8$，且],[For $t≥1/4$ the second term suffices. For $t≤1/4$ the first coefficient is at least $3/8$ and])
    $ 3/8 (t-tau)^2+t/2 ≥ 3/8 (29/50-t)^2+t/2 ≥ 1/8. $
    #b([最后一步由展开得出。因 $|z|≤1$ 且 $1/8-t/2≥0$，有 $3(t-tau)^2/8≥(1/8-t/2)z^2$。引理得证，等成本必有 $e=e_⋆$。],[The last inequality follows by expansion. Since $|z|≤1$ and $1/8-t/2≥0$, we get $3(t-tau)^2/8≥(1/8-t/2)z^2$. This proves the lemma. Equality with the optimal cost forces $e=e_⋆$.])
    #sec(b([居中扩张],[Symmetric widening]))
    #b([令 $e_s$ 为长 $tau+s$ 的居中捷径。代入恒等式，对 $0≤s≤1/10$ 得],[For a centered chord $e_s$ of length $tau+s$ with $0≤s≤1/10$, substitution gives])
    $ C(e_s)-C(e_⋆)=s^2 (6-3tau-s)/12 ≤ 3s^2/8. $
  ]
  pagebreak()
  [
    #top(b([4　拉长一条捷径的收益],[4  Why widening one chord helps]))
    #tag(b([引理 3],[Lemma 3.])) #b([取 $s=p/10$，令 $v=(e_s,e_⋆,e_⋆)$。在所有 $p in [0,1]$ 上，有],[For $s=p/10$ set $v=(e_s,e_⋆,e_⋆)$. For every $p in [0,1]$,])
    $ E(v,p)+9/2000 p^3 ≤ B(p). $
    #b([基准布局中的三条捷径重合。只要至少一条开通，基准的状态成本都是 $C(e_⋆)$。逐状态和基准比较。],[The reference layout has three identical chords. Its cost in every nonempty state is $C(e_⋆)$. Compare the new layout to this reference state by state.])
    #tab((1.4fr,1fr,1.15fr),
      [#b([事件],[Event])],[#b([概率],[Probability])],[#b([成本变化上界],[Cost change at most])],
      [#b([加长边关闭],[Wider chord closed])],[$1-p$],[$0$],
      [#b([仅加长边开通],[Only wider chord open])],[$p(1-p)^2$],[$3s^2/8$],
      [#b([两种长度均开通],[Both lengths open])],[$p^2 (2-p)$],[$-9s/200$])
    #b([最后一行中，原有的行走方式仍可用，所以任何点对的距离都不会增加。长边左端点至少为 $(1-3/5-1/10)/2=3/20$，右端点至多为 $17/20$。],[In the last row, the original routes remain available, so no distance increases. The wider chord starts at or to the right of $(1-3/5-1/10)/2=3/20$ and ends at or to the left of $17/20$.])
    #b([对 $x in [0,3/20]$ 和 $y in [17/20,1]$，原距离为 $y-x-tau$，新距离至多为 $y-x-tau-s$。再计反向点对，节省至少 $2(3/20)^2 s=9s/200$。],[For $x in [0,3/20]$ and $y in [17/20,1]$ the old distance is $y-x-tau$ and the new distance is at most $y-x-tau-s$. Including reversed pairs saves at least $2(3/20)^2 s=9s/200$.])
    #b([用表中概率加权，代入 $s=p/10$ 后，得到],[Weight the three rows and substitute $s=p/10$ to obtain])
    $ B(p)-E(v,p)≥9/2000 p^3 + 3/4000 p^3 (1-p)(1+5p). $
    #b([最后一项非负，故得结论。这里无须认定 $v$ 本身最优。],[The last term is nonnegative. This comparison requires no optimality assumption on $v$.])
  ]
  pagebreak()
  [
    #top(b([5　分散尺度与三次收益],[5  Spread and the cubic gain]))
    #b([把各状态成本按开通条数求和，得 $S,T,U$，分别含三项、三项和一项。令 $C=C(e_⋆)$。则],[Sum the state costs for one, two and three openings to form $S,T,U$ with three, three and one terms respectively. Put $C=C(e_⋆)$. Then])
    $ E-B=p(1-p)^2 (S-3C)+p^2 (1-p)(T-3C)+p^3 (U-C). $
    #b([由引理 2 与平方和不等式，$S-3C≥R^2/24$。在固定状态下移动端点，成本变化不超过开通边的总位移。因为一条最短路每条捷径至多走一次，把端点间的补行距离加回去即得。交换布局即有反向界。],[Lemma 2 and Cauchy–Schwarz give $S-3C≥R^2/24$. In each state the change in cost is at most the total motion of open chords. A shortest route need use each at most once. Connect the moved endpoints by walking, then interchange the layouts.])
    #b([让开通边都移至 $e_⋆$，得到 $3C-T≤2R$，$C-U≤R$。若改为移到其中一条开通边上，因该边的单独成本至少为 $C$，得 $3C-T≤3D$ 和 $C-U≤2D$。因此],[Moving the open chords to $e_⋆$ gives $3C-T≤2R$ and $C-U≤R$. Moving them instead to one of the open chords, whose individual cost is at least $C$, gives $3C-T≤3D$ and $C-U≤2D$. Therefore])
    $ B-E ≤ p^2 (2-p) R - p(1-p)^2 R^2 / 24, $
    $ B-E ≤ p^2 (3-p)D. $
    #b([对最优布局，左侧至少为 $9p^3/2000$。第二式给出直径下界，第一式右侧严格为正，给出 $R$ 的上界。由三角不等式，$D≤R$。最后配方得],[At a minimum the left side is at least $9p^3/2000$. The second bound forces the diameter lower bound. Strict positivity in the first gives the upper bound on $R$. The triangle inequality gives $D≤R$. Completing the square yields])
    $ (1-p)^2 J ≤ 6p^3 (2-p)^2 - p/24 ((1-p)^2 R-12p(2-p))^2 . $
    #b([这就证明了定理 1。],[This proves Theorem 1.])
  ]
  pagebreak()
  [
    #top(b([6　回到有限路径],[6  Back to finite paths]))
    #b([路径顶点为 $0,…,n-1$。$k$ 条互异的非路径边独立开通，所有边长为 1。$F_n$ 为有序点对的期望距离之和除以 $n^3$，$overline(v)$ 是端点除以 $n$ 后的布局。],[On vertices $0,…,n-1$ take $k$ distinct nonedges, each available independently. All edges have length one. Write $F_n$ for expected total distance over ordered pairs divided by $n^3$, and $overline(v)$ for the endpoints divided by $n$.])

    #tag(b([引理 4],[Lemma 4.])) #b([对任意两个有限布局，有],[For any two finite layouts,])
    $ E(overline(v),p)-E(overline(w),p) ≤ F_n (v,p)-F_n (w,p)+3k p/n. $
    #b([开通 $j$ 条时，有限成本减连续成本介于 $-1/n$ 与 $(1+j)/n$ 之间。一维左端点求积每维误差至多 $1/(2n)$，捷径长度从零变为 $1/n$ 至多增加 $j/n$，见第九篇。两布局相减仅在 $j≥1$ 时需计误差，此时 $(2+j)/n≤3j/n$。取平均即得。],[With $j$ open chords, finite cost minus continuum cost lies between $-1/n$ and $(1+j)/n$. Paper IX bounds quadrature by $1/(2n)$ per coordinate and the toll increase by $j/n$. The empty state cancels. Otherwise $(2+j)/n≤3j/n$. Average over $j$ to prove the lemma.])

    #b([若 $k≤r^2,n≥2r+1$，第九篇保证任意连续布局 $u$ 都有合法近似 $w$，每个端点误差至多 $(2r+2)/n$。由位移界与引理 4，任一有限最优布局 $v$ 满足],[For integers $k≤r^2,n≥2r+1$, Paper IX rounds any $u$ to a legal $w$ with coordinate errors at most $(2r+2)/n$. The motion bound and Lemma 4 give every finite minimizer $v$])
    $ E(overline(v),p)≤ E(u,p)+k p(4r+7)/n. $
    #boxnote[#tag(b([定理 5],[Theorem 5.])) #b([取 $k=3,r=2$。当 $n≥5$ 且 $n p^2 ≥ 20000$，有],[Take $k=3,r=2$. If $n≥5$ and $n p^2 ≥ 20000$, then])
      $ 3p/4000 ≤ D(overline(v))≤ R(overline(v)), quad (1-p)^2 R(overline(v))<48p. $
    ]
    #b([证明　取引理 3 的布局为 $u$。误差 $45p/n≤9p^3/4000$，至少保留一半收益，再用第 5 节的两个上界。],[Proof. Use the trial layout of Lemma 3. The error $45p/n≤9p^3/4000$ preserves at least half the gain. Apply the two bounds in Section 5.])
  ]
  pagebreak()
  [
    #top(b([7　全局回归的两个限制],[7  Two tests for global re-entry]))
    #b([设 $0<a<b<c≤1$。同一连续布局 $u$ 在 $a,c$ 全局最优，在 $b$ 输给 $w$ 至少 $d>0$。由定理 1，$3c/2000≤D(u)≤R(u)<48a/(1-a)^2$。故必须有],[Let $0<a<b<c≤1$. Suppose $u$ minimizes at $a,c$ and loses to $w$ by at least $d>0$ at $b$. Theorem 1 gives $3c/2000≤D(u)≤R(u)<48a/(1-a)^2$. Necessarily])
    $ c(1-a)^2<32000 a. $

    #b([若有限图满足 $n≥5,n a^2 ≥ 20000$，由定理 5 同理得 $c(1-a)^2<64000 a$。常数较大，主要排除首个概率非常小的情形。],[On finite paths with $n≥5,n a^2 ≥ 20000$, Theorem 5 likewise gives $c(1-a)^2<64000 a$. These large constants mainly exclude very small first probabilities.])
    #sec(b([定理 6　开通条数与损失],[Theorem 6. State counts and loss]))
    #b([回到连续模型。令 $X,Y,Z$ 为 $u$ 减 $w$ 的 $S,T,U$ 差值，$L$ 为对应标签的 $delta$ 之和。则],[In the continuum let $X,Y,Z$ be the differences of $S,T,U$ for $u$ minus $w$. Let $L$ sum the matched endpoint distances $delta$. Then])
    #boxnote[
      $ X<0, quad Y>0, quad Z≤0 quad (c<1 => Z<0), $
      $ d ≤ 4b(b-a)(c-b)L. $
    ]
    #b([证明　令 $G(p)=(1-p)^2 X+p(1-p)Y+p^2 Z$，则成本差是 $p G(p)$。记 $K=Y-X-Z$。在 $a,c$ 间对二次式插值，因两端非正，],[Proof. Write $G(p)=(1-p)^2 X+p(1-p)Y+p^2 Z$. The cost difference is $p G(p)$. Put $K=Y-X-Z$. Interpolate this quadratic between its nonpositive values at $a,c$ to get])
    $ 0<d/b≤ G(b) ≤ K(b-a)(c-b). $
    #b([故 $G$ 严格凹。由弦斜率递减，$G(0)<0$，$G(1)≤0$，且当 $c<1$ 时后者严格小于零。由于 $G(b)>0$，必有 $Y>0$。位移界给出 $|X|≤L, |Y|≤2L, |Z|≤L$，故 $K≤4L$。],[Thus $G$ is strictly concave. Decreasing secant slopes give $G(0)<0$ and $G(1)≤0$, strictly if $c<1$. Positivity at $b$ forces $Y>0$. Motion bounds give $|X|≤L, |Y|≤2L, |Z|≤L$, hence $K≤4L$.])
  ]
  pagebreak()
  [
    #top(b([8　一个能反超却无法夺冠的例子],[8  A pair that changes rank]))
    #b([作为独立数值核对，取以下两组端点，所有坐标均除以 8。],[As an independent computational check, take the following pairs with every coordinate divided by eight.])
    $ u: (0,5),(0,6),(3,5), quad w: (0,3),(0,7),(3,7). $
    #b([程序得到 $(X,Y,Z)=1/98304 (-2192,7552,-2096)$。下图绘制 $E(u,p)-E(w,p)$ 的千倍。],[The audit gives $(X,Y,Z)=1/98304 (-2192,7552,-2096)$. The plot shows $1000(E(u,p)-E(w,p))$.])
    #align(center,image("example.svg",width:80%))
    #tab((0.6fr,1.45fr,1.9fr),[$p$],[$E(u,p)-E(w,p)$],
      [#b([两者较优值减网格最优值],[Better cost minus grid minimum])],
      [$1/5$],[$-29/51200$],[$2019/128000$],
      [$1/2$],[$17/4096$],[$571/24576$],
      [$4/5$],[$-23/12800$],[$6461/192000$])
    #b([网格取 $0,1/8,…,1$，包含 45 种端点对。允许重复并忽略标签排列，得到 16,215 组三元组。右列均严格为正，故两者在三个概率上都被可行对手击败。],[The grid $0,1/8,…,1$ has 45 chord types. Repetition is allowed. Ignoring label permutations gives 16,215 triples. Every entry in the final column is positive, so both candidates lose to feasible rivals at each probability.])
    #small[#b([这组计算只说明两两比较能满足定理 6 的符号要求，无法由此推出全局回归。],[The computation illustrates the sign test in Theorem 6. A pairwise switch alone cannot establish global re-entry.])]
  ]
  pagebreak()
  [
    #top(b([9　核验范围与文献],[9  Verification and references]))
    #b([形式化项目复用了第九篇的 11 个模块，新增 9 个模块。Lean 4.19.0 和 Mathlib v4.19.0 完成两次独立重建，59 份公理报告仅涉及标准公理。主要声明如下。],[The project reuses 11 modules from Paper IX and adds nine. Two independent builds with Lean 4.19.0 and Mathlib v4.19.0 yielded 59 dependency reports using only standard axioms. Key declarations follow.])
    #tab((0.96fr,1.96fr),
      [#b([模块],[Modules])],[#b([声明],[Declarations])],
      [Gain, Single],[ray_integral, single_formula],
      [Anchor],[gap_formula, coercive, unique_anchor],
      [Tails, States],[rectangles, mixed, improvement],
      [Dispersion, ScaleLaw],[lower_cost, bounds, spread, cubic],
      [Relative, ScaleLaw],[relative_grid, scaled_transfer, grid_spread],
      [ScaleLaw],[common_bound, grid_common_bound],
      [SpreadMain],[interpolation, signs, losses])
    #b([第 8 节为独立脚本复算。把区间放大 8 倍，用 0–1 广度优先搜索求格点距离。每对单位小段上的距离是经四种端点走法的最小值，同段时再与直达距离比较。切换线只可能在 $x,y,x±y$ 为半整数的地方出现。将每个方格四等分，各小方格再沿两条对角线分开，按 16 个三角形的顶点均值积分。],[Section 8 uses a separate script outside Lean. Scale lengths by eight. Compute grid distances by 0–1 BFS. For a pair of unit segments, minimize the four affine endpoint routes and include direct travel on the same segment. Switch lines have $x,y$ or $x±y$ in multiples of $1/2$. Quarter each square, split each part on both diagonals and integrate on the 16 triangles by vertex means.])
    #sec(b([相关研究与声明],[Context and disclosure]))
    #small[
      #b([连续平均距离及细分极限的背景见文献 1。本文采用文献 2 的随机开通模型与极限框架。],[For continuous mean distance and subdivision limits see reference 1. We build on the independent availability model and limit framework in reference 2.])

      1. #link("https://doi.org/10.1007/s00025-023-01902-w")[D. Garijo, A. Márquez and R. I. Silveira. Continuous Mean Distance of a Weighted Graph. Results in Mathematics 78, 139 (2023). ↗]

      2. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/c7f12f6a18ba94947a8ceef8d4e687f68c43258f/continuum")[Z. Zhang. Continuum limits and re-entry of optimal shortcut layouts on paths. Paper IX (2026), working manuscript. ↗]

      #b([作者发起并指导项目。ChatGPT 协助推导、证明、形式化、复算、制图及双语写作。未经同行评审，不主张优先权。],[The author initiated and directed the project. ChatGPT assisted with derivations, proofs, formalization, computation, figures and bilingual drafting. No peer review or priority claim.])
    ]
  ]

}
