#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([三条随机捷径的共端点结构何时失效？],[When do three stochastic shortcuts lose their common endpoint?])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第十三篇],[STOCHASTIC SHORTCUTS ON A PATH  /  XIII])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.14]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(14.8pt,15.0pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(18.6pt,16.5pt),justify:true,spacing:0.81em)
  show math.equation.where(block:true): set block(above:0.78em,below:0.78em)
  let sec(t)=block(above:18pt,below:12pt,text(font:sans,weight:"bold",size:14pt,fill:teal,t))
  let top(t)=block(above:0pt,below:13pt,text(font:sans,weight:"bold",size:19.2pt,fill:navy,hyphenate:false,t))
  let tag(t)=text(font:sans,weight:"bold",fill:teal,t)
  let boxnote(t)=block(width:100%,inset:(x:11pt,y:8pt),fill:rgb("#eef7f6"),stroke:(left:2.3pt+teal),t)
  let small(t)=block(text(size:b(11.1pt,11.3pt),fill:muted,t))
  let tab(cols,..args)=block(width:100%,
    text(size:b(12.2pt,12.2pt),table(columns:cols,align:center+horizon,inset:6.5pt,stroke:none,
    fill:(x,y)=>if y==0 {rgb("#d9eae9")} else if calc.odd(y) {rgb("#f2f6f8")} else {white},..args)))
  [
    #top(title)
    #text(font:sans,size:12pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,size:10pt,fill:muted)[#b([组合优化 · 连续网络 · Lean 4],[Optimization · Continuous networks · Lean 4])]
    #sec(b([摘要],[Abstract]))

    #b([在单位区间上放置三条免费双向捷径，各自以概率 $p$ 独立开通。若目标是最小化两独立均匀点之间的期望最短距离，最好的三条捷径能否共用一个端点？我们给出两个方向的严格概率界，并证明固定共端点布局的最优性不会回归。],[Three bidirectional, zero-cost shortcuts open independently on the unit interval with probability $p$. We minimize the expected shortest distance between two independent uniform points. We bound the parameter range where a common endpoint can be optimal and rule out a return to optimality for any fixed layout with such an endpoint.])

    #image("layouts.svg",width:100%)

    #small[#b([图 1　外侧共端点 H、内侧共端点 M 和四点竞争布局 B。圆环标出公共端点。弧线交叉处不连通，图中间距只作示意。],[Figure 1. Outer hub H, inner hub M and four-site competitor B. Rings mark shared endpoints. Arc crossings do not create vertices. Spacings are schematic.])]
    #v(9pt)

    #boxnote[
      #b([当 $0<p≤5 times 10^(-8)$ 时，最优布局属于唯一的 H 型等价类。当 $19/50≤p<1$ 时，一个明确的 B 型布局严格优于所有 H 型和 M 型布局。在 $p=1/2$ 时，这一差距足以排除至少 14,200 个顶点的有限路径图上的任何共端点最优布局。],[For $0<p≤5 times 10^(-8)$ there is exactly one optimal H orbit. For $19/50≤p<1$ an explicit B beats every H and M. At $p=1/2$ the gap also excludes a common vertex in every optimum on finite paths of at least 14,200 vertices.])
    ]
    #v(7pt)

    #b([我们没有求出最后一个允许共端点最优解的概率，也没有证明 B 在全部布局中最优。],[The last probability below one admitting a hub optimum remains undetermined. We do not prove global optimality of B.])
  ]
  pagebreak()
  [
    #top(b([1　模型与结论],[1  Model and results]))

    #b([布局 $u$ 有三条带标号的弦 $(l_i,r_i)$，满足 $0≤l_i≤r_i≤1$。允许弦重复或退化。给定开通集合 $S$，沿区间按长度计费，可零成本双向通过开通弦。记相应最短距离为 $d_S$。令 $q=1-p$，则目标为],[A layout $u$ consists of three labelled chords $(l_i,r_i)$ with $0≤l_i≤r_i≤1$. Repetitions and loops are allowed. For open set $S$, motion along the interval costs length, and every open chord is free in both directions. Let $d_S$ be the resulting shortest distance. Write $q=1-p$ and minimize])

    $ E_(p)(u)=sum_(S subset.eq {1,2,3}) p^(abs(S)) q^(3-abs(S)) integral_0^1 integral_0^1 d_(S)(s,t) dif t dif s. $

    #b([端点与概率的联合连续性以及可行集的紧性保证存在全局最优解，见第九篇。以下所说的共端点是指存在一个点，同时是三条弦的端点。反射与重标号不改变目标。],[Joint continuity in the endpoints and probability, together with compactness, gives a global minimizer by Paper IX. A hub is a point incident to all three chords. Reflection and relabelling preserve energy.])
    #sec(b([定理 1　概率范围与唯一性],[Theorem 1. Ranges and uniqueness]))

    #b([设 $p_0=1/20000000$，$p_1=19/50$。在 $(0,p_0]$，每个最优解都与唯一一组严格有序的 H 坐标等价。对每个 $p∈[p_1,1)$，可选定一个布局 B，使所有共端点布局 $u$ 都满足],[Set $p_0=1/20000000$ and $p_1=19/50$. On $(0,p_0]$ every optimum is equivalent to a unique strictly ordered H. On $[p_1,1)$ one B, depending only on $p$, satisfies for every hub layout $u$])

    $ E_(p)("B")+p(1-p)(p-3/8)/400 < E_(p)(u). $

    #b([存在最大的 $p_star∈[p_0,p_1)$ 使得某个共端点布局在 $p_star$ 全局最优。对任一固定共端点布局，整个 $(0,1]$ 中至多有一个概率使它全局最优。],[There is a largest $p_*∈[p_0,p_1)$ admitting a globally optimal hub below one. Any fixed hub layout is globally optimal at most once on $(0,1]$.])

    #small[#b([第 2–6 节证明排除界，第 7–8 节证明不回归，第 9–11 节给出低概率界，第 12 节推导有限图结论。],[Sections 2–6 prove exclusion, 7–8 prove non-return, 9–11 establish the low-probability result and 12 treats finite graphs.])]
    #v(7pt)
    #boxnote[#b([“至多一次”指固定每条捷径的两个端点，只改变开通概率。它仍允许两套不同的共端点布局分别在两个概率下最优。],[“At most once” holds the endpoints fixed and changes only the opening probability. It still allows two different hub layouts to minimize at different probabilities.])]
  ]
  pagebreak()
  [
    #top(b([2　共端点布局的精确成本],[2  Exact costs at a hub]))

    #b([对于 $0≤l≤r≤1$，令 $t=r-l$。一条开通弦相对无弦平均距离 $1/3$ 的变化为],[For $0≤l≤r≤1$ put $t=r-l$. The change from the baseline mean distance $1/3$ due to one open chord is])

    $ F(l,r)=-t(1-t)/2-t^3/12+t(l+r-1)^2/2. $

    #b([可将节省量写成 $(v-u-|u-l|-|r-v|)_+$ 及其反向项之和并积分，见 #raw("single_formula")。当多个点被免费连成一体，则相邻点间的 $F$ 可相加。事实上，从最右连通点再接向右侧时，原有的最短距离等于经过该点的左右两段之和，新增节省量恰等于单独开通新段的节省量。逐段归纳即可，见 #raw("join_area")。],[Integrate the saving $(v-u-abs(u-l)-abs(r-v))_+$ and its reverse, as in #raw("single_formula"). When a set of sites is connected at zero cost, the changes $F$ add over consecutive points. Extending the rightmost point to a new point on its right adds exactly the saving from that new segment alone. The old distance across the cut factors through the old rightmost point. Iterate this identity, proved in #raw("join_area").])

    #b([反射并重排后只有两种情况。设 $0≤a≤x≤y≤z≤1$，简记 $F_(a x)=F(a,x)$。将各状态按开通概率求和，写 $E_p=1/3+p C_p$，有],[Reflect and reorder. There are only two cases. Set $0≤a≤x≤y≤z≤1$, abbreviate $F_(a x)=F(a,x)$ and write $E_p=1/3+p C_p$. Summing over open sets gives])

    $ H_p= F_(a x)+q F_(a y)+q^2 F_(a z)+p F_(x y)+p q F_(x z)+p F_(y z), $

    $ M_p= F_(a x)+F_(x y)+q F_(x z)+p F_(y z). $

    #b([H 的三条弦都从 $a$ 出发。以 $F_(x z)$ 为例，它出现当且仅当 $x,z$ 对应的弦都开通而 $y$ 对应的弦关闭。M 的三条弦为 $a x,x y,x z$，其中 $a x$ 独立贡献。若公共点右侧只有一条弦，先反射。退化弦可分到任一侧，故弱序公式覆盖全部边界。],[H joins $a$ to the other three sites. For example, $F_(x z)$ occurs exactly when the chords to $x,z$ open and the one to $y$ stays closed. M uses $a x,x y,x z$, with $a x$ contributing independently. Reflect if there is only one right arm. A loop may be assigned to either side, so weak order covers all boundary cases.])
  ]
  pagebreak()
  [
    #top(b([3　四点竞争布局],[3  The four-site competitor]))

    #b([取 $0≤a≤1/2$，令 $l=(1-2a)/3$，$b=a+l$，$c=b+l$，$d=c+l=1-a$。四点等距，$b+c=1$。我们用三条弦],[Take $0≤a≤1/2$. Set $l=(1-2a)/3$, $b=a+l$, $c=b+l$, $d=c+l=1-a$. These four sites are equally spaced and $b+c=1$. Use the chords])

    $ "B"(a)={(a,c),(a,d),(b,d)}. $

    #b([这三条弦全开时连通四点。只开一条时，三种节省都来自跨度较大的弦。只开两条时，$a c,a d$ 与 $a d,b d$ 两种组合都有公共端点，其成本由上一节确定。剩余的 $a c,b d$ 需要估计重叠。令],[All three open chords connect the four sites. With just one chord open, each possible chord spans at least two gaps. Two of the three pairs have a common endpoint and Section 2 applies. The remaining pair $a c,b d$ needs an overlap estimate. Put])

    $ J=(b-l)(2b l-l^2)+b l^2-l^3/3. $

    #b([把开通数相同的状态相对基线的变化相加，得到下表的上界。],[Sum the changes from baseline for states with the same number of open chords. The resulting upper bounds are])
    #tab((.7fr,2.4fr),b([开通数],[Open]),b([变化量之和的上界],[Bound on the sum of changes]),
      [1],[$S=2 F_(a c)+F_(a d)$],
      [2],[$T=4 F_(a c)+2 F_(c d)+2J$],
      [3],[$U=2 F_(a b)+F_(b c)$])

    #b([其中用到了反射对称性 $F_(a c)=F_(b d)$ 和 $F_(a b)=F_(c d)$。所以],[Here reflection gives $F_(a c)=F_(b d)$ and $F_(a b)=F_(c d)$. Thus])

    $ E_(p)("B"(a))≤1/3+p R_(p)(a), quad R_(p)(a)=q^2 S+p q T+p^2 U. $

    #boxnote[#b([只要构造一个成本严格低于所有共端点布局的可行解，就能把它们全部排除，无需解出六个端点的最优坐标。],[One feasible competitor with cost strictly below the entire hub family excludes that family without solving for all six optimal endpoints.])]
  ]
  pagebreak()
  [
    #top(b([4　交叉弦的重叠积分],[4  Overlap of crossing chords]))

    #b([设 $s≤t$。单弦 $a c$ 节省的距离和一个截断函数分别为],[For $s≤t$, the saving from $a c$ and a useful truncated function are])

    $ A=(t-s-abs(s-a)-abs(c-t))_+, quad K(s)=min(l,max(0,b-s)). $

    #b([由 $a+c=2b$ 和 $c-a=2l$，去掉正部前的表达式分别不超过 $2(b-s)$ 和 $2l$，所以 $A≤2K(s)$。由于 $b d$ 是 $a c$ 的反射，其节省量 $D≤2K(1-t)$。两条都开通时，节省量至少为两者中的较大值。],[Using $a+c=2b$ and $c-a=2l$, the expression before taking the positive part is bounded by both $2(b-s)$ and $2l$. Hence $A≤2K(s)$. By reflection, the saving $D$ from $b d$ is at most $2K(1-t)$. With both open, the saving is at least the larger of the two.])

    $ max(A,D)≥ A+D-2 min(K(s),K(1-t)). $

    #b([记 $L(s,t)=2 min(K(s),K(1-t))$。逆向时将 $s,t$ 交换。故整个单位正方形上的重复计入量不超过 $L(s,t)+L(t,s)$。固定 $s$，写 $m=K(s)$，代换 $v=1-t$，得],[Write $L(s,t)=2 min(K(s),K(1-t))$. Reverse direction by swapping $s,t$. On the whole square the overcount is bounded by $L(s,t)+L(t,s)$. Fix $s$, put $m=K(s)$ and substitute $v=1-t$. Then])

    $ integral_0^1 L(s,t) dif t=2m(b-m)+integral_(b-m)^b 2(b-v) dif v = 2b m-m^2. $

    #b([外层积分在 $b-l,b$ 处分段。常数段给出 $(b-l)(2b l-l^2)$，斜坡段给出 $b l^2-l^3/3$，余项为零。故总修正不超过 $2J$。这就证明了第 3 节对 $T$ 的上界。],[Split the outer integral at $b-l,b$. The constant part contributes $(b-l)(2b l-l^2)$, the ramp contributes $b l^2-l^3/3$ and the remainder vanishes. This gives the correction $2J$ and proves the bound on $T$ in Section 3.])

    #small[#b([这里只需要上界。额外可用的组合路线不会削弱比较。],[Only an upper bound is needed. Additional routes using both chords can only help the comparison.])]
    #v(7pt)
    #boxnote[#b([具体地，交叉弦同时开通时，平均距离不超过 $1/3+F_(a c)+F_(b d)+2J$。另两对各给出 $1/3+F_(a c)+F_(c d)$。相加并减去三份基线，就得到 $T$。],[The crossing pair contributes at most $1/3+F_(a c)+F_(b d)+2J$. The other pairs each give $1/3+F_(a c)+F_(c d)$. Adding and subtracting three baselines yields $T$.])]
  ]
  pagebreak()
  [
    #top(b([5　把连续概率区间化为有限个不等式],[5  From intervals to finite inequalities]))

    #b([对二次式 $P(p)$，记 $P[u,v]$ 为把 $p,p^2$ 分别替换为 $(u+v)/2,u v$ 后的值。若 $u≤p<v$，令 $r=(p-u)/(v-u)$，则],[For any quadratic $P(p)$ let $P[u,v]$ replace $p,p^2$ by $(u+v)/2,u v$ respectively. If $u≤p<v$, set $r=(p-u)/(v-u)$. Then])

    $ P(p)=(1-r)^2 P[u,u]+2r(1-r)P[u,v]+r^2 P[v,v]. $

    #b([用 $C$ 表示 H 或 M。选定 $a$ 后，令 $P=C-R(a)-G$，其中 $G(p)=(1-p)(p-3/8)/400$。下表给出两种 $C$ 共有的严格下界。末行单独用于有限图。],[Let $C$ denote H or M. For fixed $a$ use $P=C-R(a)-G$, with $G(p)=(1-p)(p-3/8)/400$. Both costs have the following strict lower bounds. The last row will be used separately for finite graphs.])
    #tab((1fr,1fr,1.45fr,1.45fr),[$u$],[$v$],b([下界],[Lower bound]),b([Lean 证书],[Lean file]),
    [0.38],[0.38],[$-0.30295$],[SquaresLow],
    [0.38],[0.70],[$-0.27500$],[SquaresMid],
    [0.70],[0.70],[$-0.25400$],[SquaresHigh],
    [0.70],[1],[$-0.23600$],[SquaresTail],
    [0.50],[0.50],[$-0.28075$],[SquaresHalf])

    #b([当 $0.38≤p<0.70$ 时，取 $a=3/20$。代入第 3 节，$S=-121177/324000$，$T=-29183/54000$，$U=-1589/7200$。直接代入可见前三行的 $R(a)+G$ 系数均小于对应下界。],[For $0.38≤p<0.70$ choose $a=3/20$. Section 3 gives $S=-121177/324000$, $T=-29183/54000$, $U=-1589/7200$. Substitution shows that the three coefficients of $R(a)+G$ are below the bounds in the first three rows.])

    #b([当 $0.70≤p<1$ 时，取 $a_0=(7-sqrt(34))/10$。第 6 节证明第三、四行对应的严格比较及 $P[1,1]≥0$。由于首项的权重严格为正，两段均有 $P(p)>0$。],[For $0.70≤p<1$ choose $a_0=(7-sqrt(34))/10$. Section 6 verifies rows three and four against this choice and proves $P[1,1]≥0$. The first weight is strictly positive on each half-open interval, so $P(p)>0$.])
    #v(7pt)
    #small[#b([0.70 仅用于切换两个比较布局。两个区间相交处的证书都适用，我们没有推断这里出现相变。],[The split at 0.70 is a choice of competitor. Both certificates work at the junction. The junction carries no claim about a transition.])]
  ]
  pagebreak()
  [
    #top(b([6　全域平方证书与最后一个系数],[6  Global certificates and the endpoint]))

    #b([令 $T_(0)(t)=t^2-2t^3/3$，$D(t)=t^2/2-t^3/4$。直接展开得],[Set $T_(0)(t)=t^2-2t^3/3$ and $D(t)=t^2/2-t^3/4$. Expansion gives])

    $ F(l,r)=T_(0)(l)-T_(0)(r)+D(r-l), quad T_(0)(1-t)=1/3-T_(0)(t). $

    #b([合并同一点的项，用反射将负权重改写成正权重加常数。对每个正权重的三次式 $w(A t^2-B t^3)$，选有理数 $s$ 并扣除],[Collect terms at each site and reflect negative weights into positive weights plus constants. From each cubic $w(A t^2-B t^3)$ with positive weight subtract the following term using a rational center $s$])

    $ w B(1-t)(t-s)^2 ≥ 0. $

    #b([余式为二次式。依次按 $a,x,y,z$ 配方，每一步从 $g x^2+d x+e$ 扣除 $(2g x+d)^2/(4g)$。十个证书的每个主元 $g$ 均为正，最后常数严格超过表中对应下界。完整有理数与恒等式由随附程序重建，Lean 从同一批平方非负式独立消元。],[This leaves a quadratic. Complete squares in order $a,x,y,z$, subtracting $(2g x+d)^2/(4g)$ from $g x^2+d x+e$ at each step. All pivots $g$ are positive in all ten certificates. The final constants exceed the tabulated cuts. The supplied script reconstructs the exact identities. Lean independently eliminates the same nonnegative squares.])
    #sec(b([当所有弦开通时],[When every chord opens]))

    #b([此时两种共端点成本都为 $T_(0)(a)+T_(0)(1-z)-1/3$ 加上三个连续间距的 $D$ 之和。取 $l_0=(1-2a_0)/3$，有 $T_0'(a_0)=D'(l_0)$。在 $0≤t≤1$ 上，前述三次式减去在 $s$ 处的切线等于],[Both hub costs become $T_(0)(a)+T_(0)(1-z)-1/3$ plus $D$ on the three consecutive gaps. Put $l_0=(1-2a_0)/3$. Then $T_0'(a_0)=D'(l_0)$. For the unweighted cubic above, the difference from its tangent at $s$ is])

    $ (t-s)^2 (A-B(t+2s)). $

    #b([对 $T_0$ 取 $s=a_0$，对 $D$ 取 $s=l_0$，括号都非负。五段总长为 1，线性项相消，故 $P[1,1]≥0$。其余两项用 $20a_0^2-28a_0+3=0$ 消去高次幂，再用 $0.1169≤a_0≤0.117$ 验证。],[The factors are nonnegative for $T_0$ at $a_0$ and $D$ at $l_0$ on $[0,1]$. The five lengths sum to one, so the linear terms cancel and $P[1,1]≥0$. For the other two coefficients reduce powers with $20a_0^2-28a_0+3=0$ and use $0.1169≤a_0≤0.117$.])
  ]
  pagebreak()
  [
    #top(b([7　为什么公共端点只能在外侧],[7  Why an optimal hub must be outer]))

    #b([设 $0<p<1$ 且一个共端点布局最优。由第 5 节，$p<0.38$。事实上 M 在剩余区间也不可能最优。单弦相对成本在 $[-0.15,0]$ 内。上界来自开通不会增加距离，下界来自单弦最优跨度 $tau=2-sqrt(2)$ 及 $0.58≤tau≤0.6$。],[Suppose a hub minimizes at $0<p<1$. Section 5 gives $p<0.38$. We can exclude M throughout the remaining interval. Each $F$ lies in $[-0.15,0]$ by monotonicity and the single-chord optimum of span $tau=2-sqrt(2)$ with $0.58≤tau≤0.6$.])

    #b([由于 $M$ 对 $p$ 是仿射的，$M[0,0]>-0.30295-0.38 times 0.15$，$M[0,0.38]>-0.30295-0.19 times 0.15$。二者分别超过 $R(3/20)$ 对应的系数，后者分别不超过 $-0.37$ 和 $-0.333$。第三项已在第 5 节处理。插值得出严格比较。这也排除了 H 中的 $a=x$，因为此时它就是 M。],[Since $M$ is affine in $p$, $M[0,0]>-0.30295-0.38 times 0.15$ and $M[0,0.38]>-0.30295-0.19 times 0.15$. These exceed the respective coefficients of $R(3/20)$, at most $-0.37$ and $-0.333$. Section 5 covers the third coefficient. Interpolation proves strict loss. This also excludes $a=x$ in H, which gives M.])
    #sec(b([排除其他边界],[Excluding the remaining faces]))

    #b([下标表示 $H_p$ 的偏导。记 $g(t)=t-3t^2/4$，在 $(0,1]$ 上为正。若 $x=y$，则],[Subscripts below denote partial derivatives of $H_p$. Put $g(t)=t-3t^2/4$, positive on $(0,1]$. At $x=y$ we have])

    $ H_x-H_y=p[g(x-a)+2q x(1-x)+p g(z-x)]>0. $

    #b([在 $y=z$ 时同理有],[Similarly at $y=z$ we have])

    $ H_y-H_z=p[q g(y-a)+p g(y-x)+2y(1-y)]>0. $

    #b([若 $z=1$，则 $H_z>0$，向左移动全部等于 1 的点会降低成本。若 $a=0$，则 $H_a<0$，向右移动即可。其余重合点中，将最左与最右者分别向外移，方向导数严格为负。这与最优解沿任一可行方向的右导数非负矛盾。],[At $z=1$, $H_z>0$, so move the entire cluster at one to the left. At $a=0$, $H_a<0$, so increase $a$. For a remaining tie move its extreme members apart. Each feasible direction has strictly negative derivative, contradicting the one-sided necessary condition.])
  ]
  pagebreak()
  [
    #top(b([8　同一个布局不能再次最优],[8  A fixed hub cannot return]))

    #b([若同一共端点布局在两个正概率下最优，至少其中一个小于 1。按第 7 节反射并重排后，有 $0<a<x<y<z<1$。同样的反射与重标号对每个概率都保持成本。因此在两个概率 $p≠r$ 处，四个偏导都必须为零。写],[If the same hub wins at distinct positive probabilities $p,r$, at least one is below one. By Section 7 we have $0<a<x<y<z<1$ in one fixed orientation. This symmetry preserves costs for all probabilities, so the four partial derivatives vanish at both. Write])

    $ L(u,v)=2u(1-u)-g(v-u), quad D_("R")(u,v)=g(v-u)-2v(1-v). $

    #b([它们分别表示 $F$ 对左、右端点的偏导。对任一参数 $t∈{p,r}$，取 $y,x$ 两个方程],[These are the partial derivatives of $F$. The equations for $y,x$ at either $t∈{p,r}$ give])

    $ 0=(1-t)D_("R")(a,y)+t[D_("R")(x,y)+L(y,z)], $

    $ 0=D_("R")(a,x)+t L(x,y)+t(1-t)L(x,z). $

    #b([第一式在两处为零，故 $D_("R")(a,y)=0$ 且 $g(y-x)=g(z-y)$。差值因子 $1-3(z-x)/4$ 为正，所以两间距相等，记为 $h$。又 $2y(1-y)=g(y-a)≤1/3$，故 $y$ 不在 $[1/4,3/4]$，从而 $h<1/4$。于是 $g(2h)>g(h)$，即 $L(x,y)>L(x,z)$。],[The affine equation forces $D_("R")(a,y)=0$ and $g(y-x)=g(z-y)$. The difference factor $1-3(z-x)/4$ is positive, so the gaps agree, say $h$. Also $2y(1-y)=g(y-a)≤1/3$, which excludes $y∈[1/4,3/4]$. Thus $h<1/4$, giving $g(2h)>g(h)$ and $L(x,y)>L(x,z)$.])

    #b([固定 $a$ 后，$D_("R")(a,v)$ 是严格凸二次式，在 $a$ 处为负，在 $y$ 处为零。因此 $D_("R")(a,x)<0$。第二式消元得],[For fixed $a$, the strictly convex quadratic $D_("R")(a,v)$ is negative at $a$ and zero at $y$. Hence $D_("R")(a,x)<0$. Eliminating between the second equations gives])

    $ D_("R")(a,x)=-p r L(x,z), quad L(x,y)=(p+r-1)L(x,z). $

    #boxnote[#b([前式推出 $L(x,z)>0$，后式和 $p+r≤2$ 推出 $L(x,y)≤L(x,z)$，矛盾。这里也允许第二个概率等于 1。],[The first identity forces $L(x,z)>0$. The second and $p+r≤2$ give the opposite inequality to $L(x,y)>L(x,z)$. This also covers one probability equal to one.])]
  ]
  pagebreak()
  [
    #top(b([9　低概率下的比较量],[9  Low-probability estimates]))

    #b([以下列出第十一、十二篇已证明的输入。取 $A=(1-tau)/2$，$B=1-A$。把一条弦 $(l,r)$ 换成坐标 $t=r-l-tau$，$s=l+r-1$。两弦的端点绝对差之和等于新坐标差的最大范数，记此距离为 $delta$。令],[We recall the inputs proved in Papers XI and XII. Set $A=(1-tau)/2$, $B=1-A$. For a chord $(l,r)$ put $t=r-l-tau$ and $s=l+r-1$. The sum of absolute endpoint differences between two chords equals the maximum norm in these coordinates. Denote this distance by $delta$. Set])

    $ alpha=(2-tau)/4, quad beta=tau/2, quad V=(10-11tau)/7, quad h=V p. $

    #b([记 $Q(w)$ 为将三个坐标值从小到大排列后，到 $(-h,0,h)$ 的平方距离。令 $m_1=tau-1/2$，$m_2=1-3tau/2$。对每一对弦，记 $X=abs(Delta t)$，$Y=abs(Delta s)$。定义],[Write $Q(w)$ for squared distance from the three sorted entries to $(-h,0,h)$. Put $m_1=tau-1/2$, $m_2=1-3tau/2$. For each chord pair use $X=abs(Delta t)$ and $Y=abs(Delta s)$. Define])

    $ f=sum_(i<j) [alpha V X+beta V Y-m_1 X-m_2 (Y+min(X,Y))], $

    $ cal(E)(u)=p alpha Q(t)+p beta Q(s)+p^2 f. $

    #b([这里 $f≥0$，反射后不变，共端点同侧时为零。反射后可设所有左端点距第一个至多 $50f$。若 $u$ 为最优解且两布局每条弦离 $(A,B)$ 均不超过 $4p$，逐弦移动不超过 $d$，则第十二篇的比较式给出],[Here $f≥0$ is reflection invariant and vanishes for an outer hub. Orient so that each left endpoint is within $50f$ of the first. If $u$ is optimal, both layouts are within $4p$ of $(A,B)$ chordwise and corresponding chords move by at most $d$, Paper XII gives])

    $ cal(E)(u) ≤ cal(E)(v)+5600p^3 d. $

    #b([下文设 $0<p≤p_0$。第十一篇给出的最优弦半径上界 $V p+sqrt(32000000p^3)$ 不超过 $3p$，故上式适用。],[Assume $0<p≤p_0$ henceforth. By Paper XI the optimal radii are at most $V p+sqrt(32000000p^3)≤3p$, as required.])
  ]
  pagebreak()
  [
    #top(b([10　用最优解自身的误差收紧估计],[10  A comparison adapted to the error]))

    #b([关键是让比较布局的移动量随未知误差缩小。取 $R=sqrt(4cal(E)(u)/p)$。因为 $alpha,beta≥1/4$，立即有],[The key is to make the required displacement shrink with the unknown error. Put $R=sqrt(4cal(E)(u)/p)$. Since $alpha,beta≥1/4$,])

    $ Q(t)≤R^2, quad Q(s)≤R^2, quad 4p f≤R^2. $

    #b([按 $t$ 排序，依次给三条弦分配目标值 $w_i=-h,0,h$。每个 $t_i$ 到 $w_i$ 至多差 $R$，且每个 $s_i$ 都在 $[-h-R,h+R]$ 内。两个排序不必预先相同。],[Sort by $t$ and assign the targets $w_i=-h,0,h$ in that order. Each $t_i$ is within $R$ of $w_i$ and all $s_i$ lie in $[-h-R,h+R]$. The two orders need not be assumed equal.])
    #sec(b([控制两个坐标的偏差],[Aligning the two coordinates]))

    #b([在 $t$ 的最大点有 $s_i-t_i≤2R$，最小点有 $s_i-t_i≥-2R$。由于 $s_i-t_i=2(l_i-A)$，第 9 节的朝向保证任意两点的差值相差至多 $200f$。所以所有标号同时满足],[At the largest $t$ we have $s_i-t_i≤2R$ and at the smallest $t$ we have $s_i-t_i≥-2R$. As $s_i-t_i=2(l_i-A)$, our orientation bounds the variation of these differences by $200f$. Thus for every label])

    $ abs(s_i-w_i)≤3R+200 f. $

    #b([取比较布局 $v_i=(A,B+w_i)$。它在两坐标上的误差均为零，且 $f(v)=0$。代入比较式并利用 $4p f≤R^2$，得],[Use the feasible competitor $v_i=(A,B+w_i)$. Both coordinate errors vanish and $f(v)=0$. Apply the comparison inequality and $4p f≤R^2$ to obtain])

    $ p R^2/4 ≤ 5600p^3 (3R+200f), $

    $ (1-1120000p)R^2 ≤ 67200p^2 R. $

    #boxnote[#b([当 $R=0$ 时结论直接成立。否则除以 $R$，利用 $1-1120000p≥0.944$，得到 $R≤72000p^2≤0.0036p$。],[If $R=0$ the bound is immediate. Otherwise divide by $R$ and use $1-1120000p≥0.944$ to get $R≤72000p^2≤0.0036p$.])]
  ]
  pagebreak()
  [
    #top(b([11　从接近到重合],[11  From proximity to coincidence]))

    #b([令 $d=50f$。由前节，$d≤0.0002p$。把所有左端点移到第一个左端点，得到布局 $v$，每条弦移动至多 $d$。前述半径界保证其可行且半径仍小于 $4p$。此时 $f(v)=0$。],[Put $d=50f$. The preceding bound implies $d≤0.0002p$. Move each left endpoint to the first one, obtaining $v$ with chordwise displacement at most $d$. The radius bound ensures feasibility and radii below $4p$. Now $f(v)=0$.])

    #b([对两个坐标分别沿用原排序来匹配目标，重新排序只会让平方误差更小。每个原残差的绝对值至多为 $R$，故每个 $Q$ 的增量至多是],[For each coordinate keep the old assignment to targets. Resorting can only decrease the squared error. Each original residual is at most $R$ in absolute value, so each $Q$ increases by at most])

    $ 3(2R d+d^2)≤0.023p d. $

    #b([应用第 9 节比较式、$alpha+beta≤2/3$ 以及 $p≤p_0$，得],[Apply Section 9 with $alpha+beta≤2/3$ and $p≤p_0$ to get])

    $ p^2 d/50 ≤ (0.023 times 2/3+5600 p)p^2 d. $

    #b([括号中的系数小于 $1/50$。所以 $d=0$，原布局就已共用左端点。又 $h≥p/3>2R$，三条弦的长度严格分离。半径界把有序坐标限制在],[The coefficient is below $1/50$. Thus $d=0$ and the original left endpoints coincide. Since $h≥p/3>2R$, all spans are distinct. The radius estimate puts the ordered coordinates in])

    $ 1/5≤a≤1/4, quad 3/4<x<y<z<4/5. $

    #b([它们是 $H_p$ 的内点驻点。第十二篇的 #raw("unique_critical") 证明该区域在 $0<p≤1/1000$ 时至多有一个驻点。其证明将两个驻点的梯度差与坐标差作内积，三条长弦的正项严格控制短弦可能的负项。结合存在性即得唯一等价类。],[This is an interior critical point of $H_p$. Paper XII, #raw("unique_critical"), gives at most one such point in this sector for $0<p≤1/1000$. In the pairing of gradient differences with coordinate differences, the three long spans dominate the negative contributions of shorter spans. Existence now gives one orbit.])
  ]
  pagebreak()
  [
    #top(b([12　回到有限路径图],[12  Back to finite paths]))

    #b([路径有 $n$ 个顶点，编号为 $0,dots,n-1$。选三条互异、非相邻的无向捷径，每条以概率 $p$ 独立开通，通行与普通边一样计一步。独立均匀抽取起终点，目标为期望步数除以 $n$。把顶点 $i$ 画在 $i/n$，所得连续布局记为 $hat(v)$。],[Number the $n$ vertices from $0$ through $n-1$. Choose three distinct undirected shortcuts between nonadjacent vertices. Each opens independently with probability $p$ and costs one hop when used. Minimize the expected number of hops for independent uniform vertices, divided by $n$. Write $hat(v)$ for the continuous layout drawn at $i/n$.])
    #sec(b([定理 2　有限图排除界],[Theorem 2. Finite exclusion]))

    #b([设 $n≥5$，布局 $v$ 距有限最优值至多 $epsilon$。由第九篇的 #raw("near_bound")，令捷径数为 3，网格参数为 2。对每个可行连续布局 $w$ 都有],[Let $n≥5$ and let $v$ be within $epsilon$ of the finite minimum. Use #raw("near_bound") from Paper IX with three chords and grid parameter two. For every feasible continuous layout $w$,])

    $ E_(p)(hat(v))≤E_(p)(w)+(2+39p)/n+epsilon. $

    #b([共顶点必然画成共端点，故对 $0.38≤p<1$，若 $(2+39p)/n+epsilon≤p G(p)$，定理 1 立即排除共顶点。这一判据对近似最优解也有效。],[A shared vertex draws to a hub. On $0.38≤p<1$, Theorem 1 therefore excludes any shared vertex whenever $(2+39p)/n+epsilon≤p G(p)$. This applies even to near minimizers.])
    #sec(b([开通概率为一半时的加强界],[Sharper bound at one half]))

    #b([令 $p=1/2$，取 $a,b,c,d=3/20,23/60,37/60,17/20$。第 3 节给出上界，第 5 节末行给出下界。],[With $p=1/2$ take the sites $3/20,23/60,37/60,17/20$. Section 3 and the final certificate in Section 5 yield])

    $ E_(p)("B")≤24811/129600, quad E_(p)("hub")>4631/24000. $

    $ 4631/24000-24811/129600=491/324000>303/200000>43/(2 times 14200). $

    #boxnote[#b([所以，$n≥14200$ 时没有任何共顶点布局达到有限最优值。该条件是充分的。],[It follows that no optimum shares a vertex when $n≥14200$. This size condition is sufficient.])]
  ]
  pagebreak()
  [
    #top(b([13　最后一个共端点概率],[13  The last hub probability]))

    #b([在 $[p_0,p_1]$ 与可行布局集的乘积中，考虑所有满足下列两个条件的 $(p,u)$。],[In the product of $[p_0,p_1]$ with the feasible layout space consider pairs $(p,u)$ satisfying both conditions below.])
    + #b([对每个可行布局 $v$，有 $E_(p)(u)≤E_(p)(v)$。],[For every feasible layout $v$ we have $E_(p)(u)≤E_(p)(v)$.])
    + #b([第一条弦的某个端点也是其余两条弦的端点。],[Some endpoint of the first chord is incident to both remaining chords.])

    #b([第一条是连续不等式所定义闭集的交，第二条是坐标等式的有限交并。因此该集合紧。其投影在 $p_0$ 处非空，在 $p_1$ 处为空。投影有最大值 $p_star$，且第 5 节排除了从 $p_1$ 到 1 之前的任何更大概率。],[The first condition intersects closed sets defined by continuous inequalities. The second uses finite unions and intersections of coordinate equalities. The resulting set is compact. Its projection contains $p_0$ and omits $p_1$, so it has a maximum $p_star$. Section 5 excludes every larger probability below one outside this interval.])

    $ 5 times 10^(-8)≤p_star<0.38. $
    #sec(b([尚未解决的三个问题],[Three open questions in this analysis]))
    + #b([在 $p_star$ 之前，允许某个共端点最优解的概率集合是否连通？第 8 节只排除了同一布局的回归。],[Is the set of probabilities admitting an optimal hub connected below one? Section 8 excludes only a return by the same layout.])
    + #b([临近 $p_star$ 时，有没有一支非共端点最优解与共端点解并列？紧性本身不能排除两支布局趋于重合。],[Can a non-hub tie a hub at $p_star$? Compactness alone allows distinct branches to approach the same limiting layout.])
    + #b([四点竞争布局在哪些概率下有机会全局最优？这里允许其他布局使用多至六个不同端点。],[Can a four-site competitor ever win globally against layouts using up to six distinct endpoints?])

    #small[#b([本文对 $p=1$ 只作系数比较和固定布局的回归分析。我们没有给出该点的完整最优分类。],[At $p=1$ we use a coefficient comparison and the fixed-layout argument. The complete set of minimizers there is undetermined here.])]
  ]
  pagebreak()
  [
    #top(b([附录 A　如何重建有理数证书],[Appendix A. Rebuilding the certificates]))

    #b([每行按 $a,x,y,z$ 的顺序给出四个整数，统一除以 100000。它们只用于选择平方项的中心。第 6 节每个 $s$ 等于用该行坐标计算出的相应自变量 $t$，例如 $1-x$ 或 $y-a$。],[Each tuple lists four integers in the order $a,x,y,z$. Divide by 100000. These are centers for the square terms only. Compute each $s$ of Section 6 by evaluating the associated argument $t$, such as $1-x$ or $y-a$, at this tuple.])
    #tab((.8fr,.48fr,2.7fr),b([系数],[Row]),b([型],[Type]),b([中心坐标分子],[Center numerators]),
      [Low],[H],[19057, 60922, 77010, 87697],
      [Low],[M],[10915, 34553, 74227, 86217],
      [Mid],[H],[17357, 52878, 74086, 88542],
      [Mid],[M],[11168, 35421, 71472, 87331],
      [High],[H],[15682, 47234, 70822, 88811],
      [High],[M],[11389, 36183, 68596, 88005],
      [Tail],[H],[13481, 41327, 66681, 88626],
      [Tail],[M],[11559, 36774, 65751, 88298],
      [Half],[H],[17959, 55424, 75081, 88401],
      [Half],[M],[11107, 35213, 72170, 87097])

    #b([复算程序先逐项重建三次多项式，再作四次配方，并检查每个剩余常数及每个平方项与 Lean 文件的对应关系。该过程只用整数与分数。],[The audit reconstructs each cubic term, completes four squares, verifies the residual constants and matches the square expressions to the Lean files. This step uses integer and rational arithmetic.])

    #b([第二个独立检查枚举开通集合，在端点划分的矩形上积分最短路的仿射下包络。对第 12 节的布局，所得精确值为 $24811/129600$。Lean 用相同数值的上界即可，无需调用外部积分程序。],[A separate check enumerates open sets and integrates lower envelopes of affine path lengths on rectangles split at chord endpoints. It gives exactly $24811/129600$ in Section 12. Lean needs only the matching upper bound and does not call the external integrator.])
  ]
  pagebreak()
  [
    #top(b([附录 B　核验入口与前作],[Appendix B. Verification and sources]))

    #b([工程保留了第十二篇的全部 50 个 Lean 模块，新增 26 个。使用 Lean 4.19.0 与 Mathlib v4.19.0，运行 #raw("lake env python3 verify.py")。149 条公理报告覆盖 145 个不同声明，依赖仅涉及 #raw("propext")、#raw("Classical.choice") 和 #raw("Quot.sound")。],[The project retains all 50 Lean modules of Paper XII and adds 26. Use Lean 4.19.0 with Mathlib v4.19.0 and run #raw("lake env python3 verify.py"). The 149 axiom reports cover 145 distinct declarations. Only #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound") occur.])
    #tab((.53fr,1.6fr,1.72fr),b([节],[Sec.]),b([Lean 文件],[Lean modules]),b([主要声明],[Key declarations]),
      [2–4],[HubCases, TreeCost \ CrossArea],[#raw("hub_cases") \ #raw("braid_bound")],
      [5–6],[Margin, Tangent \ Exclusion],[#raw("defeats_hubs") \ #raw("no_hub")],
      [7–8],[StrictSites, RecoveryHub \ HubMain],[#raw("hub_structure") \ #raw("hub_strict_loss")],
      [9–11],[Adaptive, Forced \ LowOrbit],[#raw("adapt") \ #raw("stable") · #raw("orbit_low")],
      [12–13],[FiniteGap, LastHub],[#raw("finite_half") · #raw("last_hub")])
    #sec(b([所依赖的前作],[Prior manuscripts used here]))

    #small[
      1. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/c7f12f6a18ba94947a8ceef8d4e687f68c43258f/continuum")[Z. Zhang. Continuum limits and re-entry of optimal shortcut layouts on paths. IX (2026). ↗]
      2. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/1094c8a8be8e69b0c73a651c04edffceb8203a7d/profile")[Z. Zhang. Optimal triples of stochastic shortcuts at low availability. XI (2026). ↗]
      3. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/7c5aa6ed7a5fa47e31146ab959f0c3e96dcd048f/joint")[Z. Zhang. Exact endpoint sharing and second-order asymptotics for three stochastic shortcuts. XII (2026). ↗]
    ]
    #v(7pt)

    #boxnote[#small[#b([Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、复算、制图和双语写作。本文是未经同行评审的研究工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, computation, diagrams and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.])]]
  ]

}
