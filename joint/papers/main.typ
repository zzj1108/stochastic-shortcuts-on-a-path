#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([三条随机捷径的精确共端点结构与二阶渐近展开],[Exact endpoint sharing and second-order asymptotics for three stochastic shortcuts])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第十二篇],[STOCHASTIC SHORTCUTS ON A PATH  /  XII])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.14]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(15.25pt,15pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(17.8pt,16.0pt),justify:true,spacing:0.72em)
  show math.equation.where(block:true): set block(above:0.85em,below:0.85em)
  let sec(t)=block(above:18pt,below:12pt,text(font:sans,weight:"bold",size:14pt,fill:teal,t))
  let top(t)=block(above:0pt,below:13pt,text(font:sans,weight:"bold",size:19.2pt,fill:navy,hyphenate:false,t))
  let tag(t)=text(font:sans,weight:"bold",fill:teal,t)
  let boxnote(t)=block(width:100%,inset:(x:11pt,y:8pt),fill:rgb("#eef7f6"),stroke:(left:2.3pt+teal),t)
  let small(t)=block(text(size:b(11.1pt,11.3pt),fill:muted,t))
  let tab(cols,..args)=block(width:100%,
    text(size:b(11.2pt,11.7pt),table(columns:cols,align:center+horizon,inset:6.5pt,stroke:none,
    fill:(x,y)=>if y==0 {rgb("#d9eae9")} else if calc.odd(y) {rgb("#f2f6f8")} else {white},..args)))
  [
    #top(title)
    #text(font:sans,size:11.6pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,size:9.5pt,fill:muted)[#b([连续网络 · 组合优化 · Lean 4],[Continuous networks · Optimization · Lean 4])]
    #v(9pt)
    #b([三条随机捷径开通的概率很小时，最优布局的三个同侧端点会聚集。它们能否彼此不同？我们证明，在一个显式的正概率区间内，三个端点必须精确重合。],[Three stochastic shortcuts on a line cluster at one end when their availability is low. Can the three nearby endpoints remain distinct? We prove that they must coincide throughout an explicit interval of positive probabilities.])
    #align(center,image("shared.svg",width:98%))
    #small[#b([图 1　最优布局的标准形式。反射后共用端点 $a$ 位于左侧，按长度编号。端点间距及二阶不对称性均已放大。弧高仅用于区分捷径。],[Fig. 1. Canonical optimum after reflection and sorting by length. The common endpoint is $a$. Both separations and second-order asymmetry are exaggerated. Arc heights distinguish chords.])]
    #sec(b([摘要],[Abstract]))
    #b([对单位区间上的三条独立免费捷径，当 $0<p≤10^(-16)$ 时，全局最优布局在反射及标签置换意义下唯一。固定这一布局后，任何其他正开通概率都会使其严格失去最优性。我们还给出四个端点坐标的二阶展开。],[For three independent free shortcuts on the unit interval and $0<p≤10^(-16)$, the global optimizer is unique up to reflection and relabelling. The same layout is strictly suboptimal at every other positive availability. We determine the second-order expansions of all four coordinates.])
    #boxnote[#b([两段间距的一阶项相同，但当 $p→0^+$ 时，],[The leading spacings agree, yet as $p→0^+$,])
      $ ((z-y)-(y-x))/p^2 → (16680-13722sqrt(2))/2058 ≈ -1.32451. $
    ]
  ]
  pagebreak()
  [
    #top(b([1　问题与结论],[1  Problem and results]))
    #b([带标签的三条捷径 $u=(e_1,e_2,e_3)$ 满足 $e_i=(l_i,r_i)$ 和 $0≤l_i≤r_i≤1$，允许重复与退化。沿单位区间行走的成本为距离。每条捷径独立地以相同概率 $p$ 开通，开通后双向免费。对开通标签集 $J$，将最短路伪距离在单位正方形上积分得 $C_J (u)$。设],[A labelled triple $u=(e_1,e_2,e_3)$ has $e_i=(l_i,r_i)$ with $0≤l_i≤r_i≤1$. Repetitions and degeneracy are allowed. Walking costs ordinary distance. Chords open independently with common probability $p$ and then cost zero in both directions. For the set $J$ of open labels, let $C_J (u)$ integrate the shortest path pseudodistance over the unit square. Write])
    $ E_p (u)=sum_J p^(|J|)(1-p)^(3-|J|) C_J (u), quad M(p)=min_u E_p (u). $
    #b([两点独立且均匀分布。最小值的存在性见第九篇。记],[The two points are independent and uniform. Paper IX proves attainment. Write])
    $ tau=2-sqrt(2), quad A=(1-tau)/2, quad B=(1+tau)/2, quad V=(11sqrt(2)-12)/7. $
    #boxnote[
      #tag(b([定理 1　分类与概率唯一性],[Theorem 1. Classification and probability.]))
      #b([设 $0<p≤10^(-16)$。存在唯一一组标准坐标 $0<a<x<y<z<1$。所有全局最优解恰为下列布局的反射和标签置换所得，允许恒等操作。],[For $0<p≤10^(-16)$ there is a unique canonical tuple $0<a<x<y<z<1$. The minimizers are exactly the images under reflection and relabelling, including the identity, of])
      $ ((a,x),(a,y),(a,z)). $
      #b([若 $u$ 在 $p$ 处最优，且 $0<q≤1$、$q≠p$，则 $E_q (u)>M(q)$。],[If $u$ minimizes at $p$, then $E_q (u)>M(q)$ whenever $0<q≤1$ and $q≠p$.])
    ]
    #sec(b([定理 2　二阶位置],[Theorem 2. Second-order positions]))
    #b([记 $b(p)=(A,B-V p,B,B+V p)$。当 $p→0^+$ 时，标准坐标满足],[Put $b(p)=(A,B-V p,B,B+V p)$. As $p→0^+$ the canonical tuple satisfies])
    $ (a,x,y,z)=b(p)+p^2(c_a,c_x,c_y,c_z)+o(p^2). $
    #b([第 11 节列出精确系数。概率上界只是充分条件，未确定实际转变点。],[Section 11 gives the coefficients. The probability bound is sufficient. The actual transition point is undetermined.])
  ]
  pagebreak()
  [
    #top(b([2　保留第十一篇的误差项],[2  The remainder in Paper XI]))
    #b([任意边 $e=(l,r)$ 的长度偏差与两倍中点偏差分别为 $t_e=r-l-tau$、$z_e=l+r-1$。此处下标 $e$ 区分中点偏差和最长边右端点。记],[For a chord $e=(l,r)$ use length deviation $t_e=r-l-tau$ and twice the midpoint deviation $z_e=l+r-1$. The subscript distinguishes this coordinate from the rightmost endpoint. Write])
    $ delta(e,f)=|l-l'|+|r-r'|, quad rho(e)=delta(e,(A,B))=max(|t_e|,|z_e|). $
    #b([设 $f=(l',r')$，$X=|t_e-t_f|$，$Y=|z_e-z_f|$，令],[For $f=(l',r')$ put $X=|t_e-t_f|$, $Y=|z_e-z_f|$ and])
    $ alpha=sqrt(2)/4, quad beta=tau/2, quad m=tau-1/2, quad n=1-3tau/2, $
    $ Q(e)=alpha t_e^2+beta z_e^2, quad F(e,f)=m X+n(Y+min(X,Y)), $
    $ Phi_p (u)=p sum_i Q(e_i)-p^2 sum_(i<j) F(e_i,e_j). $
    #b([取 $h=V p$，对三个实数按递增顺序写作 $b_((1)),b_((2)),b_((3))$。第十一篇给出],[Set $h=V p$ and sort a real triple $b$ into $b_((1)),b_((2)),b_((3))$. Paper XI gives])
    $ S(b)=(b_((1))+h)^2+b_((2))^2+(b_((3))-h)^2, $
    $ G(e,f)=alpha V X+beta V Y-F(e,f)≥|X-Y|/100, quad G_u=sum_(i<j) G(e_i,e_j), $
    $ Phi_p (u)+2(alpha+beta)V^2 p^3 = p alpha S(t)+p beta S(z)+p^2 G_u. $
    #sec(b([已有的定位界],[Localization already available]))
    #b([由第十一篇，对任意最优解，若 $0<p≤10^(-16)$，则],[By Paper XI, every optimum for $0<p≤10^(-16)$ satisfies])
    $ S(t), S(z) ≤ sigma^2=32000000p^3, quad G_u≤8000000p^2, $
    $ rho(e_i)≤V p+sigma≤2p, quad sigma≤p/10000. $
    #b([单纯控制 $E_p-Phi_p$ 相对参照布局的误差不足以决定两端点是否重合。下面直接控制两个布局的误差之差。],[A bound on the remainder relative to a reference alone cannot decide exact coincidence. We bound how the remainder changes between nearby layouts.])
  ]
  pagebreak()
  [
    #top(b([3　双边余项随端点移动的变化],[3  Moving a pair of chords]))
    #b([比较 $(e,f)$ 与 $(g,j)$。设所有左、右端点与 $A,B$ 的距离分别至多为 $r≤1/10$，且 $delta(e,g),delta(f,j)≤d$。用 $D_e,D_(e f)$ 表示相应开通状态的距离函数。令],[Compare $(e,f)$ and $(g,j)$. Each endpoint is within $r≤1/10$ of its respective reference $A$ or $B$, and $delta(e,g),delta(f,j)≤d$. Denote the distance functions by $D_e,D_(e f)$. Set])
    $ P_(e f)=(D_e+D_f)/2-D_(e f), quad I(e,f)=integral_([0,1]^2) P_(e f). $
    #b([每条捷径在最短路中至多需走一次，移动后可用两段步行补足。因此单边距离变化至多为 $d$，双边至多为 $2d$。用 $Delta$ 表示移动前减移动后，则 $|Delta P|≤4d$。],[A shortest route needs each chord at most once. Two extra walks compensate for moving its endpoints. A single distance changes by at most $d$ and a pair distance by $2d$. Writing $Delta$ for old minus new, we have $|Delta P|≤4d$.])
    #sec(b([同一个分区上比较],[Compare on one partition]))
    #b([沿两轴分别在 $A,1/2,B$ 处分割，区间编号 1 到 4。对 23 格及其转置再沿 $|s-t|=tau/2$ 分割。第十一篇第 4、5 节证明，在每段两端去掉宽 $r$ 的区域后，$P$ 等于以下表值，未列格为零。设 $L,R$ 为同侧端点间距，$k=min(L,R)$。],[Cut both axes at $A,1/2,B$, numbering intervals 1 through 4. Split cell 23 and its transpose again at $|s-t|=tau/2$. Sections 4–5 of Paper XI show that after trimming width $r$ at segment ends, $P$ equals the following entries, zero elsewhere. Let $L,R$ be the two same-side gaps and $k=min(L,R)$.])
    #tab((1fr,1fr,1fr,1.6fr),[12],[34],[13, 24],b([14，23 远半格],[14, far half of 23]),
      [$L-k$],[$R-k$],[$Y/2$],[$X/2$])
    #b([转置取相同值。整张表的积分为 $F$。各表值改变量的绝对值至多为 $4d$，因为 $L,R,k$ 各变动至多 $2d$，$X,Y$ 亦然。固定保留的横坐标，纵向至多五段。每段去掉总长至多 $2r$，行误差至多 $5 dot 2r dot 8d=80r d$。],[Transpose entries agree. The full table integrates to $F$. Each entry changes by at most $4d$ since $L,R,k,X,Y$ each change by at most $2d$. At a retained horizontal coordinate there are at most five vertical pieces. Trimming at most $2r$ per piece costs at most $5 dot 2r dot 8d=80r d$ per row.])
    #b([横向四段各另去掉至多 $2r$。在这些行用宽松界 $16d$，得到],[Trim at most $2r$ of rows on each of four horizontal intervals. Using the loose bound $16d$ there gives])
    $ |Delta I-Delta F|≤4(80+32)r d=448r d. $
  ]
  pagebreak()
  [
    #top(b([4　期望成本的局部比较],[4  Comparing expected costs locally]))
    #b([设 $0<p≤1/1000$。比较两个布局 $u,v$，各边均满足 $rho≤4p$，同标签边的距离至多为 $d$。用 $Delta$ 表示 $u$ 的量减 $v$ 的量。记单边成本为 $C(e)$，三边全开成本为 $U$。空集抵消，且每个单边在双边平均值中出现两次，故],[Take $0<p≤1/1000$. Compare $u,v$ with all radii at most $4p$ and corresponding chords at distance at most $d$. Let $Delta$ mean the value at $u$ minus that at $v$. Write $C(e)$ for the single cost and $U$ for the all-open cost. Empty states cancel, and each single occurs in two pair averages, so])
    $ Delta E_p = p(1-p)sum_i Delta C_i-p^2(1-p)sum_(i<j) Delta I_(i j)+p^3 Delta U. $
    #sec(b([单边项],[Single terms]))
    #b([第十篇的单边公式在 $o=(A,B)$ 附近给出精确恒等式],[The single-chord formula in Paper X gives the identity about $o=(A,B)$])
    $ C(e)-C(o)=Q(e)-t_e^3/12+t_e z_e^2/2. $
    #b([两个坐标各至多改变 $d$，绝对值至多 $4p$。平方差至多 $8p d$，三次单项式之差用逐因子替换估计，至多 $3(4p)^2 d$。于是 $|Delta Q|≤16p d$ 且],[Each coordinate changes by at most $d$ and has magnitude at most $4p$. A square changes by at most $8p d$. Replacing one factor at a time bounds the change in either cubic monomial by $3(4p)^2 d$. Thus $|Delta Q|≤16p d$ and])
    $ |p(1-p)Delta C-p Delta Q|≤50p^3 d. $
    #sec(b([合并八种状态],[Combining all eight states]))
    #b([由第 3 节取 $r=4p$，再用 $|Delta I|≤4d$，每对边给出],[Use Section 3 with $r=4p$ and $|Delta I|≤4d$. For each pair,])
    $ |p^2(1-p)Delta I-p^2 Delta F|≤1800p^3d. $
    #b([逐条移动三条边给出 $|Delta U|≤3d$。相加后，$3 dot 50+3 dot 1800+3≤5600$，故],[Moving all three gives $|Delta U|≤3d$. Summing, $3 dot 50+3 dot 1800+3≤5600$, hence])
    #boxnote[$ |Delta E_p-Delta Phi_p|≤5600p^3 d. $]
    #b([正是右侧的因子 $d$ 使下一节可以排除任意小的非零间距。],[The factor $d$ lets us exclude arbitrarily small positive gaps.])
  ]
  pagebreak()
  [
    #top(b([5　为什么必须精确共用端点],[5  Why a common endpoint is forced]))
    #b([固定最优布局 $u$，$0<p≤10^(-16)$。令 $d=50G_u≤p/10000$。由于 $|X-Y|=2min(L,R)$，每对边的较小同侧间距至多为 $50G(e,f)$。把每对边分给间距较小的一侧，平局任选。至少两对分到同一侧。这两对连通该侧的三个端点，故由三角不等式，该侧极差至多为 $d$。],[Fix a minimizer $u$ at $0<p≤10^(-16)$. Put $d=50G_u≤p/10000$. Since $|X-Y|=2min(L,R)$, the smaller gap of each pair is at most $50G(e,f)$. Assign each pair to its closer side, breaking ties arbitrarily. At least two pairs pick the same side and connect all three endpoints there. By the triangle inequality the range on this side is at most $d$.])

    #b([将这一侧三个端点都移到其中第一个的位置，得 $v$。每条边移动至多 $d$，半径至多 $2p+d<4p$，故仍合法。每对边均有 $X=Y$，于是 $G_v=0$。],[Move all endpoints on that side to the first of the three, obtaining $v$. Each chord moves at most $d$ and has radius at most $2p+d<4p$, so it remains valid. For every pair $X=Y$, hence $G_v=0$.])
    #sec(b([控制重新排序的代价],[Controlling the sorted terms]))
    #b([对任意一组坐标，$S$ 是与目标 $(-h,0,h)$ 的最小平方匹配误差，因为交换一组逆序对不会增加平方和。沿用移动前的匹配，每个旧偏差至多为 $sigma$，变化至多为 $d$，所以],[For either coordinate, $S$ is the minimum squared matching error against $(-h,0,h)$, since uncrossing an inversion cannot increase the sum. Keep the old matching. Each old residual is bounded by $sigma$ and changes by at most $d$, so])
    $ S_"new"-S_"old" ≤3(2sigma d+d^2)≤p d/1000. $
    #b([因 $alpha,beta≤1$，第 2 节分解和第 4 节比较给出],[Since $alpha,beta≤1$, the decomposition and the comparison give])
    $ 0≤E_p (v)-E_p (u)≤p^2 d(2/1000-1/50+5600p). $
    #boxnote[#b([括号严格为负，迫使 $d=0$。因此最优布局的三条捷径精确共用一侧端点。],[The bracket is strictly negative. Hence $d=0$ and all three chords of the optimum share an endpoint exactly.])]
    #b([第十一篇的端点误差 $w=5sigma+1600000000p^2≤p/100$，而 $h≥p/3$。所以另一侧三个端点严格分开，反射后可按图 1 排列。],[Paper XI bounds the coordinate errors by $w=5sigma+1600000000p^2≤p/100$, while $h≥p/3$. The opposite ends are strictly separated. Reflect to obtain Fig. 1.])
  ]
  pagebreak()
  [
    #top(b([6　共端点布局的成本公式],[6  The exact cost of a shared endpoint]))
    #b([设已开通的端点都位于 $b$ 左侧或 $b$ 处，且 $b$ 与公共端点免费互达。记当前距离为 $D$，直接距离为 $D_0$，仅开通 $(b,c)$ 时的距离为 $D_(b c)$，其中 $c≥b$。再加入从公共端点到 $c$ 的边，等价于加入 $(b,c)$。我们证明新距离为],[Suppose all open endpoints are at or left of $b$ and $b$ is freely connected to the common endpoint. Write $D$ for the current distance, $D_0$ for walking and $D_(b c)$ for the distance with only $(b,c)$ open, where $c≥b$. Joining the common point to $c$ is equivalent to joining $b$ to $c$. We claim the new distance is])
    $ D'=D+D_(b c)-D_0. $
    #b([对任意 $s$，$D(s,t)-D_0 (s,t)$ 在 $t≥b$ 时为常数 $K(s)$。这是因为从左侧到右侧须经过 $b$，同在右侧则直走最短。对 $t≥b$，在 $D$ 中取以下三项的最小值],[For each $s$, $D(s,t)-D_0 (s,t)$ is a constant $K(s)$ for $t≥b$. Crossing from the left requires passing $b$, and on the right direct walking is shortest. For $t≥b$ minimize the following three quantities in $D$,])
    $ D(s,t), quad D(s,b)+D(c,t), quad D(s,c)+D(b,t). $
    #b([每一项都等于相应步行表达式加 $K(s)$。若两点均在左侧，经过 $c$ 的绕行不能改进路径。利用对称性可覆盖所有情况。上式也把常数性质从 $b$ 传至 $c$。],[Each is its walking counterpart plus $K(s)$. If both points lie to the left, detouring through $c$ cannot help. Symmetry covers all cases. The identity also propagates the constant property from $b$ to $c$.])
    #sec(b([按相邻开通端点计数],[Count consecutive open endpoints]))
    #b([由单边公式，只开通 $(a,x)$ 时相对步行的成本变化为],[By the single-chord formula the change from walking for $(a,x)$ alone is])
    $ f(a,x)=-(x-a)(1-x+a)/2-(x-a)^3/12+(x-a)(a+x-1)^2/2. $
    #b([积分并迭代上述恒等式，变化量沿相邻开通端点累加。令 $q=1-p$。例如 $x,z$ 相邻开通要求 $y$ 关闭，概率为 $p^2 q$。步行成本为 $2 integral_0^1 t^2/2 dif t=1/3$，故 $E_p=1/3+p F_p$，其中],[Integrate and iterate to sum changes over consecutive open endpoints. Put $q=1-p$. For example, $x,z$ are consecutive open ends when both open and $y$ closes, with probability $p^2 q$. Walking costs $2 integral_0^1 t^2/2 dif t=1/3$, so $E_p=1/3+p F_p$ where])
    #boxnote[
      $ F_p &= f(a,x)+q f(a,y)+q^2 f(a,z) \
          &quad +p f(x,y)+p q f(x,z)+p f(y,z). $
    ]
  ]
  pagebreak()
  [
    #top(b([7　端点坐标能确定开通概率],[7  The endpoints determine availability]))
    #b([对 $f(l,r)$ 分别求左右端点偏导，设 $g=r-l$，则],[Differentiate $f(l,r)$ in each endpoint. With $g=r-l$, put])
    $ L(l,r)=2l(1-l)-g+3g^2/4, quad R(l,r)=-2r(1-r)+g-3g^2/4. $
    #b([在图 1 的严格次序下，任一坐标均可在小区间内独立变化。最优解必使 $F_p$ 的四个偏导为零。沿用 $q=1-p$，得],[In the strict order of Fig. 1, each coordinate may vary in a small interval. At an optimum all four partial derivatives of $F_p$ must vanish. Keeping $q=1-p$,])
    $ 0&=L(a,x)+q L(a,y)+q^2 L(a,z), \
      0&=R(a,x)+p L(x,y)+p q L(x,z), \
      0&=q R(a,y)+p R(x,y)+p L(y,z), \
      0&=q^2 R(a,z)+p q R(x,z)+p R(y,z). $
    #sec(b([固定最短边，比较两次最优条件],[Compare the shortest chord at two probabilities]))
    #b([假设同一布局在 $p$ 和 $s$ 处最优，$0<p≤10^(-16)$ 且 $0<s≤1$。对二者施行同一个反射和编号操作，期望成本均不变。两次使用第二个方程并相减，得到],[Suppose the same layout minimizes at $p$ and $s$, where $0<p≤10^(-16)$ and $0<s≤1$. Apply the same reflection and relabelling to both, preserving costs. Subtract the second equations at these probabilities to get])
    $ (s-p)(L(x,y)+(1-p-s)L(x,z))=0. $
    #b([第 5 节的定位界给出 $3/4<x<y<z<4/5$。对 $b=y,z$，有 $0<b-x<1/20$，并且 $2x(1-x)≥8/25$，故 $1/4≤L(x,b)≤1$。所以],[Section 5 puts $3/4<x<y<z<4/5$. For $b=y,z$ we have $0<b-x<1/20$ and $2x(1-x)≥8/25$, giving $1/4≤L(x,b)≤1$. Consequently])
    $ L(x,y)+(1-p-s)L(x,z) ≥1/4-p>0. $
    #boxnote[#b([必有 $s=p$。因此，在已证区间内获胜的布局不可能在任何其他正概率下回归。若两次获胜概率都在区间外，本文没有排除回归。],[Thus $s=p$. A layout winning within the proved interval cannot return at any other positive availability. Re-entry with both winning probabilities outside that interval is unresolved here.])]
  ]
  pagebreak()
  [
    #top(b([8　标准布局的唯一性],[8  Uniqueness in canonical coordinates]))
    #b([记 $K$ 为满足以下约束的区域。第 5 节保证每个标准最优解都在其中。],[Let $K$ be the following region. Section 5 places every canonical optimum in it.])
    $ 1/5≤a≤1/4, quad 3/4≤x≤y≤z≤4/5. $
    #b([取两组驻点 $(a,x,y,z)$ 和 $(a',x',y',z')$，用 $Delta$ 表示两组之差。对任意一项 $f(l,r)$，其梯度差与坐标差的内积满足以下恒等式，其中 $g=r-l$，$g'=r'-l'$。],[Take two stationary tuples $(a,x,y,z)$ and $(a',x',y',z')$ in $K$. Let $Delta$ denote their difference. For each term $f(l,r)$ pair the gradient difference with the coordinate difference. With $g=r-l$ and $g'=r'-l'$,])
    $ J(l,r) &= Delta L dot Delta l+Delta R dot Delta r \
      &=2(1-l-l')(Delta l)^2+2(r+r'-1)(Delta r)^2 \
      &quad +(1-3(g+g')/4)(Delta r-Delta l)^2. $
    #b([长区间 $l=a$ 时，前两个系数均至少为 1，末项非负，因为 $g,g'≤3/5$。短区间的两端都在 $[3/4,4/5]$ 内，后两项非负，所以],[On a long interval with $l=a$, the first two coefficients are at least one, and the last is nonnegative since $g,g'≤3/5$. On a short interval both ends lie in $[3/4,4/5]$ and the last two terms are nonnegative. Hence])
    $ J_"long" ≥ (Delta l)^2+(Delta r)^2, quad J_"short" ≥ -2(Delta l)^2. $
    #sec(b([把六项放回成本公式],[Combine the six terms]))
    #b([长区间权重 $1,q,q^2$ 均至少为 $1/2$。短区间权重 $p,p q,p$ 均在 0 与 $1/1000$ 之间，其中两项起于 $x$，一项起于 $y$。两组梯度为零，故],[Long weights $1,q,q^2$ are at least $1/2$. Short weights $p,p q,p$ lie between zero and $1/1000$. Two short intervals start at $x$ and one at $y$. Both gradients vanish, so])
    $ 0 ≥ 3/2 (Delta a)^2+(1/2-4/1000)(Delta x)^2 \
      + (1/2-2/1000)(Delta y)^2+1/2 (Delta z)^2. $
    #boxnote[#b([所有坐标相同。最优解存在，且经反射与重标号可化为 $K$ 内的驻点。因此 $K$ 中恰有一个驻点，且其对称像给出全部全局最优解。定理 1 得证。],[All coordinates agree. An optimizer exists and can be put in $K$ as a stationary point. Thus $K$ has exactly one stationary tuple and its symmetry images are all global minimizers. This proves Theorem 1.])]
  ]
  pagebreak()
  [
    #top(b([9　逐项展开驻点方程],[9  Expanding the stationary equations]))
    #b([设 $u,v,w,t$ 为四个一阶缩放坐标，本节起只用 $w$ 表示缩放后的中间坐标。由第 5 节的误差界除以 $p$ 可知],[Use $u,v,w,t$ for the four scaled displacements. From here on $w$ denotes the scaled middle coordinate. Divide the error bound in Section 5 by $p$ to get])
    $ (a,x,y,z)=(A,B,B,B)+p(u,v,w,t), $
    $ (u,v,w,t) → (0,-V,0,V). $
    #b([记 $d=1+tau/2$，$n=1-3tau/2$，$C=(1-tau^2)/2$。因为 $tau^2=4tau-2$，有 $d V=2C$。定义],[Set $d=1+tau/2$, $n=1-3tau/2$ and $C=(1-tau^2)/2$. The relation $tau^2=4tau-2$ gives $d V=2C$. Define])
    $ M_L (i,j)=d i-n j, quad M_R (i,j)=d j-n i, $
    $ Q_L (i,j)=-2i^2+3(j-i)^2/4, quad Q_R (i,j)=2j^2-3(j-i)^2/4. $
    #sec(b([长区间与短区间],[Long and short intervals]))
    #b([将第 7 节两个偏导代入长区间。常数项因单边最优性消失，余下为],[Insert the long endpoints into the derivatives of Section 7. The constant terms vanish at the single optimum, leaving])
    $ L(A+p i,B+p j)=p M_L (i,j)+p^2 Q_L (i,j), $
    $ R(A+p i,B+p j)=p M_R (i,j)+p^2 Q_R (i,j). $
    #b([短区间的两端都在 $B$ 附近。这时令],[Both short endpoints are near $B$. In this case put])
    $ S_L (i,j)=(1-2tau)i-j+p Q_L (i,j), $
    $ S_R (i,j)=(1+2tau)j-i+p Q_R (i,j). $
    #boxnote[
      $ L(B+p i,B+p j)=C+p S_L (i,j), $
      $ R(B+p i,B+p j)=-C+p S_R (i,j). $
    ]
    #b([以上全是多项式恒等式。短区间两端的一次系数分别为 $1-2tau$ 和 $1+2tau$，符号差异来自左右尾段的导数。],[These are polynomial identities. The short-interval diagonal coefficients are $1-2tau$ and $1+2tau$, respectively, from differentiating the two distinct tails.])
  ]
  pagebreak()
  [
    #top(b([10　先解线性系统，再取极限],[10  Solve before taking limits]))
    #b([令 $q=1-p$。把第 9 节的表达式代入四个驻点方程，除以 $p$，利用 $d V=2C$ 提取消去一阶预测后剩余的项。记],[Put $q=1-p$. Insert Section 9 into the four stationary equations, divide by $p$ and use $d V=2C$ to separate the contributions beyond the first-order prediction. Write])
    $ H_a &= Q_L (u,v)+q Q_L (u,w)+q^2 Q_L (u,t) \
          &quad - M_L (u,w)-(2-p) M_L (u,t), \
      H_x &= Q_R (u,v)+S_L (v,w)+q S_L (v,t)-C, \
      H_y &= q Q_R (u,w)-M_R (u,w)+S_R (v,w)+S_L (w,t), \
      H_z &= q^2 Q_R (u,t)-(2-p) M_R (u,t) \
          &quad + q S_R (v,t)+S_R (w,t)+C. $
    #b([用 $U,X,Y,Z$ 表示尚待证明收敛的二阶缩放量。再除以 $p$，精确得到],[Define the second-order displacements $U,X,Y,Z$, whose convergence is still to be proved. Dividing once more by $p$ gives exactly])
    $ (U,X,Y,Z)=p^(-1)(u,v+V,w,t-V), $
    $ 3d U-n(X+Y+Z)+H_a=0, $
    $ d X-n U+H_x=d Y-n U+H_y=d Z-n U+H_z=0. $
    #sec(b([消元],[Elimination]))
    #b([因 $d>n>0$，消去后三个未知量得到],[As $d>n>0$, eliminate the last three variables to get])
    #boxnote[
      $ U=-(d H_a+n(H_x+H_y+H_z))/(3(d^2-n^2)), $
      $ (X,Y,Z)=((n U-H_x)/d,(n U-H_y)/d,(n U-H_z)/d). $
    ]
    #b([右侧可依次写成 $p,u,v,w,t$ 的连续函数。由一阶收敛，代入 $(0,0,-V,0,V)$ 即得二阶极限。整个过程无需预设最优解随 $p$ 可导。],[In this order the right sides are continuous functions of $p,u,v,w,t$. First-order convergence lets us substitute $(0,0,-V,0,V)$ to obtain the limits. No differentiability of the optimizer as a function of availability is assumed.])
  ]
  pagebreak()
  [
    #top(b([11　四个二阶系数与间距差],[11  Four coefficients and a spacing gap]))
    #b([代入上页的线性系统，利用 $tau=2-sqrt(2)$ 化简。各行给出对应坐标减去一阶预测后，再除以 $p^2$ 的极限。],[Substitute into the system on the preceding page and simplify with $tau=2-sqrt(2)$. Each limit subtracts the first-order prediction from the coordinate and divides by $p^2$.])
    #tab((.7fr,1.1fr,2fr,1.2fr),b([坐标],[Point]),b([一阶预测],[First order]),b([二阶系数],[Coefficient]),b([近似值],[Decimal]),
    [$a$],[$A$],[$(1732-1261sqrt(2))/294$],[−0.17456905],
    [$x$],[$B-V p$],[$(8787sqrt(2)-11920)/2058$],[+0.24620728],
    [$y$],[$B$],[$(13233sqrt(2)-18748)/2058$],[−0.01638092],
    [$z$],[$B+V p$],[$(3957sqrt(2)-8896)/2058$],[−1.60347762])
    #align(center,image("drift.svg",width:94%))
    #small[#b([图 2　各坐标相对一阶预测的二阶修正，共用同一刻度。负值表示向左移动。],[Fig. 2. Second-order shifts relative to the first-order positions, on a common scale. Negative values point to the left.])]
    #b([因为 $c_z<c_a<c_y<0<c_x$，最右端点向左修正最多。相邻间距的一阶项相消，故],[Since $c_z<c_a<c_y<0<c_x$, the largest leftward correction occurs at the rightmost endpoint. The first-order gap terms cancel, so])
    $ lim_(p→0^+) ((z-y)-(y-x))/p^2 = c_x+c_z-2c_y <0. $
    #boxnote[#b([因此充分小的正概率下必有 $z-y<y-x$。这是渐近结论，本篇不给出该严格不等式开始成立的数值界。定理 2 得证。],[Consequently $z-y<y-x$ for all sufficiently small positive probabilities. This is asymptotic. We give no numerical cutoff for this strict inequality. This proves Theorem 2.])]
  ]
  pagebreak()
  [
    #top(b([12　独立复算与适用范围],[12  Independent checks and scope]))
    #b([附带两套复算。第一套从 $0,1/8,…,1$ 中选取四个不同坐标，依次作为 $a,x,y,z$。对全部 126 组布局及三个概率 $1/17,3/8,1$，用有理数比较第 6 节公式和独立的最短路积分，378 次比较全部相等。],[The first check chooses four distinct coordinates from $0,1/8,…,1$ in increasing order. For each of the 126 tuples and each probability $1/17,3/8,1$, we compare Section 6 with an independent shortest path integral using rational arithmetic. All 378 comparisons give equality.])

    #b([积分程序先在各开通端点之间求最短路。把起点和终点所在小段固定后，每种进出路线长度都是仿射函数。同段时再按对角线分割。裁剪出每条路线最短的多边形并剖分成三角形，按面积与三个顶点的平均函数值相乘求积分。],[The integrator finds distances among open endpoints. For fixed source and destination segments each possible entry and exit gives an affine cost. Split at the diagonal for one shared segment. Clip to each route’s minimizing polygon, triangulate and multiply each triangle’s area by the mean value at its vertices.])
    #sec(b([不使用解析导数的数值检查],[A numerical check without analytic derivatives]))
    #b([第二套程序用 155 位十进制运算。它从区间长度的多项式计算成本，用两种步长的中心差分消去三次项，再用牛顿法求驻点，从一阶预测出发。下表是二阶缩放量，最后一列为四项相对极限值的最大绝对误差。],[The second check uses 155-digit decimal arithmetic. It computes the cost from segment polynomials, cancels cubic errors with two central-difference step sizes, and applies Newton iteration from the first-order prediction. The last column is the largest absolute deviation of the four scaled corrections from their limits.])
    #tab((.9fr,1fr,1fr,1fr,1fr,1.05fr),[$p$],[$U$],[$X$],[$Y$],[$Z$],b([最大误差],[Max error]),
      [$10^(-3)$],[−0.174071],[0.244935],[−0.017354],[−1.598196],[$5.28 dot 10^(-3)$],
      [$10^(-5)$],[−0.174564],[0.246195],[−0.016391],[−1.603425],[$5.30 dot 10^(-5)$],
      [$10^(-8)$],[−0.174569],[0.246207],[−0.016381],[−1.603478],[$5.30 dot 10^(-8)$],
      [$10^(-16)$],[−0.174569],[0.246207],[−0.016381],[−1.603478],[$5.30 dot 10^(-16)$])
    #small[#b([误差按未舍入值计算。差分按多项式延拓取值，允许步长越过端点次序边界。],[Errors use unrounded values. Differences evaluate the polynomial extension even when a stencil crosses an ordering boundary.])]
    #boxnote[#b([数值驻点仅用于交叉核对。尤其对 $p>10^(-16)$，表格不证明共端点结构或全局最优性。有限路径图的精确分类也不在本篇结论内。],[The numerical stationary points are cross-checks. For $p>10^(-16)$ the table establishes neither endpoint sharing nor global optimality. Exact finite-path classification also remains outside these results.])]
  ]
  pagebreak()
  [
    #top(b([13　证明索引与资料],[13  Proof map and sources]))
    #b([工程含第十一篇全部 32 个模块和 18 个新增模块。Lean 4.19.0 与 Mathlib v4.19.0 核验了 50 个模块。下表列出 #raw("LimitPath") 命名空间内的主要声明。],[The project includes all 32 modules of Paper XI and 18 new modules. Lean 4.19.0 with Mathlib v4.19.0 checked the 50 modules. The main declarations below belong to #raw("LimitPath").])
    #tab((.6fr,1.8fr,1.7fr),b([节],[Sec.]),b([文件],[Modules]),b([核验入口],[Declarations]),
    [3–4],[Moves, Bands12, Variation \ SingleMove, EnergyMove],[#raw("pair_slide") \ #raw("energy_slide")],
    [5],[AxisMove, Projection],[#raw("exact_hub")],
    [6],[Chain, StarCost],[#raw("join_line") \ #raw("closed_form")],
    [5–7],[Orbit, Normalize, Gradient],[#raw("normalize_triple") \ #raw("stationary")],
    [7–8],[NoReturn, Uniqueness],[#raw("strict_loss") \ #raw("unique_critical")],
    [9–11],[Linearize, Coefficients12 \ QuadraticLimit],[#raw("second_identity") \ #raw("second_limits")],
    [1, 11],[JointMain],[#raw("classify") \ #raw("gap_limit")])
    #b([运行 #raw("lake env python3 verify.py")。105 项公理报告中有 28 项新增，依赖仅涉及 #raw("propext")、#raw("Classical.choice") 和 #raw("Quot.sound")。数值程序独立于 Lean 证明。],[Run #raw("lake env python3 verify.py"). Of 105 axiom reports, 28 are new. Only #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound") appear. The numerical code is independent of Lean.])
    #sec(b([前作与声明],[Earlier work and disclosure]))
    #small[
      1. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/c7f12f6a18ba94947a8ceef8d4e687f68c43258f/continuum")[Z. Zhang. Continuum limits and re-entry of optimal shortcut layouts on paths. IX (2026). ↗]
      2. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/03e646f24cb7b62af6d0d60ad1d9585dfc7af08a/spread")[Z. Zhang. Optimal spread and limits on re-entry for three stochastic shortcuts. X (2026). ↗]
      3. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/1094c8a8be8e69b0c73a651c04edffceb8203a7d/profile")[Z. Zhang. Optimal triples of stochastic shortcuts at low availability. XI (2026). ↗]

      #b([Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、复算、制图和双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, computation, figures and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.])
    ]
  ]

}
