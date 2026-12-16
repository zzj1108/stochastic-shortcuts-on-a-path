#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([三条随机捷径的全局稳定区间与最优站点的单调移动],[Global stability and monotone motion of optimal sites for three stochastic shortcuts])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第十九篇],[STOCHASTIC SHORTCUTS ON A PATH  /  XIX])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.16]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(14pt,14pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(18.5pt,14.9pt),justify:true,spacing:0.81em)
  show math.equation.where(block:true): set block(above:0.94em,below:0.94em)
  let sec(t)=block(above:18pt,below:12pt,text(font:sans,weight:"bold",size:14pt,fill:teal,t))
  let top(t)=block(above:0pt,below:13pt,text(font:sans,weight:"bold",size:18.8pt,fill:navy,hyphenate:false,t))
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
    #b([在单位区间上安装三条免费双向捷径，各以相同概率 $p$ 独立开通。目标是最小化两个独立均匀点之间的期望最短距离。第十八篇解决了 $p=1/4$ 的情形。本文将全局分类推广到一个闭区间，并给出任意两个概率之间的站点位移界。],[Place three free bidirectional shortcuts on the unit interval, each open independently with common probability $p$. We minimize the expected shortest distance between two independent uniform points. Paper XVIII classified the optimizers at $p=1/4$. We extend the classification to a closed interval and bound the displacement of every site between any two probabilities in it.])
    #v(5pt)
    #boxnote[#b([对每个 $0.24≤p≤0.26$，去掉编号和反射后，全局最优布局唯一。它有四个站点，连接方式为 $(a,c),(a,d),(b,d)$。保留编号时恰有 12 个解。],[For every $0.24≤p≤0.26$, the global minimizer is unique up to relabelling and reflection. It uses four sites with chords $(a,c),(a,d),(b,d)$. There are exactly 12 labelled solutions.])]
    #v(7pt)
    #image("sites.svg",width:100%)
    #small[#b([图 1　按 $p=1/4$ 的位置比例绘制。弧线仅表示连接关系。只有标出的站点可以换乘。],[Figure 1. Sites to scale at $p=1/4$. Arcs show connections. Transfers occur only at marked sites.])]
    #sec(b([结构不变，坐标移动],[Fixed pattern, moving sites]))
    #b([选取 $b-a<d-c$ 的方向。随 $p$ 增大，$a,c$ 严格左移，$b,d$ 严格右移。两个不同概率不可能有完全相同的最优布局。证明由整数多项式证书、端点合并比较及四维驻点方程的差分估计组成。],[Choose the orientation $b-a<d-c$. As $p$ increases, $a,c$ move strictly left and $b,d$ strictly right. No two distinct probabilities in the interval share an optimizer. The proof combines integer polynomial certificates, a comparison that merges endpoints and finite differences of four stationarity equations.])
    #small[#b([该区间为严格证明的稳定范围，最大稳定区间及其边界仍待确定。],[This is a certified interval of stability. The maximal interval and its boundaries remain open.])]

    #pagebreak()
    #top(b([1　模型与全局分类],[1　Model and global classification]))
    #b([布局 $w$ 是三个带编号的端点对 $(u_i,v_i)$，其中 $0≤u_i≤v_i≤1$。允许相同站点、重复捷径和退化捷径。初始距离为 $d(x,y)=abs(x-y)$。每开通一条弦 $(u,v)$，将距离更新为],[A layout $w$ is a labelled triple of pairs $(u_i,v_i)$ with $0≤u_i≤v_i≤1$. Coincidences, repeated chords and degenerate chords are allowed. Start at $d(x,y)=abs(x-y)$. For each open chord $(u,v)$ replace the distance by])
    $ min {d(x,y),d(x,u)+d(v,y),d(x,v)+d(u,y)}. $
    #b([非负路长保证最短路线无需重复使用新增弦。令 $A_J$ 为恰好开通集合 $J$ 时距离在单位正方形上的积分。记单开成本之和为 $S$，双开成本之和为 $T$，全开成本为 $U$。于是],[A shortest route need use a new chord at most once. Let $A_J$ integrate the distance for open set $J$ over the unit square. Write $S$ for the sum of the three single-open costs, $T$ for the sum of the three double-open costs and $U$ for the all-open cost. Then])
    $ E_p (w) = (1-p)^3/3 + p ((1-p)^2 S+p(1-p) T+p^2 U). $
    #sec(b([定理 1　全局稳定区间],[Theorem 1. Global stability interval]))
    #b([对 $p in I=[0.24,0.26]$，存在唯一一组 $0<a<b<c<d<1$ 且 $b-a<d-c$ 的标准坐标，使所有最优布局恰为],[For $p in I=[0.24,0.26]$, there is a unique canonical quadruple $0<a<b<c<d<1$, $b-a<d-c$, such that the complete list of optimizers consists of all relabellings of])
    $ W_p=((a,c),(a,d),(b,d)), quad R(W_p). $
    #b([这里 $R$ 将 $(u,v)$ 变为 $(1-v,1-u)$，上式两种布局都可任意重新编号。反射交换左右端点组的跨度。跨度不等，故两个方向不同。每个方向有 $3!$ 种编号。],[Here $R$ sends $(u,v)$ to $(1-v,1-u)$. Reflection exchanges the ranges of the left and right ends. Unequal ranges distinguish the two orientations. Each has $3!$ labellings.])
    #v(7pt)
    #boxnote[#b([证明分三步。首先在不预设站点数的条件下限制全部最优布局。其次证明分离端点必须合并。最后利用严格凸性确定四个坐标。],[We first localize all minimizers without assuming a number of sites. Next we prove that split endpoints must merge. Finally, strict convexity determines the four coordinates.])]

    #pagebreak()
    #top(b([2　定量移动定理],[2　Quantitative motion]))
    #b([取 $p<r$ 且 $p,r in I$。对任一标准坐标 $x$，记 $Delta x=x(r)-x(p)$，$h=r-p$。],[For $p<r$ in $I$, put $h=r-p$ and $Delta x=x(r)-x(p)$ for any canonical coordinate $x$.])
    #sec(b([定理 2　任意两点之间的移动范围],[Theorem 2. Displacement between any two parameters]))
    #tab((1.1fr,1.4fr,1.4fr,1.4fr),[#b([站点],[Site])],[#b([方向],[Direction])],[#b([下界],[Lower])],[#b([上界],[Upper])],
      [$a$],[$-(Delta a)/h$],[0.060],[0.200],
      [$b$],[$(Delta b)/h$],[0.230],[0.470],
      [$c$],[$-(Delta c)/h$],[0.220],[0.490],
      [$d$],[$(Delta d)/h$],[0.035],[0.165])
    #v(6pt)
    #image("motion.svg",width:100%)
    #small[#b([图 2　纵轴为 $1000(x(p)-x(0.25))$。圆点是五组经核验的坐标中心，折线仅辅助阅读。定理覆盖任意两个实数概率。],[Figure 2. The ordinate is $1000(x(p)-x(0.25))$. Dots mark the five certified centres. Segments guide the eye. The theorem applies to every real pair in the interval.])]
    #v(7pt)
    #b([两侧短间隔严格增大，中间的公共区间 $(b,c)$ 严格缩短。每个坐标都是 Lipschitz 连续的。即使允许重新编号和反射，也没有布局能同时在两个不同概率下最优。],[Both outer gaps grow strictly while the common central span from $b$ to $c$ shrinks strictly. Each coordinate is Lipschitz continuous. Even after allowing relabelling and reflection, no single layout can be optimal at two distinct probabilities.])

    #pagebreak()
    #top(b([3　概率变量的精确处理],[3　Exact treatment of probability]))
    #b([给任意三个量 $s,t,u$，定义关于两个概率分别为仿射函数的表达式],[For quantities $s,t,u$, define the symmetric function affine in each probability separately])
    $ B(x,y)=(1-x)(1-y)s+((x+y)/2-x y)t+x y u. $
    #b([取 $l<r$，$p=(1-z)l+z r$，$0≤z≤1$。直接展开得],[If $l<r$, $p=(1-z)l+z r$ and $0≤z≤1$, expansion gives])
    $ B(p,p)=(1-z)^2 B(l,l)+2z(1-z)B(l,r)+z^2 B(r,r). $
    #b([右边三个权重非负且和为一，故三个控制值的共同下界对整段成立。混合值 $B(l,r)$ 一般不等于中点值。],[The three weights are nonnegative and sum to one. A common lower bound on the three controls holds throughout the interval. In general $B(l,r)$ differs from the value at the midpoint.])
    #sec(b([五个控制值与两组参照布局],[Five controls and two reference layouts]))
    #b([在 $S,T,U$ 上使用 $B$，记 $P_(x y)=192 dot 10^12 B(x,y)$。表中第一、第二列以百分数为单位，最后一列的整数记为 $k$。],[Use $B$ with $S,T,U$ and put $P_(x y)=192 dot 10^12 B(x,y)$. The first two columns use percentages. The last column gives the integer $k$.])
    #tab((1fr,1fr,1.5fr,3fr),[$100 x$],[$100 y$],[#b([参照],[Trial])],[$k$],
     [24],[24],[$L$],[85121471687411],
     [24],[25],[$L$],[84555025081962],
     [25],[25],[$L,R$],[83993155042218],
     [25],[26],[$R$],[83428182205721],
     [26],[26],[$R$],[82867829245852])
    #b([两组参照布局均采用定理 1 的连接方式，坐标分别为],[Both trials use the connections of Theorem 1, with coordinates])
    $ L &= 10^(-6)(175417,279529,682978,832191), \
       R &= 10^(-6)(174129,283047,679428,833181). $
    #b([逐行代入可得标记布局满足 $P_(x y)≤k+1.35 dot 10^9$。下文在左半段使用前三行，在右半段使用后三行。],[Direct substitution gives $P_(x y)≤k+1.35 dot 10^9$ for each marked trial. Use the first three rows on the left half and the last three on the right.])

    #pagebreak()
    #top(b([4　不预设拓扑的全局定位],[4　Localization without a prescribed topology]))
    #b([第十七篇的 `optimal17` 保证 $0<p≤0.4$ 时，任意全局最优布局中，最右的左端点严格在最左的右端点之前。将六个端点依次记为 $q_1≤dots≤q_6$。令 A、B、C 表示按左端点排序的弦。右端点有六种可能次序，重合时任选排序。必要时反射使],[By `optimal17` of Paper XVII, for $0<p≤0.4$ every globally optimal triple has its rightmost left end strictly before its leftmost right end. Sort all endpoints as $q_1≤dots≤q_6$. Call the chords A, B, C by their left ends. There are six right-end orders. Allow arbitrary tie breaking and reflect if necessary so that])
    $ q_3-q_1≤q_6-q_4. $
    #b([定义中心、平方距离与两处分离量之和],[Define the centre, squared displacement and total split])
    $ K &=10^(-6)(174771,174771,281289,681191,832689,832689), \
       D &=sum_(i=1)^6 (q_i-K_i)^2, quad G=q_2-q_1+q_6-q_5. $
    #boxnote[#tag(b([引理 3。],[Lemma 3.])) #b([对表中每一行，按相应次序计算的成本满足 $P_(x y)≥k+m$，其中],[For each control row, the cost for an oriented order satisfies $P_(x y)≥k+m$, with])
      $ m=cases(10^10 & "CAB, CBA", 10^12 (6D+G/4) & "ABC, ACB, BAC, BCA"). $]
    #v(8pt)
    #b([第 5 节给出证书。若 $m>1.35 dot 10^9$，对所在半段的同一参照布局作差，则差在全部三个控制值上严格为正。由第 3 节，实际概率的成本也严格较高，与最优性矛盾。因此排除 CAB、CBA，且],[Section 5 supplies the certificates. If $m>1.35 dot 10^9$, subtract the same trial for the relevant half-interval. All three control differences are strictly positive. Section 3 then gives a strictly higher actual cost, contradicting optimality. This rules out CAB and CBA and proves])
    $ 6D+G/4≤0.00135, quad sqrt(D)≤0.015, quad G≤0.0054. $
    #b([这个步骤用同一参照布局比较一整段。分别给三个控制值选择互不相关的最优解，无法直接进行上述推理。],[One common trial is essential on each half. Independent optimizers at the three controls would not give this comparison.])

    #pagebreak()
    #top(b([5　三十份三次多项式证书],[5　Thirty cubic certificates]))
    #b([采用第十八篇第 3 至 7 节的精确单弦成本、双弦成本和整数证书检验器。置 $q_0=0$，$q_7=1$，$g_i=q_(i+1)-q_i$。全开时额外允许六个端点免费互通，所得下界为],[We use the exact one- and two-chord costs and the integer verifier from Sections 3–7 of Paper XVIII. Put $q_0=0$, $q_7=1$ and $g_i=q_(i+1)-q_i$. Free access between all endpoints in the all-open state gives the lower bound])
    $ U_0=t(g_0)+t(g_6)+sum_(i=1)^5 m_0 (g_i), $
    $ t(x)=x^2-2x^3/3, quad m_0 (x)=x^2/2-x^3/4. $
    #b([保留 $S,T$ 的精确值，以 $U_0$ 替代 $U$。七个间隔外再加三个变量，每对弦用一个。若该对的三个内部间隔依次为 $X,Y,Z$，交叉时取 $s=min(X,Y,Z)$，嵌套时取 $s=min(X,Z)$。],[Keep $S,T$ exact and substitute $U_0$ for $U$. Besides the seven gaps use one variable per chord pair. For consecutive internal gaps $X,Y,Z$ of that pair take $s=min(X,Y,Z)$ when crossing and $s=min(X,Z)$ when nested.])
    #sec(b([恒等式的形式],[Form of the identity]))
    #b([将 $P_(x y)-k-m$ 的每一项乘上适当次幂的 $sum g_i=1$，使其成为三次齐次式，再乘 $10^18$。每份证书将此式写为],[Homogenize $P_(x y)-k-m$ to degree three using $sum g_i=1$, then multiply by $10^18$. Each certificate writes this polynomial as])
    $ sum_i n_i L_i B_i^2 + sum_(i,j,k) m_(i j k) L_i L_j L_k + Z_0. $
    #b([权重为非负整数，$B_i$ 为整系数线性式。各 $L$ 从十个变量、各最小值的候选量减去 $s$ 后的差及方向约束的松弛量中选取。$Z_0$ 由每对弦所有候选差的乘积组成，嵌套时再乘一个线性式。这些项因至少一个因子为零而消失。],[Weights are nonnegative integers and $B_i$ are integral linear forms. Each $L$ is a variable, a candidate for a minimum minus $s$, or the orientation slack. Each term in $Z_0$ contains the product of all candidate differences for a pair, with an extra linear factor for nesting. At least one factor vanishes.])
    #small[#b([每份证书的 220 个系数由 Lean 内核利用无碰撞整数编码核验。独立脚本逐项重算 $30 dot 220=6600$ 个系数。],[Lean checks the 220 coefficients per certificate by collision-free integer encoding. An independent script expands all $30 dot 220=6600$ coefficients.])]

    #pagebreak()
    #top(b([6　局部坐标和四站成本],[6　Local coordinates and the four-site cost]))
    #b([余下四种次序重新编号后都可写成],[After relabelling, the four remaining orders all have the form])
    $ L=((a,c),(x,y),(b,d)), quad b=q_3, quad c=q_4, $
    $ {a,x}={q_1,q_2}, quad {d,y}={q_5,q_6}. $
    #b([令 $z=(a,b,c,d)$，$z_0=10^(-6)(174771,281289,681191,832689)$。由引理 3，$norm(z-z_0)_2≤0.015$。再由柯西不等式，$b-a+c-d$ 至多增加 $2 dot 0.015$。所以 $z$ 落在以下凸区域 $Omega$ 中。],[Set $z=(a,b,c,d)$ and $z_0=10^(-6)(174771,281289,681191,832689)$. Lemma 3 gives $norm(z-z_0)_2≤0.015$. Cauchy–Schwarz bounds the increase of $b-a+c-d$ by $2 dot 0.015$. Thus $z$ belongs to the convex region $Omega$ given by])
    $ norm(z-z_0)_infinity≤0.015, quad b-a+0.014≤d-c. $
    #b([记 $s=abs(x-a)$，$t=abs(y-d)$，则 $s+t=G≤0.0054$。下文允许 $s,t$ 各自独立达到这个上界。],[Write $s=abs(x-a)$ and $t=abs(y-d)$. Then $s+t=G≤0.0054$. In the local argument either variable may independently reach this upper bound.])
    #sec(b([合并后的成本],[Cost after merging]))
    #b([令 $W(z)=((a,c),(a,d),(b,d))$。定义 $Q_p (z)=(E_p (W(z))-1/3)/p$。当 $0≤a≤b≤c≤d≤1$ 且 $b-a≤min(c-b,d-c)$ 时，$Q_p$ 为 $z$ 的三次多项式。],[Let $W(z)=((a,c),(a,d),(b,d))$ and $Q_p (z)=(E_p (W(z))-1/3)/p$. This is cubic in $z$ for $0≤a≤b≤c≤d≤1$ and $b-a≤min(c-b,d-c)$.])
    #b([具体地，在第 3 节的 $B(p,p)$ 中，三项取为 $W(z)$ 的 $S-1,T-1,U-1/3$。它们的显式多项式为随稿代码中的 `lineS`、`twoPart16`、`lineU`，`formula19` 证明与原始积分相等。],[Specifically, use $S-1,T-1,U-1/3$ of $W(z)$ in $B(p,p)$ of Section 3. The explicit polynomials are `lineS`, `twoPart16` and `lineU` in the accompanying code. The theorem `formula19` proves agreement with the original integral.])

    #b([为便于复算，令 $l=y-x$，$u=b-a$。用 $H_(x y)$ 表示单弦成本相对于 $1/3$ 的变化，$J$ 为双弦修正项。],[For direct calculation put $l=y-x$, $u=b-a$. Write $H_(x y)$ for the one-chord change relative to $1/3$ and $J$ for the pair correction.])
    #block[#set text(size:12pt)
    $ H_(x y) &= (l (x+y-1)^2)/2-(l (1-l))/2-l^3/12, \
      12J &= 12a(2-c-d)+3c^2+6c d-9d^2 \
          &quad +(12+3u)(d-c)+9u^2-6u, \
      S-1 &= H_(a c)+H_(a d)+H_(b d), \
      T-1 &= 2H_(a c)+2H_(c d)+u J+H_(a b)+H_(b d), \
      U-1/3 &= H_(a b)+H_(b c)+H_(c d). $]

    #pagebreak()
    #top(b([7　合并时同时调整四个站点],[7　Merging while adjusting all four sites]))
    #b([比较时允许四个站点一起移动。对左侧，若 $x=a+s$ 取 I，否则取 O。对右侧，若 $y=d-t$ 取 I，否则取 O。下表给出整数向量，使用时均除以 1000。],[Allow all four sites to move in the comparison. Use I on the left when $x=a+s$, O otherwise. Use I on the right when $y=d-t$, O otherwise. Divide every row of this table by 1000.])
    #tab((1.8fr,1fr,1fr,1fr,1fr),[#b([调整向量],[Shift])],[$a$],[$b$],[$c$],[$d$],
     [Left I],[517],[−256],[−33],[−21],
     [Left O],[−576],[159],[−96],[−22],
     [Right I],[6],[23],[47],[−456],
     [Right O],[26],[136],[45],[518])
    #b([记选取的左右向量为 $v,w$。令 $z'=z+s v$，$z''=z'+t w$。由第 6 节的线性约束逐项检验，$z''$ 满足四站公式的次序条件。],[Denote the left and right vectors by $v,w$. Put $z'=z+s v$ and $z''=z'+t w$. The linear bounds of Section 6 verify that $z''$ satisfies the ordering required by the four-site formula.])
    #boxnote[#tag(b([引理 4　调整后合并。],[Lemma 4. Adjusted merger.]))
      $ E_p (L) ≥ E_p (W(z''))+p(s+t)/200. $]
    #v(6pt)
    #b([第 6 节的界保证两次比较都满足 `safe16`。由第十六篇 `collapse16`，有 $(E_p (L)-E_p (W(z)))/p ≥ P_L+P_R$。其中 $P_L,P_R$ 为下列 `panelGain16` 的两次取值。],[The bounds of Section 6 ensure `safe16` for both comparisons. By `collapse16` from Paper XVI, $(E_p (L)-E_p (W(z)))/p ≥ P_L+P_R$. These terms are two evaluations of `panelGain16` with arguments])
    $ (p,a,b,c,y,y,x), quad (p,1-d,1-c,1-b,1-x,1-a,1-y). $
    #b([下一页证明两条不等式。相加消去中间项后即得引理。],[We prove the two inequalities below on the next page. Summing cancels the intermediate term and proves the lemma.])
    $ P_L+Q_p (z)-Q_p (z')≥ s/200, quad P_R+Q_p (z')-Q_p (z'')≥ t/200. $

    #pagebreak()
    #top(b([8　合并与全局唯一性],[8　Merger and global uniqueness]))
    #b([固定左右方向。第 7 节最后两式的左边由多项式恒等式分别分解成 $s F_L$ 与 $t F_R$。令相应分离量为零时等式仍成立。两个因子都是六个空间变量的二次式，关于 $p$ 至多二次。],[Fix both directions. Polynomial identities factor the last two left sides of Section 7 as $s F_L$ and $t F_R$. They hold even at zero separation. The factors are quadratic in the six spatial variables and at most quadratic in $p$.])
    #b([按第 3 节对整段取三个控制值，即 $(0.24,0.24),(0.24,0.26),(0.26,0.26)$。每次在 $(z_0,0,0)$ 展开。对坐标偏差用半径 $0.015$，对分离量用区间 $[0,0.0054]$。一次项按符号取界，正平方项舍去，其余二次项按半径乘积取界。],[Use the three controls of Section 3 over the entire interval, at $(0.24,0.24),(0.24,0.26),(0.26,0.26)$. Expand at $(z_0,0,0)$. Bound coordinate deviations by $0.015$ and splits in $[0,0.0054]$. Take signed bounds on linear terms, discard positive squares and bound other products by the product of radii.])
    #b([四种方向组合各有两个因子，八个 `Slide` 模块分别核验三个控制下界均为 $1/200$。这就证明了引理 4。最优性和 $p>0$ 强制 $s=t=0$。],[For each of the four direction pairs the two factors are at least $1/200$ at all three controls, as verified in the eight `Slide` modules. This proves Lemma 4. Optimality and $p>0$ force $s=t=0$.])
    #sec(b([四个站点的唯一性],[Uniqueness of the four sites]))
    #b([同样对三个控制值，海森矩阵的各项为仿射函数。用 $Omega$ 的线性约束，逐行验证对角元减去其余项绝对值之和至少为 $1/4$。故 $nabla^2 Q_p ≥ I_4/4$。三次式在中点展开，奇次项相消，得到],[At the same controls, Hessian entries are affine. By the linear bounds on $Omega$, each diagonal entry exceeds the sum of the absolute off-diagonal entries in its row by at least $1/4$. Hence $nabla^2 Q_p ≥ I_4/4$. Odd terms cancel in the cubic expansion about the midpoint, giving])
    $ Q_p (z)+Q_p (w)-2Q_p ((z+w)/2) ≥ norm(z-w)_2^2/16. $
    #b([最优解由紧性和连续性存在。若 $z$ 最优，$w in Omega$，中点可行，故 $W(w)$ 的成本至少高出 $p norm(z-w)_2^2/16$。这排除了第二组标准坐标。结合第 1 节的对称性计数，定理 1 得证。],[Compactness and continuity give existence. For optimal $z$ and $w in Omega$ the midpoint is feasible, so the excess cost of $W(w)$ is at least $p norm(z-w)_2^2/16$. This excludes a second canonical quadruple. The symmetry count of Section 1 completes Theorem 1.])

    #pagebreak()
    #top(b([9　由驻点方程控制位移],[9　Motion from stationarity]))
    #b([在最优标准坐标处，单个坐标改变小于 $0.001$ 仍在第 6 节的多项式适用区。所以四个偏导数都为零。取 $F_p=N nabla Q_p$，其中],[Varying one coordinate by less than $0.001$ at a canonical optimum preserves the polynomial regime of Section 6. All four partial derivatives vanish. Set $F_p=N nabla Q_p$, with])
    $ N=10^(-4) mat(4128,319,723,133;319,13366,1840,872;723,1840,10703,1361;133,872,1361,3809). $
    #b([记 $z,w$ 分别为 $p,r$ 下的标准坐标，$Delta=w-z$，$h=r-p≥0$。定义],[Let $z,w$ be the respective canonical sites at $p,r$, with $Delta=w-z$ and $h=r-p≥0$. Put])
    $ A=I_4-N nabla^2 Q_r ((z+w)/2), quad v=- (partial F)/(partial p)((p+r)/2,z). $
    #b([梯度分别关于站点及概率至多二次。先变概率再变站点，对两次差分使用精确中点公式得],[The gradient is at most quadratic separately in sites and probability. Change probability first, then sites. The exact midpoint rule for both differences yields])
    $ Delta=F_r (w)-F_p (z)+A Delta+h v=A Delta+h v. $
    #b([在 $z_0$ 和 $1/4$ 处展开，按各单项式的次数分别用半径 $0.015$ 和 $0.01$ 取界，得到下表。第二列为各行绝对值之和的上界。],[Expand about $z_0$ and $1/4$. For each monomial raise the radii $0.015$ and $0.01$ to the corresponding powers. Column two bounds each absolute row sum.])
    #tab((1fr,2fr,1.5fr,1.5fr),[$i$],[$sum_j abs(A_(i j))$],[$v_i$ #b([下界],[lower])],[$v_i$ #b([上界],[upper])],
     [$a$],[0.10],[−0.15],[−0.11],[$b$],[0.16],[0.31],[0.39],
     [$c$],[0.18],[−0.40],[−0.31],[$d$],[0.09],[0.08],[0.12])
    #boxnote[#b([因此 $M=norm(Delta)_infinity≤0.18 M+0.40h$，从而 $M≤h/2$。将这个界逐行代回即得定理 2。若同一布局在两个概率下最优，可对它作相同的反射和编号处理，与 $-Delta a≥0.06h>0$ 矛盾。],[Thus $M=norm(Delta)_infinity≤0.18 M+0.40h$, so $M≤h/2$. Substitution in each row gives Theorem 2. A common optimizer at distinct probabilities would admit the same reflection and relabelling at both, contradicting $-Delta a≥0.06h>0$.])]

    #pagebreak()
    #top(b([10　五组坐标的严格误差界],[10　Five certified sets of coordinates]))
    #b([每个十进制数都表示精确有理数。对每一行，四个真实站点与所列中心的绝对误差分别不超过 $10^(-15)$。],[Each decimal denotes an exact rational. In each row every true coordinate differs from its listed centre by at most $10^(-15)$.])
    #tab((1fr,2fr,2fr),[$p$],[$a$],[$b$],
     [0.240],[0.176067177375275],[0.277769771679571],
     [0.245],[0.175416928911796],[0.279529312823335],
     [0.250],[0.174770954648044],[0.281288827614924],
     [0.255],[0.174129442402713],[0.283047376251853],
     [0.260],[0.173492569733703],[0.284804020645068])
    #tab((1fr,2fr,2fr),[$p$],[$c$],[$d$],
     [0.240],[0.684789406862000],[0.831685696597905],
     [0.245],[0.682978405764691],[0.832190695397256],
     [0.250],[0.681191163257852],[0.832688881120909],
     [0.255],[0.679427961572394],[0.833180471253575],
     [0.260],[0.677689065676157],[0.833665675683916])
    #sec(b([由残差给出误差界],[From residual to error bound]))
    #b([逐行代入验证中心 $u in Omega$ 且 $norm(F_p (u))_infinity≤5 dot 10^(-16)$。在第 9 节的恒等式中取同一概率，将 $u$ 与真正最优点比较。保留中心的残差项，对行和用较松的界 $1/5$，得最大坐标误差],[Direct substitution gives $u in Omega$ and $norm(F_p (u))_infinity≤5 dot 10^(-16)$ for each centre. Apply the identity of Section 9 at equal probabilities to $u$ and the true optimum. Retaining the residual at $u$ and using the weaker row sum bound $1/5$ gives a maximum coordinate error])
    $ M≤M/5+5 dot 10^(-16), quad M≤10^(-15). $
    #small[#b([从 $p=0.24$ 到 $0.26$，$b$ 右移约 $0.00703425$，$c$ 左移约 $0.00710034$，公共区间缩短约 $0.01413459$。],[From $p=0.24$ to $0.26$, $b$ moves right by about $0.00703425$ and $c$ left by about $0.00710034$. Their distance decreases by about $0.01413459$.])]

    #pagebreak()
    #top(b([11　形式化证明与独立复核],[11　Formal proof and independent checks]))
    #b([在 Lean 4.19.0 和 Mathlib v4.19.0 下，共检查 280 个项目模块。第十八篇的 206 个模块未改动，新增 74 个。412 次公理报告覆盖 375 个不同声明，所列依赖仅涉及以下三项。],[The Lean 4.19.0 project with Mathlib v4.19.0 checks 280 project modules, including 206 unchanged from Paper XVIII and 74 new ones. The 412 axiom reports cover 375 distinct declarations and list only the following dependencies.])
    #align(center)[`propext`　 `Classical.choice`　 `Quot.sound`]
    #tab((1.12fr,1.45fr),[#b([步骤],[Step])],[#b([模块或声明],[Module or declaration])],
      [#b([控制值与定位],[Controls and localization])],[`Blend19` · `Localize19`],
      [#b([整数恒等式],[Integer identities])],[`CertABC019` … `CertCBA419`],
      [#b([合并与唯一性],[Merger and uniqueness])],[`Merge19` · `Rigid19`],
      [#b([全局分类与位移],[Classification and motion])],[`stable_interval19` · `motion19`],
      [#b([排除重复与坐标表],[Exclusion and table])],[`no_repeat19` · `table19`])
    #sec(b([独立的有理数复核],[Independent rational checks]))
    #b([Python 脚本逐项展开三十份整数证书，并在 774 个网格情形和 24 个附加情形上，以多边形积分核对单开、双开公式和全开下界。另核对参照布局的六次比较。],[The Python audit expands all thirty integer certificates. Direct polygon integration checks the single- and double-open formulas and the all-open lower bound for 774 grid cases and 24 additional cases. It also checks all six trial comparisons.])
    #b([对每个中心的每个坐标，直接积分计算 $f(t)=E_p (W(u+t e_i))$。用 $h=10^(-5)$ 及下式重新计算梯度分量。四个扰动点处在同一三次式区域，因此公式精确。],[For each coordinate of each centre, integrate $f(t)=E_p (W(u+t e_i))$ directly. With $h=10^(-5)$, recompute each gradient component by the following formula. It is exact since all four perturbations stay in the same cubic chamber.])
    $ (8(f(h)-f(-h))-(f(2h)-f(-2h)))/(12h p). $
    #small[#b([有限复核可发现实现错误。全区间结论由 Lean 的实数证明给出。],[These finite checks can detect implementation errors. The interval result follows from the Lean proof over the reals.])]

    #pagebreak()
    #top(b([12　结论范围与复现方法],[12　Scope and reproduction]))
    #boxnote[#b([本文确定了包含 $1/4$ 的一个稳定区间。尚未证明 $0.24$ 或 $0.26$ 是相变点。即使某个证书在区间外失效，也不能据此判定最优布局已改变。],[We certify a stability interval containing $1/4$. We have not established a transition at either $0.24$ or $0.26$. Failure of a certificate outside the interval would not imply a change in the optimum.])]
    #v(7pt)
    #b([本模型在单位区间内连续选址，捷径开通后通行成本为零。有限路径图中捷径通行成本为一的情形还需要额外论证。后续目标是确定四站最优结构能维持的最大区间，并寻找边界处的竞争布局。],[This model uses a continuous path and zero shortcut length. Finite paths with unit-cost shortcuts require a separate argument. The next question is how far the four-site regime extends and which layouts compete at its boundaries.])
    #sec(b([从项目根目录复现],[Reproducing the checks]))
    #b([解压随稿文件，在含有 `lean-toolchain` 的目录运行以下命令。需要安装 elan 和 Python 3。首次运行需联网下载依赖。],[Unpack the project and run these commands from the directory containing `lean-toolchain`. Install elan and Python 3 first. The initial dependency download requires network access.])
    #block(width:100%,inset:10pt,fill:rgb("#eff4f6"))[#set text(size:11.1pt)
    ```sh
    lake exe cache get
    lake env python3 verify.py --jobs 4 --build-dir check
    python3 -B checks/audit.py
    ```]
    #sec(b([本系列前置论文],[Earlier work in the series]))
    #small[
    1. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/f6763e9d061da4e090c560b43e0c6864eafec5dc/split")[Z. Zhang. Endpoint splitting and strict local optimality for three stochastic shortcuts. XVI (2026). ↗]
    2. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/70ccffdc7ce68b95e64a48472e0d2c7b67033aa0/coregap")[Z. Zhang. A common interval for three stochastic shortcuts and a sharp two-shortcut bound. XVII (2026). ↗]
    3. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/a8b43484e0294cc877cc928c0a3caa4284526c45/quarter")[Z. Zhang. Global minimizers for three stochastic shortcuts at opening probability one quarter. XVIII (2026). ↗]
    ]
    #v(5pt)
    #small[#b([Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、计算复核、制图和双语写作。本稿未经同行评审，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, numerical checks, figures and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.])]
  ]
}
