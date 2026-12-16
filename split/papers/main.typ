#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([三条随机捷径的端点分裂与严格局部最优性],[Endpoint splitting and strict local optimality for three stochastic shortcuts])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第十六篇],[STOCHASTIC SHORTCUTS ON A PATH  /  XVI])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.16]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(15.0pt,15.2pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(20.5pt,17.8pt),justify:true,spacing:0.81em)
  show math.equation.where(block:true): set block(above:1.05em,below:1.05em)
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
    #b([三条捷径一共有六个端点位置。若某个布局只使用四个不同的点，允许把重合的位置分开，平均距离还会下降吗？我们在第十五篇的四点候选附近，给出一个覆盖全部六个坐标的严格比较。],[Three shortcuts have six endpoint coordinates. If a layout uses only four distinct sites, can separating the coincident coordinates reduce mean travel distance? We give a strict comparison allowing all six coordinates to vary near the four-site trial of Paper XV.])
    #image("fusion.svg",width:100%)
    #small[#b([图 1　A 中中央捷径的端点被拆开，B 中它们重新与另外两条捷径共用端点。为便于观察，图中放大了拆分距离。弧线交叉处不连通。],[Figure 1. A separates the ends of the central shortcut. B restores both shared sites. Separations are exaggerated. Arc crossings do not create vertices.])]
    #v(9pt)
    #boxnote[#b([在指定邻域内，若每条捷径独立开通的概率 $p$ 在 $[0.24,0.26]$ 内，合回两端至少节省 $0.003p(s+t)$，其中 $s,t$ 是拆分距离。],[Inside the specified neighborhood, if the independent opening probability $p$ is in $[0.24,0.26]$, restoring both shared sites saves at least $0.003p(s+t)$ for separations $s,t$.])]
    #v(9pt)
    #b([在 $p=1/4$ 时，我们证明该六维区域内的最优布局唯一，恰有四个不同的点。它在全部带标号布局中严格局部最优，各坐标误差小于 $4 times 10^(-12)$。],[At $p=1/4$ the six-dimensional region has a unique minimizer. It uses exactly four sites and is a strict local minimum among all labelled triples. We enclose each site with error below $4 times 10^(-12)$.])
    #small[#b([区域外的全局比较仍未完成。],[Global optimality over all triples remains open.])]

    #pagebreak()
    #top(b([1　问题与六维区域],[1　The problem and the six-coordinate box]))
    #b([在单位区间上添加三条免费双向捷径。每条独立地以概率 $p$ 开通。沿原路径的费用等于移动长度。取两独立均匀点，目标是最小化两点间的期望最短距离。],[On the unit interval add three free bidirectional shortcuts, each independently open with probability $p$. Travel along the line costs its length. We minimize expected shortest distance between independent uniform points.])
    $ E_p (v)=sum_(A subset.eq {1,2,3}) p^(|A|)(1-p)^(3-|A|) integral_0^1 integral_0^1 d_A (u,w) dif w dif u. $
    #b([其中 $d_A$ 为仅集合 $A$ 中的弦开通时的距离。每条弦较小的端点写在前面。使用以下两个布局。],[Here $d_A$ is the distance with exactly the chords in $A$ open. Write the smaller endpoint first. Use the layouts])
    $ V(a,b,c,d,x,y)=((a,c),(x,y),(b,d)), $
    $ W(a,b,c,d)=V(a,b,c,d,a,d). $
    #b([固定第十五篇的候选坐标 $z_0$，并记 $z=(a,b,c,d)$。记号 $a_0,b_0,c_0,d_0$ 依次对应 $z_0$ 的各分量。],[Let $z=(a,b,c,d)$ and fix the trial from Paper XV. The coordinates of $z_0$ are denoted by $a_0,b_0,c_0,d_0$ in order.])
    $ z_0=10^(-6)(174771,281289,681191,832689). $
    #b([四维区域 $Q$ 要求每一分量与 $z_0$ 对应分量相差至多 $0.001$。在六维区域 $Omega$ 中另要求],[The box $Q$ allows each coordinate to differ from its entry in $z_0$ by at most $0.001$. The six-dimensional box $Omega$ requires $z in Q$ and])
    $ |x-a_0|≤0.001, quad |y-d_0|≤0.001. $
    #b([故 $s=|x-a|$ 和 $t=|y-d|$ 均至多为 $0.002$。六个坐标均可独立移动，中央弦的两端可以各向任一方向拆开。所有有限小数均为精确有理数，明确标为近似的量除外。],[Thus $s=|x-a|$ and $t=|y-d|$ are at most $0.002$. All six coordinates vary independently and each central endpoint may move in either direction. Terminating decimals are exact unless explicitly marked approximate.])
    #small[Lean · Fold16 — region16, zone16, order16]

    #pagebreak()
    #top(b([2　主要结论],[2　Main results]))
    #b([#tag[定理 1　合并端点。] 取 $V in Omega$ 和 $0.24≤p≤0.26$，保持 $z$ 不变，则],[#tag[Theorem 1. Restoring shared endpoints.] For $V in Omega$ and $0.24≤p≤0.26$, keep $z$ fixed. Then])
    $ E_p (V)-E_p (W(z)) ≥ 3p/1000 (s+t). $
    #b([若五个或六个不同的点出现在这个区域，合并后成本严格下降。],[For every layout using five or six distinct sites in this box, merging the designated pairs strictly lowers the cost.])
    #v(6pt)
    #b([#tag[定理 2　局部唯一性。] 在 $p=1/4$ 时，存在唯一的 $z_* in Q$，使 $W(z_*)$ 在 $Omega$ 内最优。对于每个 $V in Omega$，有],[#tag[Theorem 2. Local uniqueness.] At $p=1/4$ there is a unique $z_* in Q$ such that $W(z_*)$ minimizes cost on $Omega$. Every $V in Omega$ satisfies])
    #boxnote[$ E_(1/4) (V)-E_(1/4) (W(z_*)) ≥ norm(z-z_*)_2^2/48 + 3/4000 (s+t). $]
    #v(7pt)
    #b([该点位于区域内部，满足 $0<a_*<b_*<c_*<d_*<1$，且 $b_*-a_*<d_*-c_*$。其四个坐标分别与下表中的有理数相差小于 $4 times 10^(-12)$。],[The point is interior, with $0<a_*<b_*<c_*<d_*<1$ and $b_*-a_*<d_*-c_*$. The coordinates differ from the rational vector $K$ below by less than $4 times 10^(-12)$ each.])
    #tab((1fr,1fr,1fr,1fr),[$K_1$],[$K_2$],[$K_3$],[$K_4$],
    [0.174770954648],[0.281288827615],[0.681191163258],[0.832688881121])
    #b([对任意不同于 $W(z_*)$ 的带标号布局，只要对应的六个端点各自偏移至多 $1/2000$，其成本就严格更高。这个结论允许独立改变任一条弦。],[Every distinct labelled layout with all six corresponding endpoints within $1/2000$ of those of $W(z_*)$ costs strictly more. This allows independent changes of every chord.])
    #small[Lean · saves16, sharp16, rigid16, local16, endpoint_split16]

    #pagebreak()
    #top(b([3　无端点区间的积分公式],[3　Integrating across two segments]))
    #b([固定开通状态。设一段长度为 $L$，其内部没有开通弦的端点。以距左端 $z$ 表示位置。到该段外一点的距离为],[Fix the open chords. A segment of length $L$ has no open chord endpoint in its interior. At distance $z$ from its left end, the distance to an exterior point is])
    $ min(z+A,L-z+B), $
    #b([其中 $A,B$ 是两端到该点的距离。任何路线都要先经过一端。两条直线交于 $(L+B-A)/2$，积分得],[where $A,B$ are the endpoint distances to that point. A route first leaves through one end. The lines meet at $(L+B-A)/2$. Their lower envelope integrates to])
    $ J(L,A,B)=L^2/4+L(A+B)/2-(A-B)^2/4. $
    #sec(b([同一段上的两个点],[Both points on one segment]))
    #b([若两端网络距离为 $h$，从 $z$ 到两端的距离为 $A=min(z,L-z+h)$ 和 $B=min(L-z,z+h)$。在 $z$ 处分开，行积分为 $J(z,A,0)+J(L-z,0,B)$。再于 $(L±h)/2$ 处分段，积分得到],[If the ends are distance $h$ apart in the network, let $A=min(z,L-z+h)$ and $B=min(L-z,z+h)$. Splitting at $z$ gives the row integral $J(z,A,0)+J(L-z,0,B)$. Integrating with breaks at $(L±h)/2$ gives])
    $ I(L,h)=L^3/3-(L-h)^3/12. $
    #sec(b([两段之间],[Two different segments]))
    #b([取内部不交的两段，长度为 $L,W$。按行读出两段端点的距离矩阵 $mat(A,B;C,D)$。记],[For segments with disjoint interiors and lengths $L,W$, let the endpoint distance matrix be $mat(A,B;C,D)$. Set])
    $ u(z)=min(z+A,L-z+C), quad v(z)=min(z+B,L-z+D). $
    #b([从第一段到第二段的积分为 $integral_0^L J(W,u(z),v(z)) dif z$，反向另计。],[The ordered contribution is $integral_0^L J(W,u(z),v(z)) dif z$. Count the reverse direction separately.])
    #small[Lean · Vacant, Tents16, Rect16]


    #pagebreak()
    #top(b([4　端点距离矩阵给出的闭式],[4　A formula from endpoint distances]))
    #b([记两条折线各自的转折点为 $h,k$，端点处的差为 $alpha,beta$。由三角不等式，两个转折点均在区间内。],[Write $h,k$ for the two turning points and $alpha,beta$ for the endpoint differences. The triangle inequality puts both turns inside the segment.])
    $ h=(L+C-A)/2, quad k=(L+D-B)/2, quad m=(h+k)/2, $
    $ alpha=A-B, quad beta=C-D. $
    #b([在第一个转折点之前，$u-v=alpha$。在第二个转折点之后，$u-v=beta$。中间一段为线性，宽度为 $|alpha-beta|/2$。在这一段上，用梯形法计算平方的积分会多算宽度乘以 $(alpha-beta)^2/6$。故],[Before the first turn, $u-v=alpha$. After the second, $u-v=beta$. The intervening ramp is linear and has width $|alpha-beta|/2$. The trapezoidal rule overestimates the integral of the square on this ramp by its width times $(alpha-beta)^2/6$. Hence])
    $ R=integral_0^L (u-v)^2 dif z=m alpha^2+(L-m) beta^2-|alpha-beta|^3/12. $
    #b([代回第 3 节，得到有向矩形积分],[Substituting into Section 3 gives the ordered rectangle integral])
    #boxnote[$ (L W^2)/4+ W/2 (J(L,A,C)+J(L,B,D))-R/4. $]
    #sec(b([拼合整个区间],[Assembling the interval]))
    #b([将四个端点坐标排序，在这些位置切开路径。对五段各用一次 $I$，再对二十个有向异段组合用上式。外侧尾段的自由端到内部的距离，等于尾长加相邻站点到内部的距离。重合坐标产生零长段，公式仍成立。],[Cut at the four sorted endpoint coordinates. Sum five copies of $I$ and twenty ordered rectangles. For a free end of an outer tail, add the tail length to the distance from its adjacent site to an interior point. Coincident coordinates produce zero lengths, for which the formulas still hold.])
    #small[Lean · Tents16, Rect16, Cells16]

    #pagebreak()
    #top(b([5　两条捷径的拆分公式],[5　Splitting a pair of shortcuts]))
    #b([一条弦 $(a,b)$ 使成本相对 $1/3$ 改变 $F(a,b)$。按第 4 节的方法对三个区间求和，记 $l=b-a$，得],[One chord $(a,b)$ changes the baseline $1/3$ by $F(a,b)$. Summing over three segments by Section 4 with $l=b-a$ gives])
    $ F(a,b)=-l(1-l)/2-l^3/12+l(a+b-1)^2/2. $
    #b([考虑 $(a,c),(x,d)$，设 $0≤a,x≤c≤d≤1$，$s=|x-a|≤d-c$，当 $x≥a$ 时还要求 $s≤c-x$。],[Take $(a,c),(x,d)$ with $0≤a,x≤c≤d≤1$, $s=|x-a|≤d-c$ and, for $x≥a$, $s≤c-x$.])
    #align(center)[#image("sites.svg",width:94%)]
    #small[#b([图 2　向内拆形成交叉弦，向外拆形成嵌套弦。],[Figure 2. Inward motion gives crossing chords and outward motion gives nesting.])]
    #v(5pt)
    #b([将两条弦各自的端点认作一站，依次标为 A 和 B。两站距离是四种跨站距离 $s,d-a,c-x,d-c$ 的最小值 $s$。图中从左至右分别为 ABAB 和 BAAB。同站距离为零。代入第 4 节，按 $s$ 收集同类项后，成本为],[Identify the ends of each chord as sites A and B respectively. The least of $s,d-a,c-x,d-c$ is $s$. The orders are ABAB and BAAB. Within a site the distance is zero. Substitution in Section 4 and collection in $s$ give the cost])
    $ 1/3+F(a,c)+F(c,d)+ s q_± (a,c,d,s), quad x=a±s. $
    #text(size:13.1pt)[
    $ 12q_+ &= 12a(2-c-d)+3c^2+6c d-9d^2+12(d-c)\
           &quad +3s(d-c-2)+9s^2, \
      12q_- &= 24a(c+d-2)-9c^2-6c d-9d^2+12(c+d)\
           &quad +s(18-15c-9d)+5s^2. $]
    #small[Lean · Single, PairSites, PairDefs, PolyIn, PolyOut, Edge16]

    #pagebreak()
    #top(b([6　合并两端的成本差],[6　Comparing all opening states]))
    #b([若一列按序排列的点免费互通，成本为 $1/3$ 加上每对相邻点的 $F$ 之和。理由是，从最右点 $b$ 延伸到新点 $c$ 时，$b$ 把旧网络与右侧隔开。两点均在左侧则距离不变，均在右侧则只受新弦影响，分居两侧则经 $b$ 相加。故逐点的距离改变量与只添加 $(b,c)$ 时一样。],[When sorted sites all communicate freely, the cost is $1/3$ plus the sum of $F$ over consecutive sites. To extend the rightmost site $b$ to a new site $c$, observe that $b$ separates the old network from the right. Left pairs are unchanged, right pairs see only the new chord, and mixed distances add at $b$. Thus the pointwise change equals that of adding $(b,c)$ to the bare line.])
    #b([记 $D(a,c,d,x)=s q_± (a,c,d,s)$，符号依第 5 节选取。定义],[Write $D(a,c,d,x)=s q_± (a,c,d,s)$ with the sign from Section 5. Set])
    #text(size:13.6pt)[
    $ U(a,b,x)=F(min(a,x),max(a,x))+F(max(a,x),b)-F(a,b), $
    $ G_p (a,b,c,d,e,x) &= (1-p)^2 (F(x,e)-F(a,e)) \
                        &quad +p(1-p)(D(a,c,d,x)+F(x,b)-F(a,b)) \
                        &quad +p^2 U(a,b,x). $]
    #b([中央弦关闭时差为零。仅中央弦开通时在 $F(a,y)$ 处拆差。另有一条开通时，左组合用第 5 节，右组合反射后再用该节。两侧的间隙条件在 $Omega$ 内均满足。三条全开时，额外允许 $x$ 与 $a$、$y$ 与 $d$ 免费互通只会降低或保持成本。对合并后的布局，这些点本已互通。],[If the central chord is closed, the difference vanishes. If it alone opens, telescope at $F(a,y)$. With one more chord open, use Section 5 on the left and its reflection on the right. Both gap conditions hold throughout $Omega$. With all three open, also joining $x$ to $a$ and $y$ to $d$ for free can only decrease cost. In the merged layout all these sites already communicate freely.])
    #b([应用首段的公式及 $F(1-b,1-a)=F(a,b)$，可得],[The first paragraph and $F(1-b,1-a)=F(a,b)$ now yield])
    #boxnote[#text(size:13.7pt)[
    $ E_p (V)-E_p (W(z)) &≥ p G_p (a,b,c,y,y,x) \
       &quad +p G_p (1-d,1-c,1-b,1-x,1-a,1-y). $]]
    #small[Lean · Chain, Chain16, Edge16 (collapse16)]

    #pagebreak()
    #top(b([7　四种拆分方向的统一下界],[7　One bound for four directions]))
    #b([对每个方向，令 $x=a±s$。把 $G_p$ 中三项分别提出因子 $s$，得到三个至多二次的多项式 $S,T,U'$，即],[For each direction put $x=a±s$. Factoring $s$ out of the three terms of $G_p$ gives polynomials $S,T,U'$ of degree at most two, with])
    $ G_p = s ((1-p)^2 S + p(1-p) T +p^2 U'). $
    #b([这个恒等式包含 $s=0$。取 $r=0.001$。将 $(a,b,c,d,e,s)$ 各分量在下列相应中心附近分别放宽至半径 $r$。右侧先作反射，$s$ 在该侧代表 $t$。],[This identity includes $s=0$. Allow each entry of $(a,b,c,d,e,s)$ radius $r=0.001$ around the appropriate center below. Reflect the right side first, using $s$ there for $t$.])
    $ (a_0,b_0,c_0,d_0,d_0,r), quad (1-d_0,1-c_0,1-b_0,1-a_0,1-a_0,r). $
    #b([以偏移量 $delta_i$ 为变量，将每个多项式展开，合并同类项。常数项保留，一次项与二次项分别减去绝对系数和乘 $r$ 与 $r^2$。所得下界再向下取整到十万分之一。],[Expand each polynomial in deviations $delta_i$, collecting like terms. From the constant subtract $r$ times the sum of absolute linear coefficients and $r^2$ times the sum of absolute quadratic coefficients. Round down to multiples of $10^(-5)$.])
    #tab((1.25fr,0.95fr,0.95fr,0.95fr,1.4fr),
       [#b([侧与方向],[Side, motion])],[$10^5 S$],[$10^5 T$],[$10^5 U'$],[#b([加权下界],[Weighted min.])],
       [#b([左向外],[Left out])],[4348],[−244],[−28976],[0.003752416],
       [#b([左向内],[Left in])],[−4616],[30251],[−9970],[0.022773088],
       [#b([右向外],[Right out])],[5327],[4804],[−27998],[0.0194869],
       [#b([右向内],[Right in])],[−5601],[23832],[−13584],[0.003293808])
    #b([前三个数为放大后的下界。恢复原尺度并代入首式括号后，每行关于 $p$ 的二次项系数均为负。故只需取 $0.24$ 与 $0.26$ 两端的较小值，即末列。四项均超过 $0.003$，代回第 6 节即证定理 1。],[The first three numbers are scaled lower bounds. After undoing the scale, each weighted quadratic in $p$ has negative leading coefficient. The last column takes the lesser value at $0.24$ and $0.26$. All exceed $0.003$. Section 6 proves Theorem 1.])
    #small[Lean · Factors16, RateLIn, RateLOut, RateRIn, RateROut, Fold16]

    #pagebreak()
    #top(b([8　四点成本的曲率],[8　Curvature of the four-site cost]))
    #b([现在固定 $p=1/4$。以 $S_0,T_0,U_0$ 表示开通一条、两条、三条弦时，各状态相对基准的成本改变量之和。在 $Q$ 中有 $b-a<min(c-b,d-c)$。仅 $(a,c),(b,d)$ 开通时用第 5 节，其余情形用第 6 节的相邻点公式。于是],[Fix $p=1/4$. Let $S_0,T_0,U_0$ sum the changes from baseline over states with one, two and three open chords respectively. On $Q$, $b-a<min(c-b,d-c)$. Use Section 5 for the pair $(a,c),(b,d)$ and the consecutive-site formula of Section 6 otherwise. Thus])
    #text(size:14pt)[
    $ S_0 &= F(a,c)+F(a,d)+F(b,d), \
      T_0 &= 2 F(a,c)+2 F(c,d)+F(a,b)+F(b,d) \
          &quad +(b-a) q_+ (a,c,d,b-a), \
      U_0 &= F(a,b)+F(b,c)+F(c,d). $]
    #boxnote[$ E_(1/4) (W(z))=1/3+f(z)/4, quad f=(9S_0+3T_0+U_0)/16. $]
    #sec(b([二次型的下界],[Bounding the quadratic form]))
    #b([三次多项式 $f$ 的 Hessian 矩阵 $H$ 各项均为仿射函数。以中心值加减 $0.001$ 倍一次项绝对系数和，得各非对角元均至多为 $-0.0198631875$，四个行和的下界依次为],[The Hessian $H$ of the cubic $f$ has affine entries. Taking the center value plus or minus $0.001$ times the absolute coefficient sum of the linear terms bounds each off-diagonal entry above by $-0.0198631875$. The row sums have respective lower bounds])
    $ 2.23245625, quad 0.48630225, quad 0.40542975, quad 2.28112875. $
    #b([因此对任意向量 $u$，按行和配方可得],[Completing squares with the row sums gives, for every vector $u$,])
    #text(size:14pt)[$ u^⊤ H u = sum_i (sum_j H_(i j)) u_i^2+sum_(i<j) (-H_(i j))(u_i-u_j)^2 ≥ norm(u)_2^2/3. $]
    #small[Lean · Energy16, Curvature16]

    #pagebreak()
    #top(b([9　最优点的存在与唯一性],[9　Existence and uniqueness]))
    #b([取 $z,v in Q$，令 $h=v-z$。将三次多项式沿 $z+t h$ 展开。由于二阶导数为仿射函数，二阶余项等于在 $t=1/3$ 处的二阶导数的一半。直接比较系数可得],[Take $z,v in Q$ and put $h=v-z$. Expand the cubic on $z+t h$. Its second derivative is affine, so the remainder after the linear term is half that derivative at $t=1/3$. Comparing coefficients gives])
    $ f(v)=f(z)+nabla f(z) dot h + 1/2 h^⊤ H((2z+v)/3) h. $
    #b([因 $Q$ 为凸集，第 8 节给出],[By convexity of $Q$, Section 8 gives])
    $ f(v)≥ f(z)+nabla f(z) dot h +norm(h)_2^2/6. $
    #b([以中点 $m=(z+v)/2$ 为展开点，分别对 $z,v$ 应用上式并相加。一次项消去，得到],[Apply this twice with base point $m=(z+v)/2$, once to $z$ and once to $v$. The linear terms cancel, leaving])
    $ f(z)+f(v) ≥ 2f(m)+norm(v-z)_2^2/12. $
    #sec(b([从四个坐标回到六个坐标],[Returning to all six coordinates]))
    #b([非空闭盒 $Q$ 紧致，连续函数 $f$ 在其中取到最小值，记一个最小点为 $z_*$。将 $v=z_*$ 代入上式，利用 $f(m)≥f(z_*)$ 并除以 4，得],[The nonempty closed box $Q$ is compact. Its continuous function $f$ attains a minimum at some $z_*$. Set $v=z_*$, use $f(m)≥f(z_*)$, and divide by four. This gives])
    $ E_(1/4) (W(z))-E_(1/4) (W(z_*)) ≥ norm(z-z_*)_2^2/48. $
    #boxnote[#b([加上定理 1 的拆分代价即得定理 2 的不等式。等号若对应最小成本，必须同时有 $z=z_*$ 和 $s=t=0$。这就证明了六维区域内的唯一性。],[Adding Theorem 1 gives the inequality of Theorem 2. Attaining the minimum forces both $z=z_*$ and $s=t=0$, proving uniqueness in the six-dimensional box.])]
    #small[Lean · Taylor16, Domain16, Attained16, Sharp16, Rigid16]

    #pagebreak()
    #top(b([10　最优点在哪里],[10　Locating the minimizer]))
    #b([取第 2 节中的有理向量 $K in Q$。直接对第 8 节的 $f$ 求导，在 $K$ 处代入有理数，得],[Use the rational vector $K in Q$ from Section 2. Differentiate $f$ in Section 8 and substitute the four rational coordinates. The result is])
    $ g=nabla f(K)=10^(-24)/64 vec(-8720236034817,1981549439031,7509226834209,12444312272121), quad 3 norm(g)_2^2<10^(-24). $
    #b([对 $h=v-K$，利用 $norm(h+6g)_2^2≥0$ 得 $g dot h≥-norm(h)_2^2/12-3 norm(g)_2^2$。结合第 9 节可知],[For $h=v-K$, expanding $norm(h+6g)_2^2≥0$ gives $g dot h≥-norm(h)_2^2/12-3 norm(g)_2^2$. Section 9 yields])
    $ f(v) ≥ f(K)-10^(-24)+norm(v-K)_2^2/12. $
    #b([由于 $f(z_*)≤f(K)$，得到 $norm(z_*-K)_2^2≤12 times 10^(-24)$，从而每个坐标的误差小于 $4 times 10^(-12)$。记 $N=1/3+f(K)/4$。],[Since $f(z_*)≤f(K)$, we have $norm(z_*-K)_2^2≤12 times 10^(-24)$, giving coordinate errors below $4 times 10^(-12)$. Set $N=1/3+f(K)/4$.])
    $ N approx 0.249991830633247093301713121245, $
    $ N-1/(4 times 10^24)≤ E_(1/4) (W(z_*))≤N. $
    #sec(b([严格局部最优性],[Strict local optimality]))
    #b([每个最优坐标距离 $z_0$ 对应坐标小于 $10^(-6)$。故将六个端点各自移动至多 $0.0005$ 仍在 $Omega$ 内。四个点的次序和外侧两间隙的不等式在整个 $Q$ 内都成立。结合唯一性，定理 2 得证。],[Each optimal coordinate differs from the corresponding entry of $z_0$ by less than $10^(-6)$. Moving any or all six endpoints by up to $0.0005$ therefore stays in $Omega$. The site order and the strict inequality between the outer gaps hold throughout $Q$. Uniqueness completes Theorem 2.])
    #small[Lean · Locate16, Strict16, Value16, SplitMain]

    #pagebreak()
    #top(b([11　证明核验与独立复算],[11　Verification and cross-checks]))
    #b([使用第十六篇目录中的 Lean 4.19.0 工程和锁定的 Mathlib 依赖。以下命令从工程根目录运行，核验脚本会在指定目录保存日志。首次核验使用空目录。],[Use the standalone Lean 4.19.0 project with its pinned Mathlib dependencies. From the project root, run the commands below with an empty build directory. The verifier saves a log there.])
    #boxnote[#text(size:11.1pt)[```sh
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir check
python3 -B checks/audit.py
```]]
    #v(6pt)
    #b([前两行核验从 `SplitMain.lean` 可达的全部 164 个本地模块。312 条公理报告涉及 283 个不同声明，依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。],[The first two lines check all 164 local modules reachable from `SplitMain.lean`. The 312 axiom reports cover 283 distinct declarations and use only `propext`, `Classical.choice` and `Quot.sound`.])
    #tab((1fr,1.4fr),[#b([结果],[Result])],[Lean],
       [#b([双弦与合并],[Pairs and merging])],[`cost16`, `collapse16`],
       [#b([区间下界],[Uniform bound])],[`saves16`],
       [#b([最小点与唯一性],[Minimum and uniqueness])],[`core_exists16`, `sharp16`, `rigid16`],
       [#b([完整局部定理],[Full local result])],[`endpoint_split16`])
    #sec(b([另一种积分算法],[A second integration method]))
    #b([第三行需要 Python 和 SymPy。把每条候选路线的仿射费用与其他路线逐一比较，裁剪出它达到最小值的多边形，再用有理数积分。程序复核了 105 个交叉和 130 个嵌套算例、24 个拆分算例及 $z_0,K$ 的成本。区间证明由 Lean 完成，复算用于对照公式。],[The third command requires Python and SymPy. For each affine route cost, clipping against its rivals gives the polygon where it is minimal. Exact rational integration checks 105 crossing cases, 130 nested cases, 24 split examples and the costs at $z_0,K$. These tests cross-check the formulas. Lean proves the interval statements.])
    #small[`build-log.txt` · `checks/audit.txt` · `checks/integration.py` · `checks/algebra.py`]

    #pagebreak()
    #top(b([12　结论的范围],[12　Scope of the results]))
    #b([第十五篇中六位小数候选与本篇有理点 $K$ 的成本差约为 $1.36442 times 10^(-14)$。本篇说明了这个候选附近的结构。在最优点附近，移动四个主坐标有二次下界，拆开重合端点另有一次下界。],[The six-decimal trial from Paper XV costs about $1.36442 times 10^(-14)$ more than the rational trial $K$. The main result concerns the structure near that trial. Moving the four main coordinates incurs a quadratic lower bound, with an additional linear penalty for separating shared endpoints.])
    #sec(b([与两类布局的整体比较],[Two comparisons over entire families]))
    #b([在 $p=1/4$ 时，由第十五篇的比较及 $E_(1/4) (W(z_*))≤N<E_(1/4) (W(z_0))$，有以下严格差距。],[At $p=1/4$, the comparisons in Paper XV and $E_(1/4) (W(z_*))≤N<E_(1/4) (W(z_0))$ imply these strict margins.])
    #tab((2.6fr,1fr),[#b([比较布局],[Competitor])],[$E_"other"-E_"min box"$],
       [#b([三条弦共用同一点],[All three chords share a site])],[$>0.000153$],
       [$W(a,b,1-b,1-a)$, $0≤a≤b$, $3b≤1+a$],[$>0.000085$])
    #boxnote[#b([全局问题仍在。定理 1 仅适用于 $Omega$。定理 2 没有排除区域外成本更低的布局。下一步要控制其他端点次序，并量化何时能将它们合并。],[The global question remains open. Theorem 1 applies only in $Omega$. Theorem 2 leaves open the possibility of lower costs elsewhere. A next step is to treat other endpoint orders and determine when they allow merging.])]
    #sec(b([本系列的前置结果],[Earlier results in this series]))
    #small[
      1. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/c7f12f6a18ba94947a8ceef8d4e687f68c43258f/continuum")[Z. Zhang. Continuum limits and re-entry of optimal shortcut layouts on paths. IX (2026). ↗]
      2. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/fbcc0989362d4f5886ad070a88d0d04d1e3c1cb7/theta")[Z. Zhang. Symmetry breaking and a hub bound for three stochastic shortcuts. XV (2026). ↗]
    ]
    #v(5pt)
    #small[#b([Zijia Zhang 发起并指导项目。ChatGPT 参与提出问题、推导、证明、形式化、复算、制图及双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivation, proofs, formalization, computations, figures and bilingual writing. This working manuscript has not been peer reviewed and makes no claim of priority.])]

  ]
}
