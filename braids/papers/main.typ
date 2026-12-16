#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([三条随机捷径的单次交叉与最优四点间距],[A single switch between hub and crossing layouts for three stochastic shortcuts])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第十四篇],[STOCHASTIC SHORTCUTS ON A PATH  /  XIV])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.14]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(15.0pt,15.2pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(20.0pt,17.5pt),justify:true,spacing:0.81em)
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
    #text(font:sans,size:10pt,fill:muted)[#b([连续网络 · 组合优化 · Lean 4],[Continuous networks · Optimization · Lean 4])]
    #sec(b([摘要],[Abstract]))
    #b([在单位区间上放置三条免费双向捷径，各以概率 $p$ 独立开通。两名旅客的位置独立均匀，目标是使他们之间的期望最短距离最小。我们比较两类布局的最小成本，即所有共端点布局与中间间距不小于两侧间距的对称交叉弦布局。],[Three free bidirectional shortcuts on the unit interval open independently with probability $p$. We minimize expected shortest distance between independent uniform points. We compare all common-endpoint layouts with a symmetric family of crossing chords whose middle gap is at least as large as either outer gap.])

    #image("layouts.svg",width:100%)
    #small[#b([图 1　比较中使用的两个有理数布局。各点按横坐标比例绘制，弧线相交处不连通。],[Figure 1. Two rational comparison layouts, with sites drawn to scale. Crossing arcs do not connect.])]
    #v(8pt)
    #boxnote[
      #b([在 $0<p<1$ 内，两类最小成本恰好相等一次。交点满足],[The two minima agree exactly once on $0<p<1$. The crossing satisfies])
      $ 0.222276269517 < theta < 0.222276269518. $
      #b([左侧共端点更好，右侧交叉弦更好。对 $0<p≤1/2$，交叉弦族内的最优参数唯一，且中间间距严格较大。],[Hubs win to the left and crossing chords win to the right. For $0<p≤1/2$ the crossing family has a unique optimizer with a strictly larger middle gap.])
    ]
    #v(7pt)
    #b([这把共端点仍可能全局最优的概率上界从 $0.38$ 降至 $theta$。其他布局可能更早胜出，本文没有确定全局转变点。],[This lowers the upper bound for global hub optimality from $0.38$ to $theta$. Other layouts may win earlier. The global transition remains undetermined.])

    #pagebreak()
    #top(b([1　模型与主定理],[1　Model and main theorem]))
    #b([布局 $u$ 是三个带标号的点对，允许重复和退化。闭合的捷径不可用，沿原线行走按长度计费。记 $d_A$ 为子集 $A$ 中的捷径开通时的距离，$q=1-p$。定义],[A layout $u$ consists of three labelled pairs. Repetitions and loops are allowed. Closed shortcuts are unavailable and path travel costs length. Write $d_A$ for the distance when just the labels in $A$ are open. Put $q=1-p$ and define])
    $ E_p (u)=sum_(A subset.eq {1,2,3}) p^(|A|) q^(3-|A|) integral_0^1 integral_0^1 d_A (s,t) dif s dif t. $
    #b([记 $H(p)$ 为三条弦有公共端点的布局的最小值。另一类布局由下式给出，$B(p)$ 为其最小值。],[Let $H(p)$ be the minimum over layouts with a common endpoint. Define $B(p)$ as the minimum over])
    $ (a,c), (a,d), (b,d), quad c=1-b, quad d=1-a, $
    $ (a,b) in Delta = { (a,b) : 0≤a≤b, quad 3b≤1+a }. $
    #b([最后一个约束等价于 $b-a≤c-b$。两族均紧，距离是有限条路线长度的最小值，成本连续，故最小值可取到。],[The last condition means $b-a≤c-b$. Both families are compact. A finite minimum of continuous route costs gives continuous distances, so both minima are attained.])
    #sec(b([定理 1　唯一交点],[Theorem 1　Unique crossing]))
    #b([记首页给出的左右界为 $L,U$。存在唯一的 $theta in (0,1)$ 满足 $H(theta)=B(theta)$，且 $L<theta<U$。],[Write $L,U$ for the bounds on the first page. Exactly one $theta in (0,1)$ satisfies $H(theta)=B(theta)$, and $L<theta<U$.])
    $ H(p)<B(p) quad (0<p<theta), $
    $ B(p)<H(p) quad (theta<p<1). $
    #b([因此，对 $theta<p<1$，任何共端点布局都不可能全局最优。对 $0<p<theta$，上述交叉弦族同样被排除。],[Thus no hub is globally optimal for $theta<p<1$, and no member of this crossing family is globally optimal for $0<p<theta$.])
    #small[#b([证明见第 2 至 11 节。下文所有有限小数均作精确有理数处理。],[Sections 2–11 prove the result. All terminating decimals below denote exact rationals.])]

    #pagebreak()
    #top(b([2　把共端点成本写成二次式],[2　Quadratic costs for hubs]))
    #b([对于 $p>0$，从成本中减去无捷径基准 $1/3$，再除以 $p$。记所得量为 $C_p$。单条弦 $(l,r)$ 开通时的成本变化为],[For $p>0$ subtract the baseline $1/3$ and divide by $p$. Call the result $C_p$. The change from opening one chord $(l,r)$ is])
    $ F(l,r)=-h(1-h)/2-h^3/12+h(l+r-1)^2/2, quad h=r-l. $
    #b([令 $m=(l+r)/2$，$ell=h/2$。按第 3 节的单弦公式，正向节省超过 $2u$ 的区域是矩形去掉边长为 $ell-u$ 的直角等腰三角形。两种方向合计得],[Set $m=(l+r)/2$, $ell=h/2$. By the one-chord formula in Section 3, forward saving exceeds $2u$ on a rectangle minus a right isosceles triangle of leg $ell-u$. Including both directions gives])
    $ F(l,r)=-4 integral_0^ell ((m-u)(1-m-u)-(ell-u)^2/2) dif u. $
    #b([连通的一组免费捷径将其端点视为同一点。总成本变化等于按位置排序的相邻端点对的 $F$ 之和。],[Connected free shortcuts identify their endpoints. The total cost change is the sum of $F$ over consecutive sites in sorted order.])
    #b([确切地说，固定起点和终点，沿途经过的完整间隙可全部省去，两端的部分间隙各取到最近边界的距离。同一间隙内则在直达和绕行间取小。由此每个间隙的节省可逐项相加。],[Indeed, complete intervening gaps can be skipped. In each partially traversed end gap one pays the distance to the nearer boundary. Within a single gap one takes the shorter of direct travel and the detour. The savings therefore add gap by gap.])
    #sec(b([两种位置次序],[Two orders]))
    #b([由反射和重标号，仅需考虑 $0≤a≤x≤y≤z≤1$，公共点为 $a$ 或 $x$。记 $F_(i j)=F(i,j)$。按八种开通状态加权可得],[By reflection and relabelling, take $0≤a≤x≤y≤z≤1$ with the hub at $a$ or $x$. Write $F_(i j)=F(i,j)$. Weighting the eight states gives])
    $ C_p^"out" = F_(a x)+q F_(a y)+q^2 F_(a z)+p F_(x y)+p q F_(x z)+p F_(y z), $
    $ C_p^"in" = F_(a x)+F_(x y)+q F_(x z)+p F_(y z). $
    #b([例如，第一式的 $a,z$ 项要求只有最远的弦开通，除以 $p$ 后权重为 $q^2$。这些等式包括所有端点重合情形。],[For example, the outer $a,z$ term requires only the farthest chord to open, producing weight $q^2$ after division by $p$. The identities include coincident sites.])
    #small[Lean · Single, Chain, HubCost, HubCases, Polar]

    #pagebreak()
    #top(b([3　两条交叉弦的重叠节省],[3　Overlapping savings of two chords]))
    #b([考虑只开通 $(a,c),(b,d)$。设 $r=b-a=d-c$，$g=c-b≥r$。任何同时经过两条弦的路线均可改为至多经过一条，且不会更长。],[Open just $(a,c),(b,d)$. Put $r=b-a=d-c$ and $g=c-b≥r$. Every route using both chords can be shortened or matched by one using at most one chord.])
    #b([只需考察按顺序使用第一条、第二条弦的四种方向，反向路线覆盖另一顺序。下表比较从第一条弦入口到第二条弦出口的费用。],[It suffices to take the first chord then the second, reversing the trip for the other order. Compare costs from the first entry to the last exit.])
    #tab((1fr,1fr,2fr), [#b([入口与出口],[Entry, exit])],[#b([两弦],[Both])],[#b([替代路线],[Replacement])],
    [$a,d$],[$g$],[$a arrow.r c arrow.r d quad (r)$],
    [$a,b$],[$r$],[$a arrow.r b quad (r)$],
    [$c,d$],[$r$],[$c arrow.r d quad (r)$],
    [$c,b$],[$d-a$],[$c arrow.r b quad (g)$])
    #b([所以两条弦的合并节省是各自节省的最大值。为避免重复计算，先把两项相加，再减去较小的节省。令],[Thus the joint saving is the larger individual saving. Subtract the smaller saving from the sum to avoid double counting. Set])
    $ m=(a+c)/2, quad ell=(c-a)/2, quad e=m-b≥0. $
    #b([若 $s≤t$，单弦 $(a,c)$ 的节省是 $2 max(0,min(ell,t-s-ell,m-s,t-m))$。另一条弦的中点为 $1-m$。取两者最小值并令 $P=m-s$，$Q=m-(1-t)$，得],[For $s≤t$ the first saving is $2 max(0,min(ell,t-s-ell,m-s,t-m))$. The other midpoint is $1-m$. Taking the smaller saving and setting $P=m-s$, $Q=m-(1-t)$ gives])
    $ 2 max(0,min(ell,P,Q,P+Q-e)). $
    #small[Lean · CrossMetric, OverlapDefect, Corrected]

    #pagebreak()
    #top(b([4　被多算的面积],[4　The excess area]))
    #b([删去 $P+Q-e$ 这一项会给重叠节省一个上界。它和真实值之间的差有简单的表达式。定义],[Dropping $P+Q-e$ gives an upper bound on the overlap. Its excess has a simple form. Define])
    $ w(u)=max(0,min(u-b,m-u)). $
    #b([当 $P,Q$ 中有一个不在 $(0,e)$ 内时，差为零。否则 $ell≥e$，比较 $P+Q$ 与 $e$，差恰为 $2 min(P,Q,e-P,e-Q)$。因此差在整个正方形上可写成 $2 min(w(s),w(1-t))$，这里先只计算正向节省。],[The excess vanishes unless $0<P,Q<e$. Inside that square $ell≥e$. Splitting at $P+Q=e$ gives excess $2 min(P,Q,e-P,e-Q)$. Thus the forward correction is $2 min(w(s),w(1-t))$ on the unit square.])
    #image("fold.svg",width:100%)
    #small[#b([图 2　折线的支集为 $[b,m]$，两变量修正项的等高线为正方形。],[Figure 2. The tent is supported on $[b,m]$. The two-variable correction has square level sets.])]
    #v(6pt)
    #b([固定 $s$ 并记 $h=w(s)$。将第二个变量沿中点折叠，行积分为 $4 integral_0^(e/2) min(h,u) dif u=2 e h-2 h^2$。再折叠一次得],[Fix $s$ and write $h=w(s)$. Fold the second variable about its midpoint to get the row integral $4 integral_0^(e/2) min(h,u) dif u=2 e h-2 h^2$. A second fold gives])
    $ 2 integral_0^(e/2) (2 e h-2 h^2) dif h=e^3/3. $
    #b([因 $m≤1/2$，该正向支集位于 $s≤t$。计入反向后，上界中多出的成本为 $2e^3/3=(1+a-3b)^3/12$，仅等间距时为零。],[As $m≤1/2$, the forward support lies in $s≤t$. Including the reverse direction, the excess cost is $2e^3/3=(1+a-3b)^3/12$. It vanishes exactly at equal spacing.])
    #small[Lean · FoldIntegral, Corrected, WideArea]

    #pagebreak()
    #top(b([5　交叉弦的精确成本],[5　Exact cost of the crossing layout]))
    #b([把修正前的正向重叠量沿 $t$ 积分。记 $h=min(ell,max(0,m-s))$，所得行积分为 $2 m h-h^2$。其中 $s in [0,m-ell]$ 时 $h=ell$，随后线性降到零。继续积分得到],[Integrating the uncorrected forward overlap over $t$ gives $2 m h-h^2$, with $h=min(ell,max(0,m-s))$. Here $h=ell$ up to $s=m-ell$, then falls linearly to zero. Thus the integral is])
    $ J=(m-ell)(2m ell-ell^2)+m ell^2-ell^3/3. $
    #b([令 $G_p (a,b)$ 表示这一布局的归一化成本。分类求和，$S,T,V$ 分别为恰有一条、两条和三条弦开通时，各状态相对基准的变化量之和。],[Let $G_p (a,b)$ be the normalized cost of this layout. Sum changes from the baseline over states with exactly one, two and three open chords, respectively.])
    $ S=2F_(a c)+F_(a d), $
    $ T=4F_(a c)+2F_(a b)+2(J-e^3/3), $
    $ V=2F_(a b)+F_(b c). $
    #boxnote[$ G_p (a,b)= q^2 S+p q T+p^2 V. $]
    #v(5pt)
    #b([验证 $T$ 时，两种共端点状态贡献 $F_(a c)+F_(c d)$ 和 $F_(a b)+F_(b d)$。第三种状态贡献 $F_(a c)+F_(b d)+2(J-e^3/3)$。用反射对称化简即可。全部开通时四点连通，使用第 2 节的相邻间隙公式。],[For $T$, the two shared-endpoint states contribute $F_(a c)+F_(c d)$ and $F_(a b)+F_(b d)$. The third contributes $F_(a c)+F_(b d)+2(J-e^3/3)$. Reflection gives the displayed sum. With all chords open the four sites are connected, so Section 2 applies.])
    #b([在 $b=(1+a)/3$ 处，这正是第十三篇的等间距成本式。允许 $b$ 改变，使我们能在整个三角形上优化一个三次多项式。],[At $b=(1+a)/3$ we recover the equally spaced cost of Paper XIII. Varying $b$ lets us optimize a cubic on the whole triangle.])
    #small[Lean · WideFormula.formula, Intervals.same_space]

    #pagebreak()
    #top(b([6　交叉弦族内的唯一性],[6　Uniqueness in the crossing family]))
    #b([#tag[定理 2]　若 $0<p≤1/2$，则 $G_p$ 在 $Delta$ 上有唯一最小点，且该点满足 $0<a<b$ 和 $3b<1+a$。],[#tag[Theorem 2]　For $0<p≤1/2$, $G_p$ has a unique minimizer on $Delta$. It satisfies $0<a<b$ and $3b<1+a$.])
    #sec(b([二次式的区间检验],[Checking quadratics on an interval]))
    #b([若 $R(p)=i+j p+k p^2$，记 $R[u,v]=i+j(u+v)/2+k u v$。在 $p=(1-t)u+t v$ 处，直接展开有],[For $R(p)=i+j p+k p^2$, put $R[u,v]=i+j(u+v)/2+k u v$. For $p=(1-t)u+t v$, expansion gives])
    $ R(p)=(1-t)^2 R[u,u]+2t(1-t)R[u,v]+t^2 R[v,v]. $
    #b([当 $0≤t≤1$ 时，三个系数均非负且和为一。此法也逐项适用于矩阵。],[For $0≤t≤1$ these weights are nonnegative and sum to one. The same identity applies entry by entry to matrices.])
    #sec(b([中点不等式],[Midpoint inequality]))
    #b([令 $X,Y in Delta$，$M=(X+Y)/2$。因 $G$ 是三次式，中点处的奇次项相消。记 $D^2 G$ 为海塞矩阵。],[Let $X,Y in Delta$, $M=(X+Y)/2$. The odd terms of the cubic cancel about $M$. With $D^2 G$ the Hessian,])
    $ G_p (X)+G_p (Y)-2G_p (M) $
    $ = (X-Y)^⊤ (D^2 G_p (M))/4 (X-Y) ≥ norm(X-Y)^2/32. $
    #b([为证不等式，只需在三角形的三个顶点，对概率对 $(0,0),(0,1/2),(1/2,1/2)$ 检查 $D^2 G/4-I/32$。九个矩阵的左上元与行列式皆正。海塞矩阵随坐标仿射变化，故结论处处成立。若存在两个不同的最小点，中点就会更优。],[Check $D^2 G/4-I/32$ at the three vertices and probability pairs $(0,0),(0,1/2),(1/2,1/2)$. All nine leading entries and determinants are positive. The Hessian is affine in position, so the inequality holds throughout. Two distinct minima would admit a better midpoint.])
    #small[Lean · ConvexB.midpoint_ineq, InteriorB.unique_braid]

    #pagebreak()
    #top(b([7　三条边上的严格改进],[7　Strict improvements on all three faces]))
    #b([要证明定理 2 的内部性，下面对每条边都给出一个可行的改动。记 $D$ 为改动前的 $G_p$ 减去改动后的值。],[To finish Theorem 2 we give a feasible move from each face. Write $D$ for the old value of $G_p$ minus the new one.])
    #b([#tag[重合边]　若 $a=b$，取 $s=p/20$ 和 $z=a+2a^2$。令],[#tag[Coincidence]　For $a=b$ set $s=p/20$ and $z=a+2a^2$. Take])
    $ a'=a-6z s/7, quad b'=a+(1-2a)s-2z s/7. $
    #b([由 $z≤2a$ 及 $1+a'-3b'=(1-2a)(1-3s)$ 得可行性，且 $b'≥a'$。展开后有],[Feasibility follows from $z≤2a$, $b'≥a'$ and $1+a'-3b'=(1-2a)(1-3s)$. Expansion gives])
    $ D=s(1-p)^2 (4a^2+4a-1)^2/2+p^2 R_0. $
    #b([#tag[等间距]　若 $b=(1+a)/3$ 且 $a<1/2$，令 $b'=b-delta$，其中 $delta=(1-2a)/1000$。此时 $D=delta R_1$。],[#tag[Equal spacing]　If $b=(1+a)/3$ and $a<1/2$, take $b'=b-delta$ with $delta=(1-2a)/1000$. Then $D=delta R_1$.])
    #b([#tag[端点]　若 $a=0<b$，令 $a'=b/10$，得 $D=b R_2$。后两种改动均保持另一坐标不变。],[#tag[Endpoint]　If $a=0<b$, take $a'=b/10$, giving $D=b R_2$. Each of the last two moves leaves the other coordinate fixed.])
    #tab((1fr,1.2fr,1fr,1.7fr),[$R$],[#b([单位方形坐标],[Unit coordinates])],[#b([次数],[Degrees])],[#b([最小系数],[Least coefficient])],
    [$R_0$],[$2a,p$],[$6,3$],[$137107/6860000$],
    [$R_1$],[$2a,2p$],[$3,2$],[$1598069/432000000$],
    [$R_2$],[$3b,2p$],[$2,2$],[$7/160$])
    #b([表中列出双变量 Bernstein 系数的最小值。将每个变量的 $x^j$ 换成第 $i$ 个系数 $binom(i,j)/binom(n,j)$，其中 $n$ 为表列次数，$i<j$ 时取零。基函数非负且和为一，故 $D>0$。],[The table gives the least tensor Bernstein coefficients. In degree $n$, replace $x^j$ in slot $i$ by $binom(i,j)/binom(n,j)$, zero for $i<j$, in each variable. The basis is nonnegative and sums to one, so $D>0$.])
    #small[Lean · Diagonal, Faces, InteriorB.strict_braid]

    #pagebreak()
    #top(b([8　小概率时的严格分离],[8　Separation near zero]))
    #b([先设 $0<p≤1/5$。在第 6 节的三个顶点上，改取概率对 $(0,0),(0,1/5),(1/5,1/5)$。逐项配方得 $D^2 G_p ≥ I/2$。因此对任意 $X,C in Delta$，令 $g=nabla G_p (C)$，有],[Take $0<p≤1/5$. At the same vertices, use probability pairs $(0,0),(0,1/5),(1/5,1/5)$. Completing squares gives $D^2 G_p ≥ I/2$. For $X,C in Delta$ and $g=nabla G_p (C)$,])
    $ G_p (X) ≥ G_p (C)+g dot (X-C)+norm(X-C)^2/4 $
    $ ≥ G_p (C)-norm(g)^2. $
    #b([取 $t=(sqrt(2)-1)/2$。用一条仿射曲线作为展开中心，另一条作为外侧共端点的候选布局 $A$。],[Set $t=(sqrt(2)-1)/2$. Use one affine curve for the center and another for an outer hub trial $A$.])
    $ C=(t-0.15634p,t+0.38668p), $
    $ A=(t-0.02526p, 1-t-0.48747p, $
    $ 1-t-0.02456p, 1-t+0.30909p). $
    #b([因 $0.20710≤t≤0.20711$，两者均可行。将下式左侧展开，用 $4t^2+4t-1=0$ 消元，得到],[Both are feasible since $0.20710≤t≤0.20711$. Expand the left side and reduce by $4t^2+4t-1=0$ to obtain])
    $ G_p (C)-norm(g)^2-C_p^"out" (A)=p^2 sum_(i=0)^6 r_i binom(6,i) (5p)^i (1-5p)^(6-i). $
    #b([七个 $r_i$ 都是 $t$ 的一次或常数多项式，其逐项严格下界依次为],[Each $r_i$ is affine in $t$. Strict lower bounds in order are])
    $ (0.032,0.029,0.024,0.019,0.013,0.007,0.0003). $
    #b([因此 $B(p)-H(p)>0.0003p^3$。这一估计在接近零时仍保持严格符号。系数可由第 7 节的换基规则逐一复算。],[It follows that $B(p)-H(p)>0.0003p^3$, preserving a strict sign arbitrarily close to zero. Section 7 gives the conversion rule for recomputing all coefficients.])
    #small[Lean · Support, Start.small_rate, Start.small_dom]

    #pagebreak()
    #top(b([9　如何核验全域下界],[9　Certifying bounds over whole families]))
    #b([固定概率对后，两族的归一化成本都是位置变量的三次多项式。以下方法给出可直接检验的全域下界。],[At a fixed probability pair, both normalized costs are cubic polynomials in position. The following reductions yield verifiable lower bounds over their entire domains.])
    #sec(b([交叉弦族],[Crossing family]))
    #b([设 $P$ 为成本减比较值，$C$ 为任意中心，$D=X-C$。三角形顶点 $V_i$ 与重心坐标 $lambda_i$ 分别为],[Let $P$ be cost minus benchmark, $C$ any center and $D=X-C$. The vertices $V_i$ and weights $lambda_i$ are])
    $ (0,0),(0,1/3),(1/2,1/2), quad (1+a-3b,3(b-a),2a). $
    #b([三次式的泰勒展开精确给出],[The exact cubic Taylor identity gives])
    $ P(X)=P(C)+nabla P(C) dot D + sum_i lambda_i D^⊤ (2D^2 P(C)+D^2 P(V_i))/6 D. $
    #b([把公共的一次式分到三个权重内，再对每个二次式配方。若三个常数余项都正，则 $P>0$。],[Distribute the affine part among the three weights and complete squares in each quadratic. Positive constant remainders imply $P>0$.])
    #sec(b([外侧共端点族],[Outer hubs]))
    #b([写 $F(l,r)=T(l)-T(r)+K(r-l)$，其中 $T(x)=x^2-2x^3/3$，$K(x)=x^2/2-x^3/4$。用 $T(x)+T(1-x)=1/3$，把所有三次项写成 $-w t^3$，$w≥0$，变量为 $a,1-x,1-y,1-z$ 或点间距离。],[Write $F(l,r)=T(l)-T(r)+K(r-l)$, where $T(x)=x^2-2x^3/3$ and $K(x)=x^2/2-x^3/4$. Use $T(x)+T(1-x)=1/3$ to express cubic terms as $-w t^3$, $w≥0$, in $a,1-x,1-y,1-z$ or gaps.])
    #b([在 $x≤1/2$ 和 $x≥1/2$ 两域分别取 $t$ 的上界 $M$。对每项减去 $w(M-t)(t-t_0)^2$，三次项消失。剩余二次式逐变量配方即可。],[Split at $x=1/2$ and bound each $t$ above by $M$ on its side. Subtract $w(M-t)(t-t_0)^2$ per term. The cubic terms cancel, leaving a quadratic to complete one variable at a time.])
    #small[#b([各中心、分域上界和余项的有理数计算见],[Rational centers, domain bounds and remainders are specified in]) #raw("checks/certify.py").]

    #pagebreak()
    #top(b([10　区间比较与交点存在性],[10　Bracketing the switch]))
    #b([取 $N=0.27$，$R=0.38$。下列常数按第 2、5 节中的坐标次序给出。],[Take $N=0.27$ and $R=0.38$. Use the coordinate orders in Sections 2 and 5.])
    $ H_0=10^(-11)(20097487143,68466824089, $
    $ 78652335620,85856097976), $
    $ B_0=10^(-11)(17307301117,29280389301), $
    $ B_1=(0.1645,0.3197). $
    #b([对每行的比较差，检查左右端点和混合项，使用第 6 节的恒等式。每行比较的都是归一化成本。],[For each row check both endpoints and the mixed term using Section 6. All comparisons use normalized costs.])
    #tab((1fr,1.5fr,1.7fr),[#b([区间],[Interval])],[#b([严格较优],[Strict winner])],[#b([被比较对象],[Opponents])],
      [$[1/5,L]$],[$H_0$],[#b([全体交叉弦族],[All of $Delta$])],
      [$[U,N]$],[$B_0$],[#b([全部外侧共端点],[All outer hubs])],
      [$[N,R]$],[$B_1$],[#b([全部外侧共端点],[All outer hubs])])
    #b([前两行的三个证书分别为 End、Mix、Edge Braid 和 Edge、Mix、End Hub。第三行左端由 $B_1(N)≤B_0(N)$ 得出，混合项用 FarHub，右端用第十三篇的 $-0.30295$ 下界。],[The first two rows use End, Mix, Edge Braid and Edge, Mix, End Hub respectively. For row three use $B_1(N)≤B_0(N)$, FarHub for the mixed term and the bound $-0.30295$ from Paper XIII at $R$.])
    #b([第十三篇还证明，$0<p<R$ 时每个内侧共端点都输给等间距布局 $a=3/20$。当 $R≤p<1$，该篇给出击败全部共端点的等间距布局。故 $p≤L$ 的正概率上 $H<B$，而 $U≤p<1$ 时 $B<H$。由连续性，$(L,U)$ 中至少有一处相等。],[Paper XIII also shows that every inner hub loses to the equally spaced trial $a=3/20$ for $0<p<R$. On $R≤p<1$ it supplies equally spaced trials beating every hub. Thus $H<B$ on $(0,L]$ and $B<H$ on $[U,1)$. Continuity gives a tie in $(L,U)$.])
    #small[Lean · Intervals, Families.closed_race, Switch.exists_tie]

    #pagebreak()
    #top(b([11　排除反向交叉],[11　Ruling out a reverse crossing]))
    #b([设 $I=[L,U]$。用同一条仿射函数比较所有可能获胜的固定布局。定义],[Set $I=[L,U]$. Compare all potentially winning fixed layouts against one affine function. Define])
    $ f(p)=-0.34003956+0.265(p-0.22227627), $
    $ j=0.22218, quad k=0.22238, quad mu=1/5000000. $
    #b([直接代入得 $H_0,B_0$ 的归一化成本在 $I$ 上均不超过 $f$。用第 9 节的方法，任一外侧共端点成本 $A$ 和交叉弦成本 $G$ 都满足],[Substitution bounds both normalized trial costs by $f$ throughout $I$. Section 9 gives, for every fixed outer hub cost $A$ and crossing cost $G$,])
    $ A(k)>f(k)+mu, quad G(j)>f(j)+mu. $
    #b([反设 $p<q$ 在 $I$ 中，$B(p)≤H(p)$ 而 $H(q)≤B(q)$。取前者的交叉弦最优解及后者的共端点最优解，后者必为外侧。故 $G(p)≤f(p)$ 且 $A(q)≤f(q)$。],[Suppose $p<q$ in $I$ with $B(p)≤H(p)$ and $H(q)≤B(q)$. Choose a crossing minimizer at $p$ and a hub minimizer at $q$, necessarily outer. Then $G(p)≤f(p)$ and $A(q)≤f(q)$.])
    #b([两者的二次项系数均至多为一。外侧为 $F_(a z)-F_(x z)$，交叉弦为 $S-T+V$，每一状态相对基准的变化量都在 $[-1/3,0]$ 中。对 $D=A-f$，记该系数为 $c$。割线恒等式给出],[The quadratic coefficients $F_(a z)-F_(x z)$ and $S-T+V$ are at most one, since each state changes cost by a value in $[-1/3,0]$. For $D=A-f$ with leading coefficient $c$, the secant identity gives])
    $ (D(q)-D(p))/(q-p)=(D(k)-D(q))/(k-q)-c(k-p)>0, $
    #b([因为 $(k-p)(k-q)<mu$。对 $G-f$ 从左侧 $j$ 同理，利用 $(p-j)(q-j)<mu$ 得负斜率。因此],[since $(k-p)(k-q)<mu$. The analogous comparison from $j$ gives a negative slope for $G-f$, using $(p-j)(q-j)<mu$. Hence])
    $ G(q)-f(q)<G(p)-f(p)≤D(p)<D(q)≤G(q)-f(q). $
    #b([矛盾。结合上一节与第 8 节即得定理 1。],[This contradiction proves Theorem 1 together with Sections 8 and 10.])
    #small[Lean · Barriers, MarkHub, MarkBraid, Fence, Switch.no_reverse, Threshold]

    #pagebreak()
    #top(b([12　有限路径上的四分之一概率],[12　Finite paths at probability one quarter]))
    #b([#tag[定理 3]　在 $p=1/4$ 时，若有限路径的顶点数 $n≥176250$，则没有全局最优的三条捷径共用一个顶点。],[#tag[Theorem 3]　At $p=1/4$, no optimal triple on a finite path with $n≥176250$ vertices has a common vertex.])
    #b([有限模型要求三条捷径互异，每条连接不相邻的顶点，开通后通行计一步。原路径每条边也计一步。两端点独立均匀抽取，包含相等情形。将期望步数除以 $n$。],[In the finite model the three shortcuts are distinct nonedges. Traversing an open shortcut or an original edge costs one step. Sample two vertices independently and uniformly, allowing equality. Normalize expected steps by $n$.])
    #sec(b([一个有余量的比较],[A comparison with slack]))
    #b([取 $B_2=(0.169827,0.302852)$。用第 9 节的外侧证书，可知其归一化成本比任一外侧共端点低超过 $1/3750$。内侧情形先与 $a=3/20$ 的等间距布局比较，再直接代入即可。乘回 $1/4$，得],[Take $B_2=(0.169827,0.302852)$. The outer certificate of Section 9 gives a normalized advantage greater than $1/3750$ against every outer hub. For inner hubs first compare with the equally spaced trial $a=3/20$, then substitute. Multiplying by $1/4$ gives])
    $ E_(1/4)(B_2)+1/15000 < H(1/4). $
    #b([设 $v$ 是误差至多 $epsilon$ 的有限布局，$u$ 为把顶点 $i$ 映到 $i/n$ 后的连续布局。沿用本系列的取整与求积界，取 $k=3,r=2$，得到],[For an $epsilon$-optimal finite plan $v$, draw vertex $i$ at $i/n$ to obtain $u$. Apply the series' rounding and quadrature bound with $k=3,r=2$ to get])
    $ E_(1/4)(u) ≤ E_(1/4)(B_2)+47/(4n)+epsilon. $
    #b([若 $47/(4n)+epsilon≤1/15000$，则 $u$ 无公共点，故 $v$ 也没有。令 $epsilon=0$ 即得定理。该顶点数是充分界。],[When $47/(4n)+epsilon≤1/15000$, $u$ cannot have a hub, so neither can $v$. Setting $epsilon=0$ proves the theorem. The vertex threshold is sufficient.])
    #small[Lean · Optimum.near_bound, QuarterHub, Quarter.finite_quarter_exact]

    #pagebreak()
    #top(b([13　全局最优性还差什么],[13　What remains for global optimality]))
    #b([令 $M(p)$ 为全部三条捷径布局的最小期望距离。第十三篇证明，在开区间 $(0,1)$ 内，允许全局共端点最优解的概率集合存在最大元 $rho$。结合定理 1 得],[Let $M(p)$ be the minimum over all triples. Paper XIII proves that the set of probabilities in $(0,1)$ admitting a globally optimal hub has a largest element $rho$. With Theorem 1,])
    #boxnote[$ 5 times 10^(-8) ≤ rho ≤ theta < 0.222276269518. $]
    #v(7pt)
    #b([集合在 $rho$ 左侧是否有空隙仍未确定。一个可检验的问题是 $rho=theta$ 是否成立。由于 $H(theta)=B(theta)$，这一问题等价于验证单点等式],[We have not ruled out gaps below $rho$. A testable question is whether $rho=theta$. Since $H(theta)=B(theta)$, this is equivalent to the single equality])
    $ M(theta)=B(theta). $
    #b([若等式成立，最优布局中既有共端点解，也有四点交叉弦解。后者由定理 2 有四个互异内点，第一条和第三条弦没有公共端点，因此两解确实不同。],[If equality holds, a hub and a crossing layout are both optimal. By Theorem 2 the latter has four distinct interior sites. Its first and third chords are disjoint in their endpoints, so these optima are genuinely different.])
    #sec(b([另一种可能],[The other possibility]))
    #b([若在 $theta$ 处找到成本严格更低的布局，则由连续性，在交点附近有整段区间两族都非全局最优，且 $rho<theta$。尤其要检查打破反射对称性的布局、间距关系相反的布局，以及具有五个或六个端点的布局。],[A strictly better layout at $theta$ would, by continuity, exclude both families throughout a neighborhood and imply $rho<theta$. Asymmetric layouts, reversed gap inequalities and layouts with five or six distinct sites all deserve attention.])
    #boxnote[#b([因此，要缩小下一步的搜索范围，可以固定这个交点，只比较同一概率下各类布局的最小成本。若要证明整个左侧区间都由共端点胜出，则仍需额外论证。],[This reduces the question about the last hub to one parameter value. Establishing hub optimality throughout the interval to its left would still require a separate argument.])]
    #v(7pt)
    #small[#b([本节的条件结论不蕴含两族已穷尽全部布局。Lean 中的相关声明为],[The conditional result does not classify all layouts. Relevant Lean declarations are]) #raw("last_bound") #b([和],[and]) #raw("coexistence").]

    #pagebreak()
    #top(b([14　有理数证书的复算],[14　Reconstructing the rational certificates]))
    #b([下面列出第 9 节的中心。外侧布局的分域中，按 $(a,x,y,z)$ 顺序采用下列坐标盒，随后对变量逐次配方。],[Below are the centers for Section 9. In the two outer domains use these coordinate boxes in $(a,x,y,z)$ order, then eliminate variables successively.])
    $ [0,1/2]^2 times [0,1]^2, quad [0,1] times [1/2,1]^3. $
    #b([表中的整数坐标均除以 $10^6$。第 11 节的两项使用比较值 $f+mu$，第 12 节使用 $G_(1/4)(B_2)+1/3750$。],[Divide integer tuples by $10^6$. Section 11 uses the benchmark $f+mu$ and Section 12 uses $G_(1/4)(B_2)+1/3750$.])
    #tab((1fr,1.1fr,3.5fr),[#b([族],[Family])],[#b([概率对],[Pair])],[#b([展开中心],[Center])],
      [$H$],[$U,U$],[$H_0$],
      [$H$],[$U,N$],[199692, 673017, 784708, 862313],
      [$H$],[$N,N$],[198333, 661692, 782683, 865600],
      [$H$],[$N,R$],[194614, 634429, 776888, 872145],
      [$H$],[$k,k$],[200970, 684618, 786516, 858578],
      [$H$],[$1/4,1/4$],[199495, 671316, 784413, 862836],
      [$B$],[$L,L$],[$B_0$],
      [$B$],[$1/5,L$],[174432, 288675],
      [$B$],[$1/5,1/5$],[175839, 284443],
      [$B$],[$j,j$],[173085, 292768])
    #b([例如在 $(L,L)$，第 9 节三个二次式的常数余项均大于 $10^(-16)$。如此小的裕度要求保留精确分数。两种布局在 $L$ 处的期望距离若只显示十四位小数，都会显示为 $0.25775060772246$。],[For $(L,L)$ the three constant remainders in Section 9 all exceed $10^(-16)$. The small margin calls for exact fractions. At $L$ both trial distances round to $0.25775060772246$ at fourteen decimal places.])
    #small[#raw("checks/certify.py") · #raw("checks/audit.txt")]

    #pagebreak()
    #top(b([15　证明与复现说明],[15　Proofs and reproduction]))
    #b([本工作稿附全部 Lean 依赖源码与构建记录。定理位于命名空间 #raw("LimitPath") 中。按主题可从下列文件进入。],[The accompanying project includes all local Lean dependencies and a build log. The theorems are in namespace #raw("LimitPath"). Start with these files.])
    #tab((1.1fr,1.9fr),[#b([文件],[File])],[#b([核心声明],[Selected declarations])],
      [WideFormula],[formula],
      [Start],[small_rate],
      [Threshold],[single_switch, unique_tie, last_bound],
      [InteriorB],[unique_braid, strict_braid, unequal],
      [Quarter],[quarter_gap, finite_quarter_exact],
      [BraidMain],[coexistence, before_switch])
    #b([在项目目录内，使用 Lean 和 Mathlib 4.19.0。构建程序拒绝占位证明、警告和超出标准三项的公理报告。独立复算程序使用有理数多边形裁剪，逐个开通状态积分。],[Use Lean and Mathlib 4.19.0 in the project directory. The checker rejects proof placeholders, warnings and reported axioms beyond the three standard ones. The separate audit integrates each open state by rational polygon clipping.])
    #small[
      #raw("lake exe cache get") \
      #raw("lake env python3 verify.py --jobs 2") \
      #raw("python3 -B checks/audit.py")
    ]
    #sec(b([本系列中使用的结果],[Earlier results used here]))
    #small[
      1. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/c7f12f6a18ba94947a8ceef8d4e687f68c43258f/continuum")[Z. Zhang. Continuum limits and re-entry of optimal shortcut layouts on paths. IX (2026). ↗]
      2. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/7c5aa6ed7a5fa47e31146ab959f0c3e96dcd048f/joint")[Z. Zhang. Exact endpoint sharing and second-order asymptotics for three stochastic shortcuts. XII (2026). ↗]
      3. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/93bf66cd31b1ed6ab9ccc42098a07bca4c80ca73/hubgap")[Z. Zhang. When do three stochastic shortcuts lose their common endpoint? XIII (2026). ↗]
    ]
    #v(6pt)
    #boxnote[#small[#b([Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、复算、制图和双语写作。本文是未经同行评审的研究工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, computation, diagrams and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.])]]
  ]

}
