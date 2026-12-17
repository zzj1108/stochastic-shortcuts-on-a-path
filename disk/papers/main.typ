#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三条随机捷径共端点最优布局的解析展开与稳定性],[Analytic expansion and stability of optimal hubs for three stochastic shortcuts])
  set document(title:if zh {"三条随机捷径共端点最优布局的解析展开与稳定性"} else {"Analytic expansion and stability of optimal hubs for three stochastic shortcuts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  随机图优化  ·  第 29 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION     ·     PAPER 29]),sz:10pt)
  #v(11pt)
  #block(width:100%,{set par(justify:false,leading:.36em); sans(title,sz:b(21.6pt,21.8pt),color:deep)})
  #v(4pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))

  #sub([摘要],[Abstract])
  #b([在单位区间上预置三条免费捷径，各自独立地以概率 $p$ 开通。要求三条捷径共享一个端点时，我们确定了 $0<p<=1/8$ 内平均最短距离的唯一最优布局，唯一性按整体镜像和边的重编号计算。],[Place three free shortcuts on the unit interval, each opening independently with probability $p$. Among layouts with a shared endpoint, we identify the unique minimizer of mean distance for $0<p<=1/8$, up to reflection and relabelling.])
  #boxy([
    #b([设 $w$ 是最优布局的四个有序坐标。从显式初值出发，第 $n$ 次迭代满足],[For the four ordered coordinates $w$ of the optimal hub, the iteration from an explicit initial point satisfies])
    $ norm(w_n-w)_infinity <= 4p^2 ((31p)/4)^n. $
    #b([归一化的端点函数在复圆盘 $|p|<251/2000$ 内全纯。它的幂级数绝对收敛，并有可计算的截断误差界。],[The normalized endpoint function is holomorphic on the complex disk $|p|<251/2000$. Its power series converges absolutely with a computable truncation bound.])
  ])
  #b([证明分两步。首先对四个坐标分别构造多项式上界，验证收缩性。随后将三次目标函数的精确余项化为三角形上的仿射比较，得到全域二次损失下界。两个叶间距在整个实区间内保持严格次序。],[We first certify a contraction by bounding each of four polynomial components separately. We then reduce the exact remainder of the cubic cost to affine comparisons on a triangle, giving a quadratic growth estimate over the full ordered domain. The two leaf gaps remain strictly ordered throughout the real interval.])
  #sub([不限制布局时],[Unrestricted layouts])
  #b([结合本系列第 XIII 篇，算法对 $0<p<=5 times 10^(-8)$ 的任意全局最优解均有效。在此范围之外，本文的最优性结论限于共端点布局。],[Combined with Paper XIII, the algorithm recovers every unrestricted global minimizer for $0<p<=5 times 10^(-8)$. Beyond that range our optimality claim is confined to the hub family.])

  #pagebreak()
  #top([01],[问题与结论],[Problem and results])
  #b([三条带标号的无向边由六个端点确定，允许重边与端点重合。在每种开通状态下，沿区间步行的代价等于距离，开通的边可免费通行。令 $E_p$ 是两个独立均匀点间的最短距离对两点及开通状态的期望。],[Six endpoints specify three labelled undirected edges. Repeated edges and coincident endpoints are allowed. In each state, walking costs length and open edges are free. Let $E_p$ denote shortest distance averaged over two independent uniform points and all opening states.])

  #b([共端点布局的三条边都含某点。经镜像与重编号，可分为外侧型 $(a,x),(a,y),(a,z)$ 和内侧型 $(a,x),(x,y),(x,z)$，其中 $0<=a<=x<=y<=z<=1$。边界允许同时具有两种表示。],[In a hub layout all edges share a point. After reflection and relabelling there are two forms, outer $(a,x),(a,y),(a,z)$ and inner $(a,x),(x,y),(x,z)$, where $0<=a<=x<=y<=z<=1$. Boundary layouts may admit both descriptions.])
  #sub([定理 A　最优布局与间距],[Theorem A. Optimum and spacing])
  #b([对每个 $0<p<=1/8$，共端点最优解必为同一个外侧型布局的镜像或重编号。其代表 $w=(a,x,y,z)$ 满足],[For every $0<p<=1/8$ the minimizing hubs are the orbit of one outer layout $w=(a,x,y,z)$ under reflection and relabelling. Its representative satisfies])
  $ 0<a<x<y<z<1, quad 0<z-y<y-x<x-a. $
  #b([从六个端点中选四个，取其最小相邻间距，再对选择取最大值，所得的 $rho$ 恰为 $z-y$。因为共端点出现三次，要取得正间距只能每个位置选一次。],[Select four of the six endpoints and maximize the smallest adjacent gap. The resulting spacing $rho$ equals $z-y$. The hub occurs three times, so a positive gap requires selecting each distinct site once.])
  #sub([定理 B　全域稳定性],[Theorem B. Global growth in the hub family])
  #b([任意外侧竞争布局 $w'=(b,l,m,n)$ 记 $Delta=w'-w$。则],[For any ordered outer competitor $w'=(b,l,m,n)$ put $Delta=w'-w$. Then])
  $ E_(p) (w')-E_(p) (w) >= p/40 (3Delta_a^2+Delta_x^2+Delta_y^2+Delta_z^2). $
  #b([任意内侧布局的期望代价严格大于 $E_(p) (w)+p/250$。因此若共端点布局的损失不超过 $epsilon<=p/250$，它有外侧表示，且 $norm(Delta)_infinity<=sqrt((40epsilon)/p)$。],[Every inner layout has cost strictly above $E_(p) (w)+p/250$. Hence a hub with excess at most $epsilon<=p/250$ has an outer representation with $norm(Delta)_infinity<=sqrt((40epsilon)/p)$.])

  #pagebreak()
  #top([02],[有序目标与定常方程],[Ordered cost and stationarity])
  #b([令 $q=1-p$，定义],[Put $q=1-p$ and define])
  $ T(s)=s^2-(2s^3)/3, quad G(s)=s^2/2-s^3/4, $
  $ F(l,r)=T(l)+G(r-l)+T(1-r)-1/3. $
  #b([将开通边的所有端点缩为一点。若两点均经该点，长度为 $s$ 的尾段和环段分别贡献 $s^2,s^2/2$。条件于两点同段，直接通行使平均距离从 $s$ 降至 $s/3$，或从 $s/2$ 降至 $s/4$。同段概率为 $s^2$，故修正后分别得到 $T,G$。],[Identify all sites incident with open edges. Routing via that point contributes $s^2$ for a tail of length $s$ and $s^2/2$ for a loop. Given that both samples lie in the same piece, direct travel reduces the mean from $s$ to $s/3$ or from $s/2$ to $s/4$, respectively. Weighting these corrections by the same-piece probability $s^2$ gives $T,G$.])

  #b([因 $T(s)+T(1-s)=1/3$，依序在相邻开通位置间加总 $F$ 即为相对基准 $1/3$ 的代价变化。用相邻事件的概率加权，得到 $E_p=1/3+p J_p$。外侧、内侧两式分别为],[As $T(s)+T(1-s)=1/3$, summing $F$ over consecutive open sites gives the change from the baseline $1/3$. Weighting by the probabilities of these adjacencies yields $E_p=1/3+p J_p$. The outer and inner expressions are])
  $ J_p=F(a,x)+q F(a,y)+q^2 F(a,z) $
  $ +p(F(x,y)+q F(x,z)+F(y,z)), $
  $ J_p^"in"=F(a,x)+F(x,y)+q F(x,z)+p F(y,z). $
  #b([用 $t(s)=2s(1-s)$ 和 $D(s)=s-3s^2/4$ 记 $F$ 的左右偏导],[With $t(s)=2s(1-s)$ and $D(s)=s-3s^2/4$, the two partials of $F$ are])
  $ L(l,r)=t(l)-D(r-l), quad R(l,r)=D(r-l)-t(r). $
  #b([设 $g=nabla J_p$。第 6 节将使用下面三个分量。],[Write $g=nabla J_p$. Section 6 uses the three components below.])
  $ g_x=R(a,x)+p L(x,y)+p q L(x,z), $
  $ g_y=q R(a,y)+p R(x,y)+p L(y,z), $
  $ g_z=q^2 R(a,z)+p q R(x,z)+p R(y,z). $


  #pagebreak()
  #top([03],[归一化与算法],[Normalization and algorithm])
  #b([沿用第 XXVIII 篇的初始化和矩阵。令],[Use the initialization and matrix from Paper XXVIII. Set])
  $ tau=2-sqrt(2), quad A=(1-tau)/2, quad B=(1+tau)/2, $
  $ V=(11sqrt(2)-12)/7, quad d=1+tau/2, quad m=1-3tau/2, $
  $ b(p)=(A,B-V p,B,B+V p), quad H=mat(3d,-m,-m,-m;-m,d,0,0;-m,0,d,0;-m,0,0,d). $
  #b([将外侧目标按多项式延拓到所有坐标。$H$ 是在 $(0,b(0))$ 处的海森矩阵，其行列式 $3d^2(d^2-m^2)>0$。定义],[Extend the outer objective polynomially to all coordinates. Its Hessian at $(0,b(0))$ is $H$ with determinant $3d^2(d^2-m^2)>0$. Define])
  $ P(p,u)=u-H^(-1) (g(p,b(p)+p^2 u))/p^2. $
  #b([这一定义可多项式延拓到 $p=0$。常数项 $g(0,b(0))=0$，而梯度的一次项为 $H b'(0)+(0,1-tau^2,0,tau^2-1)=0$，因为 $d V=1-tau^2$。这里 $g(p,w)=nabla J_(p) (w)$。],[This extends polynomially to $p=0$. The constant term $g(0,b(0))$ vanishes, and the linear coefficient of the gradient is $H b'(0)+(0,1-tau^2,0,tau^2-1)=0$ since $d V=1-tau^2$. Here $g(p,w)=nabla J_(p) (w)$.])
  #sub([定理 C　显式误差界],[Theorem C. Explicit error bound])
  #b([从 $u_0=0$ 开始，令 $u_(n+1)=P(p,u_n)$，$w_n=b(p)+p^2 u_n$。等价地，直接对实际端点作迭代],[Start with $u_0=0$ and set $u_(n+1)=P(p,u_n)$ and $w_n=b(p)+p^2 u_n$. Equivalently, iterate directly in the physical coordinates,])
  #boxy([
    $ w_0=b(p), quad w_(n+1)=w_n-H^(-1) g(p,w_n). $
  ])
  #b([对 $0<p<=1/8$，$w_n$ 收敛至定理 A 的最优代表，误差满足摘要中的界。用 $w_n$ 末两个坐标之差估计 $rho$ 时，误差上界为端点误差界的两倍。中间迭代点无需事先满足有序约束。],[For $0<p<=1/8$ the iterates converge to the optimizer of Theorem A with the bound in the abstract. Using the difference of the last two coordinates to estimate $rho$ costs at most twice the endpoint error bound. No ordering assumption is needed on the intermediate iterates.])

  #pagebreak()
  #top([04],[复圆盘上的收缩证书],[Contraction on a complex disk])
  #b([取 $R_0=251/2000$。在 $|p|<=R_0$ 上，将多项式 $P$ 复化，取闭集 $cal(B)$，其四个坐标的模依次至多为 $r=(1,2,1,4)$。用最大范数。写],[Set $R_0=251/2000$. Complexify $P$ on $|p|<=R_0$. Let $cal(B)$ be the closed box with coordinate moduli at most $r=(1,2,1,4)$ and use the max norm. Write])
  $ P_(i) (p,u)=C_i+p Q_(i) (p,u), quad Q_i=sum_(j=1)^4 p^(j-1) P_(i j)(u). $
  #b([每个 $P_(i j)$ 至多二次。单项式 $c u^alpha$ 对函数值和利普希茨常数分别贡献下列上界，第二式由逐个替换乘积中的因子得到。],[Each $P_(i j)$ has degree at most two. A monomial $c u^alpha$ contributes the following bounds for magnitude and Lipschitz constant. The second follows by replacing one factor at a time.])
  $ M=|c|product_i r_i^(alpha_i), quad L=M sum_i alpha_i/r_i. $
  #b([合并同类项后，每个系数的绝对值向上取至 $10^(-5)$，再加 $10^(-5)$。按行、按次求和再向上舍入至 $10^(-3)$。下表每格依次列出 $1000 M$ 和 $1000 L$ 的上界。],[Collect like terms. Round each coefficient magnitude upward to a multiple of $10^(-5)$ and add $10^(-5)$. Sum within each row and degree and round upward to a multiple of $10^(-3)$. Entries bound $1000 M$ and $1000 L$, respectively.])
  #tab((.45fr,1fr,1.15fr,1.15fr,1.15fr),[$i$],[$j=1$],[$j=2$],[$j=3$],[$j=4$],
    [$a$],[2865, 1573],[10802, 9964],[11484, 10383],[4782, 4065],
    [$x$],[7255, 3479],[18962, 13222],[34539, 25875],[22349, 15586],
    [$y$],[5148, 2094],[8080, 8502],[21221, 21969],[449, 382],
    [$z$],[13733, 4626],[32601, 20253],[33083, 32801],[17007, 16293])
  #b([用 $R_0^(j-1)$ 加权，得 $Q_i$ 的模分别至多为 $9/2,41/4,13/2,37/2$，四个利普希茨常数均小于 $31/4$。常数项满足 $1000 |C_i|<=(175,247,17,1604)_i$。相加可知 $P$ 将 $cal(B)$ 映入自身，且],[Weighting by $R_0^(j-1)$ bounds the four magnitudes of $Q_i$ by $9/2,41/4,13/2,37/2$. Each Lipschitz constant is below $31/4$. The constants satisfy $1000 |C_i|<=(175,247,17,1604)_i$. Thus $P$ preserves $cal(B)$ and])
  $ norm(P(p,u)-P(p,v)) <= (31|p|)/4 norm(u-v) <= 7781/8000 norm(u-v). $
  #note(b([表内数值均由 Lean 以有理数验证，使用 $1.41421356<sqrt(2)<1.41421357$。第 3 节定义唯一确定这一表的全部输入。],[Lean verifies the rational bounds using $1.41421356<sqrt(2)<1.41421357$. Section 3 determines every input to the table.]))

  #pagebreak()
  #top([05],[解析性与截断误差],[Analyticity and truncation])
  #b([由收缩映射原理，对于每个 $|p|<=R_0$ 存在唯一的盒内不动点 $U(p)$。由于 $norm(U)<=4$，以零为初值的误差界是],[By contraction, there is a unique fixed point $U(p)$ in the box for every $|p|<=R_0$. Since $norm(U)<=4$, starting at zero gives])
  $ norm(u_n-U)<=4((31|p|)/4)^n <=4(7781/8000)^n. $
  #b([乘回 $p^2$ 即为定理 C 的端点误差界。每个迭代函数都是整函数，一致极限在闭圆盘上连续、在开圆盘内全纯。对实数 $p$，迭代保持实数，极限也为实数。],[Multiplication by $p^2$ gives the coordinate estimate in Theorem C. Each iterate is entire. Uniform convergence gives continuity on the closed disk and holomorphy in its interior. Real inputs have real iterates and hence real limits.])
  #sub([定理 D　幂级数收敛],[Theorem D. Power-series convergence])
  #b([沿半径 $R_0$ 的圆周用柯西积分公式，得],[Cauchy’s formula on the circle of radius $R_0$ gives])
  $ U(p)=sum_(j=0)^infinity c_j p^j quad (|p|<R_0), quad norm(c_j)<=4 dot R_0^(-j). $
  #b([逐项用几何级数控制，即得绝对收敛。记 $S_k=b(p)+p^2 sum_(j=0)^(k-1) c_j p^j$。对 $0<p<=1/8$，],[Geometric comparison proves absolute convergence. Write $S_k=b(p)+p^2 sum_(j=0)^(k-1) c_j p^j$. For $0<p<=1/8$,])
  #boxy([
    $ norm(w-S_k) <= (4p^2(p/R_0)^k)/(1-p/R_0). $
  ])
  #b([由 $P=C+p Q$，两次输入若在 $p^k$ 模意义下相同，则输出模 $p^(k+1)$ 相同。故 $u_k$ 的前 $k$ 个系数就是 $U$ 的前 $k$ 个系数。由于 $1/8<R_0$，实区间右端点也在此截断界的适用范围内。],[Since $P=C+p Q$, agreement modulo $p^k$ implies agreement of the outputs modulo $p^(k+1)$. Thus $u_k$ supplies the first $k$ coefficients of $U$. Since $1/8<R_0$, this truncation bound includes the right endpoint of the real interval.])
  #sub([后验误差],[A posteriori estimate])
  #b([任取盒内实向量 $v$。由三角不等式与收缩性，将误差项移至左侧得],[For real $v$ in the box, the triangle inequality and contraction give, after rearrangement,])
  $ norm(v-U(p))<=(norm(v-P(p,v)))/(1-31p/4) quad (0<=p<=1/8). $


  #pagebreak()
  #top([06],[驻点确实严格有序],[The stationary point is ordered])
  #b([本节至第 10 节设 $0<p<=1/8$。令 $w=b(p)+p^2 U(p)$。不动点方程与第 3 节给出 $g(p,w)=0$。要将此驻点用于原目标，还须检查严格次序。],[Throughout Sections 6–10 take $0<p<=1/8$. Set $w=b(p)+p^2 U(p)$. The fixed-point equation in Section 3 gives $g(p,w)=0$. To apply this stationary point to the actual cost, we must check the order of its coordinates.])
  #sub([粗定位],[Coordinate bounds])
  #b([由 $0.207<A<0.208$，$0.792<B<0.793$，$0.50<V<0.51$ 及第 4 节闭集的界，得到],[Using $0.207<A<0.208$, $0.792<B<0.793$, $0.50<V<0.51$ and the box in Section 4 gives])
  $ 0.19<=a<=0.225, quad 0.69<=x<y, $
  $ 0.77<=y<=0.81, quad 0.79<=z<=0.93. $
  #b([其中 $y-x>=V p-3p^2>0$，$z>=B+V p-4p^2>B$。这些界还没有排除 $z<=y$。],[Indeed $y-x>=V p-3p^2>0$ and $z>=B+V p-4p^2>B$. These bounds still allow the possibility $z<=y$.])
  #sub([排除逆序],[Excluding reversal])
  #b([设 $M(h,u,v)=-1+5(u+v)/4+3h/2$。用第 2 节的偏导得],[Set $M(h,u,v)=-1+5(u+v)/4+3h/2$. The partial derivatives in Section 2 give])
  $ R(h,v)-R(h,u)=(v-u)M(h,u,v). $
  #b([若 $z<=y$，则 $R(a,z)<=R(a,y)$ 且 $R(x,z)<=R(x,y)$，因为相应的 $M$ 为正。同时 $L(y,z)>0$ 且 $R(y,z)<0$。于是],[If $z<=y$ then $R(a,z)<=R(a,y)$ and $R(x,z)<=R(x,y)$ since the corresponding $M$ are positive. Moreover $L(y,z)>0$ and $R(y,z)<0$. Hence])
  $ g_z-q g_y=q^2(R(a,z)-R(a,y)) $
  $ +p q(R(x,z)-R(x,y))+p(R(y,z)-q L(y,z))<0, $
  #b([与驻点条件矛盾。故 $0<a<x<y<z<1$。再由粗定位，$y-x<=0.12<0.465<=x-a$。],[contradicting stationarity. Thus $0<a<x<y<z<1$. The coordinate bounds also give $y-x<=0.12<0.465<=x-a$.])

  #pagebreak()
  #top([07],[两个叶间距的严格比较],[Strict comparison of the leaf gaps])
  #b([记 $l=y-x$ 和 $r=z-y$。二者在 $p=0$ 附近具有相同的一阶项。以下不用渐近展开，直接考虑三个驻点方程的加权和],[Put $l=y-x$ and $r=z-y$. Their first-order terms at zero coincide. For a comparison over the whole interval, consider the weighted sum of three stationary equations])
  $ W=q g_x-(1+q^2)g_y+q g_z. $
  #b([令 $K$ 为],[Define])
  $ K=(3q(x-a))/2+2q(x+y-1)+4(x+z-1)-M(a,x,y)-q. $
  #b([用第 6 节的界和 $7/8<=q<1$ 即知 $K>0$。例如前三项分别至少为 $0.61,0.805,1.92$，而 $M(a,x,y)+q<=2.3625$。],[The bounds in Section 6 and $7/8<=q<1$ give $K>0$. For example, the first three terms are at least $0.61,0.805,1.92$, respectively, while $M(a,x,y)+q<=2.3625$.])
  #sub([关键恒等式],[Weighted identity])
  #b([将第 2 节的三个分量代入 $W$，用 $D(r)-D(l)=(r-l)(1-3(r+l)/4)$ 与 $D(r)-D(r+l)=-l+3l(l+2r)/4$ 整理得],[Substitute the three components of Section 2 into $W$. Use $D(r)-D(l)=(r-l)(1-3(r+l)/4)$ and $D(r)-D(r+l)=-l+3l(l+2r)/4$ to collect terms. This gives])
  #boxy([
    $ W &=p q K l + q^2 M(a,y,z)(r-l) \
       &quad +(5q^2)/4(l+r)l+p(1+q)(1-3(l+r)/4)(r-l) \
       &quad +(3p q^2)/4(l+2r)l \
       &quad +p q ((3q(x-a))/2+2(x+z-1))(r-l). $
  ])
  #b([若 $r>=l$，由 $l>0$、$l+r=z-x<1$、$x+z>1$ 和 $M(a,y,z)>0$，右边各项非负，第一项严格为正。这与 $W=0$ 矛盾。],[If $r>=l$, then $l>0$, $l+r=z-x<1$, $x+z>1$ and $M(a,y,z)>0$ make every term nonnegative and the first strictly positive. This contradicts $W=0$.])
  $ 0<r<l<x-a. $
  #note(b([这一步直接确定严格间距检验的控制项，排除了在本区间内两段间距相等或交换次序的可能。],[This determines the active gap in the strict spacing test throughout the interval, excluding both ties and reversals.]))


  #pagebreak()
  #top([08],[三次目标的精确余项],[Exact remainder of the cubic cost])
  #b([为把驻点与所有外侧竞争者比较，设 $w'=(b,l,m,n)$，其中 $0<=b<=l<=m<=n<=1$。本节的 $l,m,n$ 表示竞争坐标。定义],[To compare with every outer competitor take $w'=(b,l,m,n)$ with $0<=b<=l<=m<=n<=1$. Here $l,m,n$ denote competing coordinates. Define])
  $ B_(s,t)(a,x;b,l)=A_0 h^2+B_0 k^2+C_(0) (k-h)^2, $
  $ h=b-a, quad k=l-x, $
  $ A_0=s (3-4a-2b)/3, quad B_0=t (4x+2l-3)/3, $
  $ C_0=s (2-2(x-a)-(l-b))/4, $
  $ D_(0) (x,y;l,m)=(2-2(y-x)-(m-l))/4 ((m-y)-(l-x))^2. $
  #b([注意 $s,t$ 是两个权重。对第 2 节目标中的 $T,G$ 分别作精确三次展开，扣掉一阶项后得],[Here $s,t$ are two weights. Expand each cubic $T,G$ of Section 2 about the original coordinates and subtract the linear term. The result is])
  #boxy([
    $ &J_(p) (w')-J_(p) (w)-g(p,w) dot Delta \
      &= B_(1,q^2)(a,x;b,l) + B_(q,q)(a,y;b,m) \
      &quad + B_(q^2,1)(a,z;b,n) + p D_(0) (x,y;l,m) \
      &quad + p q D_(0) (x,z;l,n) + p D_(0) (y,z;m,n). $
  ])
  #b([例如，三个长段的权重为 $1,q,q^2$。由 $T(1-u)=1/3-T(u)$，三个叶端点右尾的净权重恰为 $q^2,q,1$。这说明为什么同一块中的权重可以不同。],[For instance, the long intervals have weights $1,q,q^2$. Since $T(1-u)=1/3-T(u)$, the three right tails at the leaves have net weights $q^2,q,1$. This accounts for the unequal weights within a block.])

  #b([三个 $D_0$ 都非负，因为原叶间距至多 $0.93-0.69<1/2$，竞争间距至多 1。由 $q>=7/8$，所有 $s,t$ 均在 $[3/4,1]$ 中。],[All three $D_0$ are nonnegative since the original leaf gaps are at most $0.93-0.69<1/2$ and competing gaps are at most one. All weights $s,t$ belong to $[3/4,1]$ because $q>=7/8$.])

  #pagebreak()
  #top([09],[三角形上的二次增长估计],[Quadratic growth on a triangle])
  #b([*引理*　若 $0.19<=a<=0.225$、$0.69<=x<=0.93$、$3/4<=s,t<=1$，则对每个 $0<=b<=l<=1$ 都有],[*Lemma.* Suppose $0.19<=a<=0.225$, $0.69<=x<=0.93$ and $3/4<=s,t<=1$. Then for every $0<=b<=l<=1$,])
  $ B_(s,t)(a,x;b,l)>=(h^2+k^2)/40. $
  #b([*证明*　先把 $h,k$ 当作任意固定的实数。二次型的三个系数都是 $(b,l)$ 的仿射函数。利用],[*Proof.* First treat $h,k$ as arbitrary fixed real numbers. The three coefficients of the form are affine functions of $(b,l)$. Use])
  $ (b,l)=(1-l)(0,0)+(l-b)(0,1)+b(1,1). $
  #b([三个权重非负且和为 1。因此只需逐个顶点检查。下表列出可直接代入的下界。],[The weights are nonnegative and sum to one. It suffices to check the vertices. The following entries are lower bounds obtained by substitution.])
  #tab((1.4fr,1fr,1fr,1fr),[$(b,l)$],[$A_0$],[$B_0$],[$C_0$],
    [$(0,0), x>=3/4$],[$1/2$],[$0$],[$9/100$],
    [$(0,0), x<=3/4$],[$1/2$],[$-2/25$],[$33/200$],
    [$(0,1)$],[$2/5$],[$2/5$],[$-3/25$],
    [$(1,1)$],[$1/40$],[$1/40$],[$0$])
  #b([第一行用 $(k-h)^2>=k^2/2-h^2$，第二行用 $(k-h)^2>=2k^2/3-2h^2$，第三行用 $(k-h)^2<=2(k^2+h^2)$。第四行直接成立。最后取回 $h=b-a$，$k=l-x$ 即证。],[In the first row use $(k-h)^2>=k^2/2-h^2$, in the second $(k-h)^2>=2k^2/3-2h^2$ and in the third $(k-h)^2<=2(k^2+h^2)$. The fourth is immediate. Finally specialize to $h=b-a$ and $k=l-x$.])
  #sub([外侧最优性],[Outer optimality])
  #b([由第 6 节，三个长段全部满足引理。对第 8 节恒等式求和时公共端点的平方项出现三次。代入 $g=0$ 并乘以 $p$，即得定理 B 的外侧不等式。除非四个坐标全部相同，损失严格为正。],[All three long intervals meet the lemma by Section 6. The squared hub displacement occurs three times in Section 8. Substituting $g=0$ and multiplying by $p$ proves the outer estimate of Theorem B. Equality of costs requires agreement of all four coordinates.])


  #pagebreak()
  #top([10],[排除内侧型与全局推论],[Excluding inner hubs])
  #b([本节使用两项前序估计，其 Lean 证明包含在复现包中。对任意有序位置，单边收益估计及第 XIII 篇的有理多项式证书分别给出],[We use two earlier estimates, with their Lean proofs included in the companion archive. For ordered sites the single-edge bound and the rational polynomial certificate of Paper XIII give])
  $ -3/20<=F(l,r)<=0, quad J_(19/50)^"in" > -30295/100000. $
  #b([由内侧目标关于 $p$ 的仿射性，令 $p_0=19/50$，则],[The inner objective is affine in $p$. Taking $p_0=19/50$ gives])
  $ J_p^"in"=J_(p_0)^"in"+(p_0-p)(F(x,z)-F(y,z)) $
  $ > -0.30295-0.15(p_0-p) >= -0.35995. $
  #b([取三条重合的外侧边 $(1/5,4/5)$ 作比较。单条边对应 $F=-69/500$，故由外侧最优性],[Compare with three copies of the outer edge $(1/5,4/5)$. Its single-edge contribution is $F=-69/500$. Outer optimality gives])
  $ J_(p) (w)<=-69/500(1+q+q^2)<=-91/250. $
  #b([两者之差严格大于 $1/250$。乘以 $p$ 即得内侧代价界。这完成了定理 A 和 B 的证明，也确定了定理 C 迭代极限的最优性。],[The difference exceeds $1/250$. Multiplying by $p$ proves the inner cost bound. This completes Theorems A and B and identifies the limit of Theorem C as the minimizing hub.])
  #sub([任意布局的严格推论],[Consequence for unrestricted layouts])
  #b([第 XIII 篇的共端点定理保证，若 $0<p<=1/20000000$，则每个全局最优布局都有共端点。全局最优解存在，故定理 A 的代表此时也是全局最优解，且所有最优解都由它镜像和重编号得到。第 5 节的误差界因而同样适用。],[Paper XIII proves that for $0<p<=1/20000000$ every unrestricted optimum has a shared endpoint. A global minimizer exists. Thus the representative of Theorem A is globally optimal there, and its orbit accounts for all global minimizers. The estimates in Section 5 apply unchanged.])
  #note(b([这里使用了第 XIII 篇已有的全局保证。共端点族内的唯一性本身不能排除无公共端点的竞争布局，也不能据此确定全局相变点。],[The global interval is inherited from Paper XIII. Uniqueness within the hub family alone cannot exclude other configurations or locate a global transition.]))

  #pagebreak()
  #top([11],[数值复算示例],[Reproducing numerical values])
  #b([下表列出六个开通概率下的共端点最优坐标。数值按最接近的小数舍入，$rho$ 由舍入前的差计算。只有第一行在本文给出的无约束全局保证范围内。],[The table gives optimal hub coordinates for six opening probabilities. Entries are rounded to nearest, with $rho$ computed before rounding. Only the first row lies within the unrestricted guarantee used here.])
  #tab((1.22fr,1fr,1fr,1fr,1fr,1.18fr),[$p$],[$a$],[$x$],[$y$],[$z$],[$rho$],
    [$5 times 10^(-8)$],[0.207107],[0.792893],[0.792893],[0.792893],[$2.54025 dot 10^(-8)$],
    [$1/1000$],[0.207107],[0.792385],[0.792893],[0.793400],[0.00050647],
    [$1/64$],[0.207066],[0.785010],[0.792886],[0.800459],[0.00757337],
    [$1/16$],[0.206518],[0.761849],[0.792640],[0.819427],[0.02678693],
    [$1/10$],[0.205692],[0.743623],[0.792041],[0.831508],[0.03946731],
    [$1/8$],[0.204973],[0.731543],[0.791384],[0.838385],[0.04700076])
  #sub([如何控制舍入误差],[How rounding is controlled])
  #b([先以 110 位十进制精度计算 350 步，取近似归一化向量并将各坐标舍入到 $10^(-85)$ 的整数倍。所得有理向量 $v$ 只用作候选，随后精确检查其属于闭集 $cal(B)$。],[Take 350 steps with 110 decimal digits of working precision. Round the normalized coordinates to multiples of $10^(-85)$. This rational vector $v$ is only a candidate. Check membership in $cal(B)$ exactly.])

  #b([对于表中的有理 $p$，残差 $v-P(p,v)$ 的每项均属于 $QQ(sqrt(2))$。令 $N=10^(210)$，$k=floor(sqrt(2N^2))$，由整数平方比较有],[For each rational $p$ the residual belongs componentwise to $QQ(sqrt(2))$. Put $N=10^(210)$ and $k=floor(sqrt(2N^2))$. Integer square comparisons give])
  $ k/N < sqrt(2)<(k+1)/N. $
  #b([按根号项的符号选相应端点，代入后验误差界。六行的归一化误差都小于 $10^(-80)$。端点误差再乘 $p^2$，间距误差再乘 $2p^2$。程序验证所得区间的两个端点在小数点后 18 位舍入相同。],[Select bounds according to the sign of the radical coefficient and use the a posteriori estimate. Normalized error is below $10^(-80)$ in all six rows. Multiply by $p^2$ for positions and by $2p^2$ for spacing. The script checks that each interval rounds unambiguously to 18 decimal places.])
  #note(b([十进制复算由独立脚本执行。Lean 证明的是通用误差定理和最优性结论。],[Decimal enclosures are produced by a separate script. Lean proves the general error bounds and optimality statements.]))

  #pagebreak()
  #top([12],[证明索引与复现],[Proof index and reproduction])
  #b([Lean 4.19.0，Mathlib v4.19.0。入口 #raw("DiskMain.lean")，命名空间 #raw("LimitPath")。],[Lean 4.19.0 with Mathlib v4.19.0. Start at #raw("DiskMain.lean") in namespace #raw("LimitPath").])
  #tab((1.35fr,2fr),[#b([结论],[Claim])],[Lean],
    [#b([多项式与原方程],[Polynomial identity])],[#raw("bridge29, disk_lip29")],
    [#b([收敛与解析性],[Convergence and series])],[#raw("uniform29, series29, absolute29")],
    [#b([迭代与截断界],[Two errors])],[#raw("orbit_sites29, sites_bound29")],
    [#b([后验误差与间距],[Residual and spacing])],[#raw("posterior29, all_gaps29")],
    [#b([二次增长],[Quadratic growth])],[#raw("triangle29, growth29")],
    [#b([族内分类与近优性],[Hubs and near optima])],[#raw("hub_character29, hub_near29")],
    [#b([全局推论],[Global implication])],[#raw("classify29, global_series29")])
  #b([全部 176 个本地模块均经过构建，其中 150 个前序模块在本轮重新编译。357 份公理输出仅出现 #raw("propext")、#raw("Classical.choice") 和 #raw("Quot.sound")。进入复现包的 #raw("disk") 目录后运行],[All 176 local modules were checked, including a fresh rebuild of the 150 inherited modules. The 357 axiom reports list only #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound"). Run in the #raw("disk") directory.])
  #block(width:100%,fill:rgb("#edf6f5"),inset:10pt,text(size:10.5pt,raw("lake exe cache get\nlake env python3 verify.py --jobs 4 --build-dir .proof\npython3 checks/audit.py\npython3 checks/enclose.py",block:true)))
  #sub([本系列引用文献 · Zijia Zhang，2026],[References in this series · Zijia Zhang, 2026])
  #block({
    set text(size:11.4pt)
    set par(leading:.45em)
    [#ref("13",[XIII]) #h(4pt) #b([三条随机捷径的共端点结构何时失效？],[When do three stochastic shortcuts lose their common endpoint?])

    #ref("14",[XIV]) #h(4pt) #b([三条随机捷径的单次交叉与最优四点间距。],[A single switch between hub and crossing layouts for three stochastic shortcuts.])

    #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/a0bb34ad0e79519fd771638cbd8d2a81377d3b15/recurrence",text(fill:teal)[XXVIII]) #h(4pt) #b([三条随机捷径的最优布局递推与四阶间距。],[A convergent iteration and fourth-order spacing for three stochastic shortcuts.])]
  })
  #note(b([Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化、计算及双语写作。工作稿未经同行评审，不主张优先权。],[Zijia Zhang initiated and directed this work. ChatGPT assisted with derivations, formalization, computation and bilingual drafting. Working manuscript without peer review or a priority claim.]))

  ]
}
