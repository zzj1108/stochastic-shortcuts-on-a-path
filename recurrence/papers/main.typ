#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三条随机捷径的最优布局递推与四阶间距],[A convergent iteration and fourth-order spacing for three stochastic shortcuts])
  set document(title:if zh {"三条随机捷径的最优布局递推与四阶间距"} else {"A convergent iteration and fourth-order spacing for three stochastic shortcuts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  随机图优化  ·  第 28 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION     ·     PAPER 28]),sz:10pt)
  #v(11pt)
  #block(width:100%,{set par(justify:false,leading:.36em); sans(title,sz:b(24pt,21.8pt),color:deep)})
  #v(4pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))

  #sub([摘要],[Abstract])
  #b([三条独立开通的免费捷径怎样放置，才能使单位区间上的平均最短距离最小？我们证明，对充分小的正开通概率 $p$，从一个显式初值反复求解同一系数矩阵的线性方程组，可以几何收敛到最优端点。],[Where should three independently available, free shortcuts be placed to minimize mean distance on the unit interval? For sufficiently small positive opening probability $p$, we give an explicit initialization and a geometrically convergent iteration for the optimal endpoints. Every step uses the same matrix.])
  #boxy([
    #b([经过 $n$ 步，端点误差至多为 $R p^2(K p)^n$，其中 $R,K$ 与 $n,p$ 无关。每个固定的 $n$ 都给出多项式近似。],[After $n$ steps the endpoint error is at most $R p^2(K p)^n$, with $R,K$ independent of $n,p$. Each fixed $n$ yields a polynomial approximation.])
  ])
  #b([设 $rho$ 为从六个端点中取四个所能达到的最大最小相邻间距。对每个全局最优解，我们得到],[Let $rho$ be the largest minimum adjacent gap among choices of four endpoints out of six. For every global optimizer,])
  $ rho=V p+lambda p^2+mu p^3+nu p^4+o(p^4), $
  $ nu=(-238712377+125267168 sqrt(2))/2470629 approx -24.91586114. $
  #b([四次项为负，因而最优间距严格低于三次截断值。这判定了第 XXVII 篇的临界等号。],[The negative fourth-order term puts optimal spacing strictly below its cubic truncation. This settles the equality case in Paper XXVII.])
  #sub([阅读与复现],[Reading guide])
  #b([第 2 节给出算法，第 3、4 节证明误差界与逐阶展开，第 5、6 节计算系数并判定严格间距，第 7、8 节给出独立计算和 Lean 核验入口。],[Section 2 gives the algorithm. Sections 3–4 prove the error bounds and finite-order expansion. Sections 5–6 compute the coefficient and decide the strict spacing test. Sections 7–8 provide independent calculations and the Lean proof index.])

  #pagebreak()
  #top([01],[模型与已知结构],[Model and structural input])
  #b([在单位区间放置三条带标号的无向捷径，允许重边和端点重合。每条边以相同概率 $p$ 独立开通，开通后可免费通过，步行代价为长度。最小化两独立均匀点之间的期望最短距离，期望也对开通状态取平均。],[Place three labelled undirected shortcuts on the unit interval. Parallel edges and coincident endpoints are allowed. Each shortcut opens independently with the same probability $p$. Open shortcuts are free to traverse and walking costs length. Minimize expected shortest distance between two independent uniform points, averaging also over open states.])

  #b([从六个端点中取四个并排序，取相邻三段长度的最小值。对所有选择取最大值即为 $rho$。定义],[Select four endpoints, sort them and take the least of the three adjacent gaps. Maximizing over the choices gives $rho$. Define])
  $ tau=2-sqrt(2), quad A=(1-tau)/2, quad B=(1+tau)/2, $
  $ V=(11 sqrt(2)-12)/7, quad lambda=(9852-9276 sqrt(2))/2058, $
  $ mu=1417292/50421-518849/33614 sqrt(2). $
  #sub([从全局最优性到驻点],[From optimality to stationarity])
  #b([我们使用第 XII 篇的结构定理及二阶极限。对充分小的 $p>0$，每个最优解经整体镜像和重编号后，有三个共端点的边 $(a,x),(a,y),(a,z)$，且 $0<a<x<y<z<1$。写],[We use the structural theorem and second-order limit of Paper XII. For sufficiently small $p>0$, after possible reflection and relabelling each optimizer has edges $(a,x),(a,y),(a,z)$ with $0<a<x<y<z<1$. Write])
  $ b(p)=(A,B-V p,B,B+V p), quad w=(a,x,y,z)=b(p)+p^2 u. $
  #b([当 $p$ 从右趋于零时，归一化坐标 $u$ 趋于同一向量 $C$，见第 5 节。由 $z-y<y-x<x-a$，最优间距为 $z-y$。这些前序结论的 Lean 依赖已包含在本篇中。],[As $p$ tends to zero from above, the normalized coordinates $u$ tend to the same vector $C$ given in Section 5. Eventually $z-y<y-x<x-a$, so optimal spacing is $z-y$. The Lean dependencies for these structural inputs are included.])
  #sub([为什么只比较两个叶间距],[Why only two leaf gaps matter])
  #b([共端点出现三次。要得到正间距，必须恰好选取 $a,x,y,z$ 各一次。前一个间距 $x-a$ 趋于 $tau>0$，其余两个都是 $V p+O(p^2)$。两者作差得],[The common endpoint occurs three times. Positive spacing requires choosing each of $a,x,y,z$ once. The first gap $x-a$ tends to $tau>0$, while both leaf gaps equal $V p+O(p^2)$. Their difference satisfies])
  $ ((y-x)-(z-y))/p^2 -> 2C_y-C_x-C_z=(13722sqrt(2)-16680)/2058>0. $
  #b([所以这两个一阶相同的间距从二阶起分开。严格间距检验 $rho>s$ 就等价于能选出相邻距离都大于 $s$ 的四个端点。],[Thus the tie in the first-order terms is broken at second order. The test $rho>s$ asks whether four endpoints can be selected with all adjacent gaps strictly greater than $s$.])
  #note(b([本文中的端点误差均在上述定向和排序后，按四维最大范数计算。],[All endpoint errors use the maximum norm on the four coordinates after this orientation and ordering.]))

  #pagebreak()
  #top([02],[固定矩阵的迭代算法],[Iteration with a fixed matrix])
  #b([记 $q=1-p$。设 $T(s)=s^2-2s^3/3$，$G(s)=s^2/2-s^3/4$，以及 $F(l,r)=T(l)+G(r-l)+T(1-r)-1/3$。由开通端点分段积分，目标为 $1/3+p J_p$，其中],[Write $q=1-p$. Put $T(s)=s^2-2s^3/3$, $G(s)=s^2/2-s^3/4$ and $F(l,r)=T(l)+G(r-l)+T(1-r)-1/3$. Integrating the pieces between open sites gives the objective $1/3+p J_p$, where])
  $ J_p(w)=F(a,x)+q F(a,y)+q^2 F(a,z) $
  $ +p(F(x,y)+q F(x,z)+F(y,z)). $
  #b([首个开通端点产生第一行的项。第二行按相邻的已开通端点计数，其中 $x,z$ 之间只有在 $y$ 未开通时才相邻。迭代中在整个坐标空间使用这个多项式的延拓。],[The first line comes from the first open leaf. The second counts consecutive open leaves, with $x,z$ consecutive only if $y$ is closed. The iteration uses the polynomial extension of this expression to the full coordinate space.])

  #b([具体地，所有开通位置缩为一点。先让两点都经该点通行，则长度为 $s$ 的尾段和环段各贡献 $s^2$ 和 $s^2/2$。当两点同段时，条件平均距离在尾段由 $s$ 降为 $s/3$，在环段由 $s/2$ 降为 $s/4$。乘以同段概率 $s^2$ 得到修正，遂得 $T,G$。利用 $T(s)+T(1-s)=1/3$，相邻段的 $F$ 相加即得总改变量。],[To see this, identify all open sites. Routing via that point contributes $s^2$ for a tail and $s^2/2$ for a loop of length $s$. Conditional on both samples lying in the piece, direct travel reduces the mean from $s$ to $s/3$ on a tail and from $s/2$ to $s/4$ on a loop. Weighting by $s^2$ gives $T,G$. Since $T(s)+T(1-s)=1/3$, consecutive $F$ terms telescope to the total change.])

  #b([令 $d=1+tau/2$，$m=1-3tau/2$。在 $p=0,w=b(0)$ 处，$J_p$ 的海森矩阵为],[Set $d=1+tau/2$ and $m=1-3tau/2$. At $p=0,w=b(0)$ the Hessian of $J_p$ is])
  $ H=mat(3d,-m,-m,-m; -m,d,0,0; -m,0,d,0; -m,0,0,d). $
  #b([其行列式 $3d^2(d^2-m^2)>0$。从 $w_0=b(p)$ 出发，每次求解],[Its determinant is $3d^2(d^2-m^2)>0$. Starting at $w_0=b(p)$, solve])
  #boxy([
    $ H Delta_n=nabla J_p(w_n), quad w_(n+1)=w_n-Delta_n. $
  ])
  #b([*定理 1*　存在 $R,K>0$，使充分小的正 $p$ 满足 $K p<1$，并且对每个定向后的最优解 $w$ 和所有 $n>=0$，],[*Theorem 1*   There are $R,K>0$ such that for all sufficiently small positive $p$, $K p<1$ and, for each oriented optimum $w$ and every $n>=0$,])
  $ norm(w_n-w)_infinity <= R p^2 (K p)^n, quad |g_n-rho|<=2R p^2(K p)^n, $
  #b([其中 $g_n=(w_n)_z-(w_n)_y$。],[where $g_n=(w_n)_z-(w_n)_y$.])


  #pagebreak()
  #top([03],[把驻点方程改写为不动点方程],[A polynomial fixed-point equation])
  #b([令 $v=(0,-V,0,V)$。由于 $w$ 在严格有序域内部，最优性给出 $nabla J_p(w)=0$。为了在 $p=0$ 附近消去退化因子，先引入独立的四维变量 $t$。定义],[Let $v=(0,-V,0,V)$. The strictly ordered optimum is interior, so $nabla J_p(w)=0$. To cancel the vanishing factors at $p=0$, introduce an independent four-vector $t$ and set])
  $ L(p,t)=-H^(-1) (nabla J_p(b(0)+p t)-p H(t-v))/p^2 . $
  #b([这个商可以延拓为多项式。事实上，$nabla J_0(b(0))=0$。坐标移动对分子中梯度的一次贡献为 $H t$。固定 $b(0)$ 时，直接微分第 2 节的式子又给出],[The quotient extends polynomially. Indeed $nabla J_0(b(0))=0$. Moving the coordinates contributes $H t$ to the linear coefficient of the gradient. Holding $b(0)$ fixed and differentiating the formula in Section 2 gives])
  $ [p] nabla J_p(b(0))=(0,1-tau^2,0,tau^2-1)=-H v, $
  #b([这里用了 $d V=1-tau^2$。故分子的常数项和一次项恒为零。令],[using $d V=1-tau^2$. Thus the numerator has zero constant and linear terms identically. Put])
  $ X(p,u)=(p,v+p u), quad P(p,u)=L(X(p,u)). $
  #boxy([
    $ nabla J_p(b(p)+p^2 u)=p^2 H(u-P(p,u)). $
  ])
  #b([因为 $p>0$ 且 $H$ 可逆，最优解满足 $u=P(p,u)$。从 $u_0=0$ 起令 $u_(n+1)=P(p,u_n)$，便精确得到第 2 节的迭代 $w_n=b(p)+p^2 u_n$。归纳可知每一步都是 $p$ 的多项式。],[As $p>0$ and $H$ is invertible, the optimum satisfies $u=P(p,u)$. Set $u_0=0$ and $u_(n+1)=P(p,u_n)$. This gives exactly the iteration of Section 2 via $w_n=b(p)+p^2 u_n$. By induction each step is polynomial in $p$.])

  #b([特别地，$P(0,u)=L(0,v)$ 与 $u$ 无关。沿最优解取极限，得 $L(0,v)=C$。下一节将利用 $X$ 的最后四个分量中共同的因子 $p$。],[In particular, $P(0,u)=L(0,v)$ is independent of $u$. Passing to the limit along optimizers gives $L(0,v)=C$. The common factor $p$ in the last four coordinates of $X$ is the key to both estimates below.])

  #sub([计算每一步],[Evaluating a step])
  #b([若梯度为 $r$，消去三个叶坐标可将线性求解写成],[For gradient $r$, eliminating the three leaf coordinates reduces the solve to])
  $ Delta_a=(d r_a+m(r_x+r_y+r_z))/(3(d^2-m^2)), quad Delta_i=(r_i+m Delta_a)/d, $
  #b([其中 $i$ 取 $x,y,z$。这也给出了适用于精确系数运算的算法。],[for $i$ in $x,y,z$. These formulas also work with exact polynomial coefficients.])

  #pagebreak()
  #top([04],[收敛与任意有限阶误差],[Convergence and finite-order errors])
  #b([*多项式差分引理*　存在连续向量函数 $S$，使得],[*Polynomial difference lemma.* There is a continuous vector function $S$ such that])
  $ U=W+s Z quad ==> quad L(U)-L(W)=s S(U,W,Z). $
  #b([逐分量证明。常数取零，第 $i$ 个投影取 $Z_i$。加法保持此式，乘法取 $S_(f g)=S_f g(U)+f(W) S_g$。这就覆盖所有多项式。],[Work componentwise. Use zero for a constant and $Z_i$ for projection $i$. Add the expressions for sums. For products take $S_(f g)=S_f g(U)+f(W) S_g$. This covers all polynomials.])
  #sub([定理 1 的证明],[Proof of Theorem 1])
  #b([取 $R=1+norm(C)_infinity$。由第 1 节，对充分小的 $p>0$ 一致有 $norm(u)<=R$。对范数至多 $2R$ 的不同向量 $h,k$，用引理取],[Take $R=1+norm(C)_infinity$. Section 1 gives $norm(u)<=R$ uniformly for small $p>0$. For distinct $h,k$ of norm at most $2R$, apply the lemma with])
  $ U=X(p,h), quad W=X(p,k), quad s=p norm(h-k), quad Z=(0,(h-k)/norm(h-k)). $
  #b([当 $0<=p<=1$，这些三元组 $(U,W,Z)$ 落在一个紧集内。取其上 $norm(S)$ 的正上界 $K$。故 $norm(P(p,h)-P(p,k))<=K p norm(h-k)$，相等时也成立。令 $K p<1$，从 $norm(u_0-u)<=R$ 归纳即得],[For $0<=p<=1$ these triples $(U,W,Z)$ lie in a compact set. Take a positive bound $K$ for $norm(S)$ there. Thus $norm(P(p,h)-P(p,k))<=K p norm(h-k)$, also for $h=k$. Require $K p<1$. Starting from $norm(u_0-u)<=R$, induction gives])
  $ norm(u_n-u)<=R(K p)^n, quad norm(u_n)<=2R. $
  #b([第二个界保证下一步仍可使用差分引理。乘回 $p^2$ 并对两个叶坐标作差，定理 1 得证。],[The second bound permits the next step. Rescaling by $p^2$ and subtracting two leaf coordinates proves Theorem 1.])
  #sub([定理 2　固定步数的余项],[Theorem 2. Residual at fixed order])
  #b([任意固定 $n$ 都有 $u-u_n=p^n E_n(p,u)$，其中 $E_n$ 连续。确实，取 $E_0=u$ 后由引理递推],[For every fixed $n$, $u-u_n=p^n E_n(p,u)$ with $E_n$ continuous. Start with $E_0=u$ and apply the lemma recursively, taking])
  $ E_(n+1)=S(X(p,u),X(p,u_n),(0,E_n)). $
  #b([于是 $(w-w_n)/p^(n+2)$ 趋于 $E_n(0,C)$，间距的极限是其末两项之差。故截至 $n+1$ 次的系数在后续步骤中保持不变。],[Hence $(w-w_n)/p^(n+2)$ tends to $E_n(0,C)$, with the analogous spacing limit obtained by subtracting its last two entries. Coefficients through degree $n+1$ are therefore stable in every later step.])

  #note(b([这给出了任意有限阶的计算方法。定理 1 讨论完整迭代值的收敛，以上论证没有使用无穷泰勒级数的收敛性。],[This computes any prescribed finite order. Theorem 1 concerns the full iterates. Neither argument requires convergence of an infinite Taylor series.]))

  #pagebreak()
  #top([05],[端点系数的计算],[Computing the endpoint coefficients])
  #b([因为 $P(0,u)=C$，可以写 $P(p,u)=C+p Q(p,u)$，其中 $Q$ 为多项式。代入最优解后，$(u-C)/p=Q(p,u)$ 趋于 $D=Q(0,C)$。于是],[Since $P(0,u)=C$, write $P(p,u)=C+p Q(p,u)$ with $Q$ polynomial. At the optimum, $(u-C)/p=Q(p,u)$ tends to $D=Q(0,C)$. Hence])
  $ w=b(p)+p^2 C+p^3 D+o(p^3). $
  #b([以下用 $[p^j]$ 表示取多项式中 $p^j$ 的系数。把 $p^j h$ 加到常数项为 $b(0)$ 的位置多项式上，梯度的 $j$ 次系数恰增加 $H h$，其中 $j>=1$。由此依次解得],[Write $[p^j]$ for coefficient extraction. Adding $p^j h$ to a position polynomial with constant term $b(0)$ changes the degree-$j$ gradient coefficient by exactly $H h$ for $j>=1$. Solving successively gives])
  $ H C=-[p^2]nabla J_p(b(p)), quad H D=-[p^3]nabla J_p(b(p)+p^2 C). $
  #b([在下表中 $r=sqrt(2)$。对每个 $F(l,t)$，分别把 $T'(l)-G'(t-l)$ 和 $G'(t-l)-T'(1-t)$ 乘上第 2 节的相应权重，即可复算梯度的每一项。],[In the table $r=sqrt(2)$. For each $F(l,t)$ use $T'(l)-G'(t-l)$ and $G'(t-l)-T'(1-t)$, multiplied by its weight in Section 2, to reproduce the gradient entries.])
  #tab((.45fr,1.8fr,2.4fr),
    [$i$],[$C_i$],[$D_i$],
    [$a$],[$(1732-1261r)/294$],[$1496/1029-1387r/2058$],
    [$x$],[$(8787r-11920)/2058$],[$-1358128/50421+304935r/16807$],
    [$y$],[$(13233r-18748)/2058$],[$6610/7203-6435r/4802$],
    [$z$],[$(3957r-8896)/2058$],[$487854/16807-281947r/16807$],
  )
  #b([用 $z$ 行减去 $y$ 行得到 $C_z-C_y=lambda$ 和 $D_z-D_y=mu$。若只要求下一阶间距，可以消去公共端点的四次项。具体计算见下一节。],[Subtracting row $y$ from row $z$ gives $C_z-C_y=lambda$ and $D_z-D_y=mu$. For the next spacing coefficient we can eliminate the fourth-order motion of the shared endpoint, as shown overleaf.])
  #boxy([
    #b([另一种直接算法是对 $w_3$ 取四次截断。由定理 2，其误差为 $O(p^5)$。在每一步完成后丢弃五次及以上项也不改变结果，因为第 2 节只含多项式运算和固定的逆矩阵。],[Alternatively, truncate $w_3$ at degree four. By Theorem 2 the error is $O(p^5)$. Discarding terms of degree five and higher after each step gives the same result because Section 2 uses only polynomial operations and a fixed inverse.])
  ])

  #pagebreak()
  #top([06],[四阶间距与严格临界值],[Fourth-order spacing and strict tests])
  #b([*定理 3*　摘要中的四阶展开成立。为证明它，定义多项式 $N(p,h)=d(P_z(p,h)-P_y(p,h)-lambda)/p$，可整除性来自 $P(0,h)=C$。由不动点方程得到],[*Theorem 3.* The fourth-order expansion in the abstract holds. Define $N(p,h)=d(P_z(p,h)-P_y(p,h)-lambda)/p$, a polynomial since $P(0,h)=C$. The fixed-point equation gives])
  $ d(rho-V p-lambda p^2)/p^3=N(p,u), quad N(0,C)=d mu. $
  #b([后一式由第 5 节取极限。写 $h=(a,x,y,z)$ 表示归一化变量。把第 3 节的梯度恒等式中末两行相减，代入第 2 节的 $F$，得到 $N(0,h)$ 的线性部分 $ell$ 以及 $N_1(h)=[p]N(p,h)$，分别为],[The second identity follows by Section 5. Here let $h=(a,x,y,z)$ denote normalized variables. Subtract the last two gradient rows of Section 3 and insert $F$ from Section 2. The linear part $ell$ of the affine function $N(0,h)$ and the coefficient $N_1(h)=[p]N(p,h)$ are])
  $ ell(h)=-(3V/2+m)a+(3-d)y+(2d-5V/2-4tau-3)z, $
  $ N_1(h)= -9V^2/4+3V a-3V x/2-9V y/2+3V z+m a $
  $ +3a(y-z)/2-d z-x+5(y^2-z^2)/4+2tau z+z. $
  #b([故 $(N(p,u)-d mu)/p$ 趋于 $ell(D)+N_1(C)$。代入上表并用 $r^2=2$ 化简得],[Consequently $(N(p,u)-d mu)/p$ tends to $ell(D)+N_1(C)$. Inserting the table and reducing with $r^2=2$ gives])
  $ nu=(ell(D)+N_1(C))/d=(-238712377+125267168r)/2470629. $
  #b([由 $1.4142<r<1.4143$ 得 $-25<nu< -24$。对每个固定实数 $c$，当 $p>0$ 充分小时，每个最优解都满足],[The bounds $1.4142<r<1.4143$ give $-25<nu< -24$. For each fixed real $c$, every optimum for sufficiently small $p>0$ satisfies])
  #boxy([
    $ rho>V p+lambda p^2+c p^3 quad <==> quad c<mu, $
    $ rho>V p+lambda p^2+mu p^3+c p^4 quad <==> quad c<nu quad (c!=nu). $
  ])
  #b([两式分别比较首个非零差项的符号。第一式在 $c=mu$ 时，差的首项为 $nu p^4<0$。若不一致成立，可选一列趋于零的反例，与已证极限矛盾。第二式的 $c=nu$ 仍待判定。],[Compare the first nonzero term of each difference. At $c=mu$ in the first line it is $nu p^4<0$. Failure of uniformity over optimizers would give a counterexample sequence tending to zero, contradicting the limits. The second line leaves $c=nu$ open.])


  #pagebreak()
  #top([07],[独立复算与数值实验],[Independent checks])
  #b([符号程序直接从第 2 节的目标函数重建梯度，依次求解前四阶线性方程。程序逐项验证代回后的残差为零，并精确比对前三阶端点系数和全部四阶间距系数。],[The symbolic script reconstructs the gradient from the objective in Section 2 and solves the first four linear systems. It verifies zero residual at each successive order, checking endpoint coefficients through order three and spacing coefficients through order four exactly.])
  #sub([固定概率下的迭代],[Iteration at a fixed probability])
  #b([取 $p=10^(-3)$，以 105 位十进制精度用独立求根法求解 $nabla J_p=0$，记求得的间距为 $g$。横轴为迭代步数 $n$，纵轴为 $log_(10) |g_n-g|$。],[At $p=10^(-3)$, solve $nabla J_p=0$ with a separate root finder using 105 decimal digits of working precision. Let $g$ be the resulting spacing. The plot shows $log_(10) |g_n-g|$ against iteration number $n$.])
  #v(6pt)
  #image("error.svg",width:100%)
  #b([第 4 步和第 8 步的间距误差分别约为 $1.10 times 10^(-16)$ 和 $6.39 times 10^(-27)$。],[Spacing errors after four and eight steps are about $1.10 times 10^(-16)$ and $6.39 times 10^(-27)$, respectively.])
  #sub([四阶余项的数值检验],[Checking the scaled residual])
  $ R_4=(g-V p-lambda p^2-mu p^3)/p^4. $
  #tab((1fr,1.8fr,1.6fr),[$p$],[$R_4$],[$R_4-nu$],
     [$10^(-2)$],[$-23.88049262$],[$1.03537$],
     [$10^(-4)$],[$-24.90503692$],[$0.0108242$],
     [$10^(-6)$],[$-24.91575285$],[$0.000108292$],
     [$10^(-8)$],[$-24.91586006$],[$0.00000108292$])
  #note(b([数值实验仅针对有序驻点。定理 1 证明存在适用的小概率区间，未给出显式上界，也未逐一认证表中的概率。],[These examples concern ordered stationary points. Theorem 1 gives existence of a small-probability interval without an explicit cutoff or certification of the individual test probabilities.]))

  #pagebreak()
  #top([08],[形式化范围与复现],[Formal scope and reproduction])
  #b([形式化从先前的全局最优性与结构定理出发。下表列出 Lean 4.19.0 中的主要对应关系。命名空间为 #raw("LimitPath")。],[The formal proofs build on the earlier global optimization and structure theorems. The following Lean 4.19.0 declarations are in namespace #raw("LimitPath").])
  #tab((1.3fr,1.95fr),[#b([结论],[Result])],[Lean],
    [#b([梯度与不动点],[Gradient and fixed point])],[#raw("gradient_id28, frozen28, fixed28")],
    [#b([多项式与逐阶误差],[Polynomial and residual])],[#raw("iterate_poly28, factor28") #linebreak() #raw("all_orders28, gap_orders28")],
    [#b([几何收敛],[Geometric convergence])],[#raw("geometric28, recover28")],
    [#b([端点三阶与间距四阶],[Endpoints and spacing])],[#raw("leaf_limits28, fourth28")],
    [#b([严格检验],[Strict comparisons])],[#raw("exact_gap28, phase28") #linebreak() #raw("equality28, complete28")],
  )
  #b([在复现包的 #raw("recurrence") 目录运行],[Run these commands in the #raw("recurrence") directory of the companion archive.])
  #block(width:100%,fill:rgb("#edf6f5"),inset:10pt,text(size:10.7pt,raw("lake exe cache get\nlake env python3 verify.py --jobs 4 --build-dir .proof",block:true)))

  #b([主入口 #raw("RecurrenceMain.lean") 的依赖共 150 个本地模块。新增 10 个模块，另 140 个与第 XXVII 篇的相应文件逐字节相同，沿用已核验的构建。308 份公理输出仅出现 #raw("propext")、#raw("Classical.choice") 和 #raw("Quot.sound")。复算和图表独立于形式证明。],[The closure of #raw("RecurrenceMain.lean") contains 150 local modules. Ten were added and 140 reused verified builds with sources identical to Paper XXVII. The 308 axiom reports contain only #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound"). The computational checks and figure are separate from the formal proof.])
  #sub([本系列引用文献 · Zijia Zhang，2026],[References in this series · Zijia Zhang, 2026])
  #block({
    set text(size:11.6pt)
    set par(leading:.48em)
    [#ref("12",[XII]) #h(4pt) #b([三条随机捷径的精确共端点结构与二阶渐近展开。],[Exact endpoint sharing and second-order asymptotics for three stochastic shortcuts.])

    #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/c6c07583c113d37b7aaeee55291c58fd9dfe565c/spacing",text(fill:teal)[XXVI]) #h(4pt) #b([三条随机捷径的间距代价修正与临界等号。],[A fourth-order spacing law and its equality case for three stochastic shortcuts.])

    #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/6e1b13c84e05cfa9d2d6e883624f74bb6aefcdee/thirdorder",text(fill:teal)[XXVII]) #h(4pt) #b([三条随机捷径的最优间距三阶展开。],[Third-order optimal spacing for three stochastic shortcuts.])]
  })
  #note(b([Zijia Zhang 发起并指导本研究。ChatGPT 协助推导、编程、形式化和双语写作。本稿未经同行评审，不主张优先权。],[Zijia Zhang initiated and directed this work. ChatGPT assisted with derivations, code, formalization and bilingual drafting. This working manuscript has not undergone peer review and makes no priority claim.]))

  ]
}
