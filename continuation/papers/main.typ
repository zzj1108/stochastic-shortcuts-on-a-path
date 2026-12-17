#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三条随机捷径的共端点最优分支与两类布局切换处的折点],[The optimal hub branch and a corner at a two-family switch for three stochastic shortcuts])
  set document(title:if zh {"三条随机捷径的共端点最优分支与两类布局切换处的折点"} else {"The optimal hub branch and a corner at a two-family switch for three stochastic shortcuts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  随机图优化  ·  第 30 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION     ·     PAPER 30]),sz:10pt)
  #v(11pt)
  #block(width:100%,{set par(justify:false,leading:.36em); sans(title,sz:b(21.5pt,20.4pt),color:deep)})
  #v(4pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))

  #sub([摘要],[Abstract])
  #b([单位区间上有三条独立开通的免费捷径。我们把共端点布局的唯一性区间从 $0<p<=1/8$ 扩展到 $0<p<=1/4$，覆盖它与对称交叉布局的已知切换点 $theta$。最优端点随概率的变化具有双向线性界。],[Three free shortcuts open independently on the unit interval. We extend uniqueness of the optimal hub from $0<p<=1/8$ to $0<p<=1/4$, across the known switch $theta$ against a symmetric crossing family. The ordered optimizer is bi-Lipschitz in the opening probability.])
  #boxy([
    #b([从固定有理初值出发，多项式迭代的最大坐标误差满足],[From a fixed rational seed the polynomial iteration satisfies])
    $ norm(w_n-w(p))_infinity <= 1/10 (3/4)^n. $
    #b([在交点处，最优共端点的四个位置舍入到小数点后十位为],[At the switch, the four optimal hub sites round to])
    $ (0.2009748714, thin 0.6846682409, $
    $ 0.7865233562, thin 0.8585609798). $
  ])
  #b([在两类布局的并集内，最优值在交点不可导。固定住交点的两种获胜布局，其期望代价对 $p$ 的导数相差超过 $0.0007$。],[Over the union of the two families the minimum is nondifferentiable at the switch. With the two winning layouts held fixed, their expected costs have derivatives differing by more than $0.0007$.])
  #sub([全局问题],[The unrestricted problem])
  #b([若交点处存在全局最优的共端点布局，则全局最优值也不可导。否则有一个固定布局在交点附近始终严格胜过这两类。第 XV 篇已证明后一种情形发生。],[If a hub is globally optimal at the switch, the unrestricted minimum is also nondifferentiable. Otherwise a single fixed layout beats both families throughout a neighborhood. Paper XV establishes this latter case.])

  #pagebreak()
  #top([01],[问题与结论],[Problem and results])
  #b([三条带标号的无向边由六个端点确定，允许重边与端点重合。在每种开通状态下，沿区间步行的代价等于距离，开通的边可免费通行。令 $E_p$ 是两个独立均匀点间的最短距离对两点及开通状态的期望。],[Six endpoints specify three labelled undirected edges. Repeated edges and coincident endpoints are allowed. In each state, walking costs length and open edges are free. Let $E_p$ denote shortest distance averaged over two independent uniform points and all opening states.])

  #b([共端点布局的三条边都含某点。经镜像与重编号，可分为外侧型 $(a,x),(a,y),(a,z)$ 和内侧型 $(a,x),(x,y),(x,z)$，其中 $0<=a<=x<=y<=z<=1$。边界允许同时具有两种表示。],[In a hub layout all edges share a point. After reflection and relabelling there are two forms, outer $(a,x),(a,y),(a,z)$ and inner $(a,x),(x,y),(x,z)$, where $0<=a<=x<=y<=z<=1$. Boundary layouts may admit both descriptions.])
  #sub([定理 A　最优布局与间距],[Theorem A. Optimum and spacing])
  #b([对每个 $0<p<=1/4$，共端点最优解必为同一个外侧型布局的镜像或重编号。其代表 $w=(a,x,y,z)$ 满足],[For every $0<p<=1/4$ the minimizing hubs are the orbit of one outer layout $w=(a,x,y,z)$ under reflection and relabelling. Its representative satisfies])
  $ 0<a<x<y<z<1, quad 0<z-y<y-x<x-a. $
  #b([从六个端点中选四个，取其最小相邻间距，再对选择取最大值，所得的 $rho$ 恰为 $z-y$。因为共端点出现三次，要取得正间距只能每个位置选一次。],[Select four of the six endpoints and maximize the smallest adjacent gap. The resulting spacing $rho$ equals $z-y$. The hub occurs three times, so a positive gap requires selecting each distinct site once.])
  #sub([定理 B　全域稳定性],[Theorem B. Global growth in the hub family])
  #b([任意外侧竞争布局 $w'=(b,l,m,n)$ 记 $Delta=w'-w$。则],[For any ordered outer competitor $w'=(b,l,m,n)$ put $Delta=w'-w$. Then])
  $ E_(p) (w')-E_(p) (w) >= p/100 (3Delta_a^2+Delta_x^2+Delta_y^2+Delta_z^2). $
  #b([任意内侧布局的期望代价严格大于 $E_(p) (w)+p/100$。因此若共端点布局的损失不超过 $epsilon<=p/100$，它有外侧表示，且 $norm(Delta)_infinity<=sqrt((100epsilon)/p)$。],[Every inner layout has cost strictly above $E_(p) (w)+p/100$. Hence a hub with excess at most $epsilon<=p/100$ has an outer representation with $norm(Delta)_infinity<=sqrt((100epsilon)/p)$.])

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
  #b([设 $g=nabla J_p$，则],[Write $g=nabla J_p$. Then])
  $ g_a=L(a,x)+q L(a,y)+q^2 L(a,z), $
  $ g_x=R(a,x)+p L(x,y)+p q L(x,z), $
  $ g_y=q R(a,y)+p R(x,y)+p L(y,z), $
  $ g_z=q^2 R(a,z)+p q R(x,z)+p R(y,z). $


  #pagebreak()
  #top([03],[有序驻点的存在性],[An ordered stationary point])
  #b([下文用两个闭长方体，坐标顺序均为 $a,x,y,z$。],[We use two closed boxes, both in the order $a,x,y,z$.])
  #tab((.6fr,1fr,1fr,1fr,1fr),[],[$a$],[$x$],[$y$],[$z$],
    [$S$],[$[.18,.22]$],[$[.64,.76]$],[$[.76,.82]$],[$[.82,.90]$],
    [$P$],[$[.18,.225]$],[$[.64,.82]$],[$[.76,.82]$],[$[.79,.93]$])
  #b([当 $0<p<=1/8$，第 XXIX 篇已在 $P$ 中构造出严格有序驻点。对 $1/8<=p<=1/4$，在 $S$ 上极小化连续多项式 $J_p$。对所有 $0<p<=1/4$，还需要 $P$ 的面估计。为此写成],[For $0<p<=1/8$ Paper XXIX constructs a strictly ordered stationary point in $P$. For $1/8<=p<=1/4$, minimize the continuous polynomial $J_p$ on $S$. We also need face estimates for $P$ over the whole range. Rewrite])
  $ g_x=D(x-a)-q^2 t(x)-p D(y-x)-p q D(z-x), $
  $ g_y=q(D(y-a)-t(y))+p(D(y-x)-D(z-y)), $
  $ g_z=q^2 D(z-a)+p q D(z-x)+p D(z-y)-t(z). $
  #b([每个坐标的下界面上，其偏导为负，上界面上为正。对 $a$，在下界面 $t(.18)=.2952$，而 $D(s)>=.3013$ 对 $.46<=s<=.75$ 成立。在两个上界面 $t(a)>1/3>=D(s)$。其余六个面见下页。],[Each partial is negative at its lower face and positive at its upper face. For $a$ the lower face has $t(.18)=.2952$, while $D(s)>=.3013$ on $.46<=s<=.75$. On either upper face $t(a)>1/3>=D(s)$. The remaining six faces are checked overleaf.])
  #sub([内点结论],[Interiority])
  #b([若极小点落在任一面上，沿该坐标向内的方向导数严格为负。因此它在 $S$ 的内部，四个偏导都为零，且 $a<x<y<z$。由 $S subset.eq P$ 得全区间内的存在性。],[At any boundary minimum the inward derivative along a face coordinate would be negative. Thus the minimum is interior to $S$, all four partials vanish and $a<x<y<z$. As $S subset.eq P$, existence follows on the whole interval.])

  #pagebreak()
  #top([04],[边界导数的有理数检验],[Rational face tests])
  #b([每行给出上一页相应式中三个 $D$ 值的替换量，表内数字除以 $10000$。下界面用使偏导变大的方向取界，上界面用使偏导变小的方向取界。星号表示直接取 $1/3$。],[Each triple replaces the three occurrences of $D$ in the corresponding formula on the previous page, in order. Divide entries by $10000$. Use upper bounds on the partial at a lower face and lower bounds at an upper face. The star stands for $1/3$ itself.])
  #tab((.6fr,1.55fr,1.55fr),[],[$S$],[$P$],
    [$x_-$],[$3013,1092,1557$],[$3013,1092,1331$],
    [$x_+$],[$3213,573,1253$],[$3289,0,1010$],
    [$y_-$],[$star,1092,573$],[$star,1092,293$],
    [$y_+$],[$3300,573,752$],[$3294,0,1010$],
    [$z_-$],[$star,1557,573$],[$3310,1332,294$],
    [$z_+$],[$3312,1253,752$],[$3281,1009,1009$])
  #b([各取值由 $D$ 的凹性和在 $s<=2/3$ 上的单调性得到。例在 $P$ 的 $y_+$ 面，$y-a$ 落在 $[.595,.64]$，$y-x>=0$，$z-y<=.11$。故],[Concavity of $D$ and monotonicity for $s<=2/3$ give the entries. For example, at $y_+$ of $P$ we have $y-a in [.595,.64]$, $y-x>=0$ and $z-y<=.11$. Thus])
  $ g_y >= q(.3294-.2952)-.1010p >= .0004. $
  #b([每行代入后仅余关于 $p$ 的一次或二次式。$x$ 的两个界都递增，$z$ 的两个界都递减，$y$ 的界为仿射式。在相应区间端点代入即得严格符号。这里在 $P$ 上使用多项式的延拓，迭代中暂不要求三个叶端点有序。],[Substitution leaves affine or quadratic expressions in $p$. Both bounds for $x$ increase, both for $z$ decrease and those for $y$ are affine. Substitution at the interval ends gives the asserted signs. On $P$ we use the polynomial extension, so intermediate leaves need not be ordered.])

  #pagebreak()
  #top([05],[两个叶间距的严格比较],[Strict comparison of the leaf gaps])
  #b([记 $l=y-x$ 和 $r=z-y$。二者在 $p=0$ 附近具有相同的一阶项。以下不用渐近展开，直接考虑三个驻点方程的加权和],[Put $l=y-x$ and $r=z-y$. Their first-order terms at zero coincide. For a comparison over the whole interval, consider the weighted sum of three stationary equations])
  $ W=q g_x-(1+q^2)g_y+q g_z. $
  #b([令 $M(h,u,v)=-1+5(u+v)/4+3h/2$，并记],[Set $M(h,u,v)=-1+5(u+v)/4+3h/2$ and])
  $ K=(3q(x-a))/2+2q(x+y-1)+4(x+z-1)-M(a,x,y)-q. $
  #b([用第 3 节的界和 $3/4<=q<1$ 即知 $K>0$。例如前三项分别至少为 $0.46,0.60,1.72$，而 $M(a,x,y)+q<=2.3875$。],[The bounds in Section 3 and $3/4<=q<1$ give $K>0$. For example, the first three terms are at least $0.46,0.60,1.72$, respectively, while $M(a,x,y)+q<=2.3875$.])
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
  #top([06],[三次目标的精确余项],[Exact remainder of the cubic cost])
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

  #b([三个 $D_0$ 都非负，因为原叶间距至多 $0.93-0.64<1/2$，竞争间距至多 1。由 $q>=7/8$，所有 $s,t$ 均在 $[3/4,1]$ 中。],[All three $D_0$ are nonnegative since the original leaf gaps are at most $0.93-0.64<1/2$ and competing gaps are at most one. All weights $s,t$ belong to $[3/4,1]$ because $q>=7/8$.])

  #pagebreak()
  #top([07],[三角形上的二次增长估计],[Quadratic growth on a triangle])
  #b([*引理*　若 $0.18<=a<=0.225$、$0.64<=x<=0.93$、$9/16<=s,t<=1$，且 $s=1$ 或 $x>=3/4$，则对每个 $0<=b<=l<=1$ 都有],[*Lemma.* Suppose $0.18<=a<=0.225$, $0.64<=x<=0.93$ and $9/16<=s,t<=1$. Assume also $s=1$ or $x>=3/4$. For every $0<=b<=l<=1$,])
  $ B_(s,t)(a,x;b,l)>=(h^2+k^2)/100. $
  #b([*证明*　先把 $h,k$ 当作任意固定的实数。二次型的三个系数都是 $(b,l)$ 的仿射函数。利用],[*Proof.* First treat $h,k$ as arbitrary fixed real numbers. The three coefficients of the form are affine functions of $(b,l)$. Use])
  $ (b,l)=(1-l)(0,0)+(l-b)(0,1)+b(1,1). $
  #b([三个权重非负且和为 1。因此只需逐个顶点检查。下表列出可直接代入的下界。],[The weights are nonnegative and sum to one. It suffices to check the vertices. The following entries are lower bounds obtained by substitution.])
  #tab((1.4fr,1fr,1fr,1fr),[$(b,l)$],[$A_0$],[$B_0$],[$C_0$],
    [$(0,0), x>=3/4$],[$39/100$],[$0$],[$7/100$],
    [$(0,0), x<3/4$],[$7/10$],[$-11/75$],[$43/200$],
    [$(0,1)$],[$28/100$],[$28/100$],[$-1/8$],
    [$(1,1)$],[$1/100$],[$1/100$],[$0$])
  #b([第一行用 $(k-h)^2>=k^2/2-h^2$，第二行用 $(k-h)^2>=3k^2/4-3h^2$，第三行用 $(k-h)^2<=2(k^2+h^2)$。第四行直接成立。最后取回 $h=b-a$，$k=l-x$ 即证。],[In the first row use $(k-h)^2>=k^2/2-h^2$, in the second $(k-h)^2>=3k^2/4-3h^2$ and in the third $(k-h)^2<=2(k^2+h^2)$. The fourth is immediate. Finally specialize to $h=b-a$ and $k=l-x$.])
  #sub([外侧最优性],[Outer optimality])
  #b([由第 3 节，三个长段全部满足引理。对第 6 节恒等式求和时公共端点的平方项出现三次。代入 $g=0$ 并乘以 $p$，即得定理 B 的外侧不等式。除非四个坐标全部相同，损失严格为正。],[All three long intervals meet the lemma by Section 3. The squared hub displacement occurs three times in Section 6. Substituting $g=0$ and multiplying by $p$ proves the outer estimate of Theorem B. Equality of costs requires agreement of all four coordinates.])


  #pagebreak()
  #top([08],[排除内侧型与全局推论],[Excluding inner hubs])
  #b([本节使用两项前序估计，其 Lean 证明包含在复现包中。对任意有序位置，单边收益估计及第 XIII 篇的有理多项式证书分别给出],[We use two earlier estimates, with their Lean proofs included in the companion archive. For ordered sites the single-edge bound and the rational polynomial certificate of Paper XIII give])
  $ -3/20<=F(l,r)<=0, quad J_(19/50)^"in" > -30295/100000. $
  #b([由内侧目标关于 $p$ 的仿射性，令 $p_0=19/50$，则],[The inner objective is affine in $p$. Taking $p_0=19/50$ gives])
  $ J_p^"in"=J_(p_0)^"in"+(p_0-p)(F(x,z)-F(y,z)) $
  $ > -0.30295-0.15(p_0-p) = -0.35995+0.15p. $
  #b([取外侧试验点 $v=(.20,.68,.79,.86)$。代入第 2 节公式，二次式 $J_(p) (v)+.01+.35995-.15p$ 在 $[0,1/4]$ 递增，在 $p=1/4$ 处为 $-.0002406875$。由第 7 节，],[Use the outer trial $v=(.20,.68,.79,.86)$. Substitution into Section 2 gives a quadratic $J_(p) (v)+.01+.35995-.15p$, increasing on $[0,1/4]$ with value $-.0002406875$ at $1/4$. Section 7 now yields])
  $ J_(p) (w)+.01 <= J_(p) (v)+.01 < J_p^"in". $
  #b([乘以 $p$ 即得内侧布局的严格损失。于是定理 A 和 B 成立。第 XXIX 篇的解析解在重叠区间内也必与 $w(p)$ 相同。],[Multiplication by $p$ proves the strict inner penalty, completing Theorems A and B. The analytic solution of Paper XXIX therefore agrees with $w(p)$ on the overlap.])
  #sub([去掉共端点限制],[Unrestricted competitors])
  #b([第 XIII 篇证明 $0<p<=1/20000000$ 时所有全局最优解均有共端点。进一步，令 $theta$ 为第 12 节的两族交点。对任意 $0<p<1$，若有共端点布局全局最优，则由第 XIV 篇的严格支配结论，$p<=theta<1/4$。因此它必属于本文的唯一分支。],[Paper XIII proves that every global minimizer is a hub for $0<p<=1/20000000$. Let $theta$ be the switch in Section 12. For any $0<p<1$, a globally optimal hub forces $p<=theta<1/4$ by the strict comparison in Paper XIV. Thus every such optimizer belongs to our unique branch.])
  #note(b([这一必要条件没有给出共端点布局最后一次全局最优的精确概率。],[This necessary condition leaves the last probability of global hub optimality undetermined.]))

  #pagebreak()
  #top([09],[一个统一的多项式迭代],[A uniform polynomial iteration])
  #b([用公共端点位移的两倍与其余三项位移定义加权距离。对 $u,v in P$，记],[Double the displacement of the hub when taking the maximum norm. For $u,v in P$ write])
  $ R_0="diag"(2,1,1,1), quad d(u,v)=norm(R_(0) (u-v))_infinity. $
  #boxy([
    $ w_0=(.20,.72,.79,.86), quad w_(n+1)=Phi_(p) (w_n), $
    $ Phi_(p) (u)=u-Lambda g(p,u), quad Lambda="diag"(1/5,4/7,2/5,2/5). $
  ])
  #b([*定理 C*　$Phi_p$ 保持 $P$，在 $d$ 下的收缩系数至多为 $3/4$。每个固定步数的输出是 $p$ 的多项式。对 $u in P$，],[*Theorem C.* The map preserves $P$ and contracts $d$ by a factor at most $3/4$. For each fixed step count the output is polynomial in $p$. For $u in P$,])
  $ d(w_n,w(p)) <= 1/10 (3/4)^n, $
  $ d(u,w(p)) <= 4 d(u,Phi_(p) (u)). $
  #sub([精确割线公式],[Exact secant formula])
  #b([因为 $g$ 至多二次，$g(p,u)-g(p,v)=H(u-v)$，其中 $H$ 是 $J_p$ 在中点的海森矩阵。下列所有坐标均取中点值，令 $e(s)=1-3s/2$。],[Since $g$ has degree at most two in the sites, $g(p,u)-g(p,v)=H(u-v)$ with $H$ the Hessian of $J_p$ at the midpoint. Evaluate the following coefficients there, with $e(s)=1-3s/2$.])
  $ A=(1+q+q^2)(2-4a), quad B=q^2(4x-2), $
  $ M=q(4y-2), quad N=4z-2, $
  $ C=e(x-a), quad E=q e(y-a), quad F_0=q^2 e(z-a), $
  $ I=p e(y-x), quad J=p q e(z-x), quad K=p e(z-y). $
  #b([在对角阵 $(A,B,M,N)$ 上，按 $a x,a y,a z,x y,x z,y z$ 顺序加入权重 $C,E,F_0,I,J,K$ 的边拉普拉斯矩阵即得 $H$。每条边给两个对角元加权值，给两个交叉元减权值。],[Start with diagonal $(A,B,M,N)$. For pairs $a x,a y,a z,x y,x z,y z$ use weights $C,E,F_0,I,J,K$ respectively. Add each weight to both diagonals and subtract it from both off-diagonals of that pair. This gives $H$.])

  #pagebreak()
  #top([10],[收缩与不变性证明],[Contraction and invariance])
  #b([从 $P$ 的端点直接得到],[Substitution of the endpoints of $P$ gives])
  $ 2.5<=A<=3.84, quad .78<=M<=1.28, quad 1.16<=N<=1.72, $
  $ 0<=C<=.38, quad 0<=E<=.20, quad -.125<=F_0<=.16, $
  $ 0<=I,J,K<=1.1p, quad B+C/2>=.47, quad B+2.2p<=1.28. $
  #b([后两式分别用 $q^2>=9/16$ 和 $q^2<=1-7p/4$。在加权坐标中，割线矩阵为 $R_(0) (1-Lambda H)R_0^(-1)$，对角元非负。下表列出各行的对角元和其余项的绝对值之和。],[The last two bounds use $q^2>=9/16$ and $q^2<=1-7p/4$, respectively. The scaled secant matrix is $R_(0) (1-Lambda H)R_0^(-1)$. Its diagonal entries are nonnegative. The table gives each diagonal entry and the absolute sum off the diagonal.])
  #tab((.4fr,1.8fr,1.45fr),[],[$D_i$],[$S_i$],
    [$a$],[$1-(A+C+E+F_0)/5$],[$2(C+E+abs(F_0))/5$],
    [$x$],[$1-4(B+C+I+J)/7$],[$(4I+4J+2C)/7$],
    [$y$],[$1-2(M+E+I+K)/5$],[$(2I+2K+E)/5$],
    [$z$],[$1-2(N+F_0+J+K)/5$],[$(2J+2K+abs(F_0))/5$])
  #b([逐行代入得 $D_i+S_i<=3/4$。例如第二行的和为 $1-4(B+C/2)/7$。非负对角元说明每个输出坐标对自身输入单调不减。配合第 4 节面估计，可知每个输出都在其上下界之间。],[Each row satisfies $D_i+S_i<=3/4$. For instance the second sum is $1-4(B+C/2)/7$. The nonnegative diagonal makes each output nondecreasing in its own input. With Section 4 this traps every output between its two faces.])
  #b([因 $g(p,w)=0$，最优点是固定点。由 $d(w_0,w)<=.10$ 归纳即得迭代误差。三角不等式和收缩界给出残差估计。多项式性由递推式直接归纳。],[Stationarity makes the optimizer a fixed point. Iterate the contraction from $d(w_0,w)<=.10$. The triangle inequality gives the residual estimate, and polynomiality follows by induction.])
  #note(b([最小间距只涉及末两坐标，误差至多为坐标界的两倍。],[The error in the final gap is at most twice the coordinate bound.]))

  #pagebreak()
  #top([11],[能否由最优位置反推概率],[Recovering probability from position])
  #boxy([
    #b([*定理 D*　对 $p,r in (0,1/4]$，],[*Theorem D.* For $p,r in (0,1/4]$,])
    $ 1/20 abs(p-r)<=d(w(p),w(r))<=12/5 abs(p-r). $
  ])
  #b([*证明*　固定 $u=w(r)$，设 $m=1-p-r$，故 $1/2<=m<1$。将 $g(p,u)-g(r,u)$ 提取公因子 $p-r$，余下四项为],[*Proof.* Freeze $u=w(r)$ and set $m=1-p-r$, so $1/2<=m<1$. Factor $p-r$ out of $g(p,u)-g(r,u)$. The four remaining factors are])
  $ s_a=-L(a,y)-(1+m)L(a,z), $
  $ s_x=(1+m)t(x)-D(y-x)-m D(z-x), $
  $ s_y=-R(a,y)+D(y-x)-D(z-y), $
  $ s_z=-(1+m)D(z-a)+m D(z-x)+D(z-y). $
  #b([由有序性，所有自变量在 $[0,1]$，故 $0<=t<=1/2$，$0<=D<=1/3$。得到 $abs(s_a),abs(s_y),abs(s_z)<=3/2$，$s_x<=1$。关键是 $s_x>=1/6$。],[Ordering puts all arguments in $[0,1]$, so $0<=t<=1/2$ and $0<=D<=1/3$. Hence $abs(s_a),abs(s_y),abs(s_z)<=3/2$ and $s_x<=1$. The key lower bound is $s_x>=1/6$.])
  #tab((1.2fr,1fr,1fr,1fr),[],[$t(x)>=$],[$D(y-x)<=$],[$D(z-x)<=$],
    [$x<=.72$],[$.40$],[$.16$],[$.23$],
    [$x>=.72$],[$.295$],[$.093$],[$.177$])
  #b([由上表与 $Lambda$ 的步长，记 $e=d(Phi_(p) (u),Phi_(r) (u))$，则],[Using this table and the steps in $Lambda$, put $e=d(Phi_(p) (u),Phi_(r) (u))$. Then])
  $ 2/21 abs(p-r)<=e<=3/5 abs(p-r). $
  #b([设 $d_0=d(w(p),w(r))$。两点的固定点方程与收缩性给出 $abs(d_0-e)<=3d_0/4$，解出即得所述界。],[Put $d_0=d(w(p),w(r))$. The two fixed point equations and contraction give $abs(d_0-e)<=3d_0/4$. Rearrangement proves the claim.])

  #pagebreak()
  #top([12],[两类布局的竞争],[Competition between two families])
  #b([记共端点族为 $cal(H)$。对 $0<=c<=d$，$3d<=1+c$，取对称交叉布局],[Write $cal(H)$ for all hubs. For $0<=c<=d$ and $3d<=1+c$ consider the symmetric crossing layout])
  $ B(c,d)=((c,1-d),(c,1-c),(d,1-c)). $
  #b([记这些布局为 $cal(B)$。这里的参数域是限制条件的一部分。定义],[These layouts form $cal(B)$. The parameter restrictions are part of its definition. Put])
  $ U(p)=min_(v in cal(H) union cal(B)) E_(p) (v), quad V(p)=min_(v in "all layouts") E_(p) (v). $
  #sub([沿用的结论],[Inputs from Paper XIV])
  #b([第 XIV 篇证明存在唯一切换点 $theta$，其严格位于闭区间 $W$ 的内部，],[Paper XIV proves that the two family minima switch once, at a point $theta$ strictly inside])
  $ W=[0.222276269517,0.222276269518]. $
  #b([在 $(0,theta)$ 上共端点族的最小值较小，$(theta,1)$ 上交叉族的最小值较小。对于 $0<p<=1/2$，交叉族的最优参数唯一，且满足 $0<c<d$，$3d<1+c$，所以该布局没有共端点。这些输入对应包内的 SwitchAt、single\_switch、unique\_braid 和 strict\_braid。],[Hubs win on $(0,theta)$ and the crossing family wins on $(theta,1)$. For $0<p<=1/2$ its minimizing parameters are unique, with $0<c<d$ and $3d<1+c$. Thus the winning crossing layout has no hub. See SwitchAt, single\_switch, unique\_braid and strict\_braid in the archive.])
  #sub([定理 E　限制集合中的完整分类],[Theorem E. Restricted classification])
  #b([对 $0<p<=1/4$，在交点之前，获胜者恰为 $w(p)$ 的重排和镜像。在交点之后，仅交叉族的唯一最优参数获胜。交点处两者同时获胜。证明只需在每族中先取最小，再用上述严格比较。],[For $0<p<=1/4$, the winners before the switch are exactly the orbit of $w(p)$. After it, the unique optimal crossing parameters win. At the switch both win. This follows by minimizing within each family and applying the strict comparisons above.])
  #note(b([本节的完整分类仅对所定义的并集成立。],[The classification applies to this union of families.]))

  #pagebreak()
  #top([13],[交点处的斜率差],[A slope gap at the switch])
  #b([对任一固定外侧或交叉布局，记 $E_s=1/3+s f(s)$。第 XIV 篇给出 $f(s)=i+j s+k s^2$ 和 $k<=1$。其有理数证书还给出下列界。令],[For a fixed outer or crossing layout write $E_s=1/3+s f(s)$. Paper XIV gives $f(s)=i+j s+k s^2$ and $k<=1$. We use its rational bounds with])
  $ L(s)=-.34003956+.265(s-.22227627), $
  $ r=.22238, quad l=.22218, quad delta=1/5000000. $
  #b([在 $W$ 上两族的最优归一化代价均不超过 $L$。每个外侧布局满足 $f(r)>L(r)+delta$，每个交叉布局满足 $f(l)>L(l)+delta$。这些估计由 ref\_upper、lowerMarkHub 和 lowerMarkBraid 证明。],[Both normalized minima are at most $L$ on $W$. Every outer layout satisfies $f(r)>L(r)+delta$, every crossing layout $f(l)>L(l)+delta$. The proofs are ref\_upper, lowerMarkHub and lowerMarkBraid.])
  #sub([固定布局的导数],[Derivatives with sites fixed])
  #b([设 $p in W$。用 $H_(p) (s),B_(p) (s)$ 分别记在 $p$ 的两族最优布局固定后，在 $s$ 处的归一化代价。则],[For $p in W$ freeze each family optimizer at $p$. Write $H_(p) (s),B_(p) (s)$ for their normalized costs at $s$. Then])
  #boxy([$ (H_p)'(p)>1067/4000, quad (B_p)'(p)<1053/4000. $])
  #b([例如若第一式不成立，令 $d=r-p<=.000105$，则由精确二次展开],[Indeed if the first fails, put $d=r-p<=.000105$. Exact quadratic expansion gives])
  $ H_(p) (r)-L(r)<=.00175d+d^2<delta. $
  #b([这与右侧证书矛盾。第二式同理，取 $d=p-l$。在 $p=theta$ 时两个归一化值相等，故原始代价的导数之差严格大于 $theta(14/4000)>7/10000$。],[This contradicts the right certificate. Use $d=p-l$ for the second bound. At $p=theta$ the normalized values agree, so the original cost derivatives differ by more than $theta(14/4000)>7/10000$.])

  #pagebreak()
  #top([14],[不可导性与全局二择一],[A corner and two global alternatives])
  #b([*定理 F*　$U$ 在 $theta$ 处不可导。更一般地，若函数 $A<=U$ 且 $A(theta)=U(theta)$，则 $A$ 在该点不可导。],[*Theorem F.* The function $U$ is nondifferentiable at $theta$. More generally, any $A<=U$ touching $U$ at $theta$ is nondifferentiable there.])
  #b([*证明*　冻结交点处两种获胜布局。各自的原始代价减去 $A$ 后，在交点均取极小值零。若 $A$ 可导，两条曲线在该点的导数都必须等于 $A'(theta)$，与第 13 节矛盾。],[*Proof.* Freeze the two winning layouts at the switch. Subtracting $A$ from each cost gives a minimum of zero there. Differentiability would force both derivatives to equal $A'(theta)$, contrary to Section 13.])
  #sub([有限距离的损失],[Finite separation])
  #b([若 $p<q$ 都在 $W$ 内，令 $h=q-p$。对 $H_q$ 在 $q$ 展开，对 $B_p$ 在 $p$ 展开。用 $k<=1$ 得],[For $p<q$ in $W$ set $h=q-p$. Expand $H_q$ at $q$ and $B_p$ at $p$. Since $k<=1$,])
  $ (H_q-B_p)(q)-(H_q-B_p)(p) $
  $ >.0035h-2h^2>.0034h. $
  #b([令 $q=theta$ 或 $p=theta$，用交点的最优性及 $W$ 下端大于 $.21$，得到在 $s in W$ 且 $s!=theta$ 时，败方任意布局的原始代价超过 $U(s)+.0007 abs(s-theta)$。],[Set $q=theta$ or $p=theta$. Optimality at the switch and $min W>.21$ imply that for $s in W$, $s!=theta$, every losing layout costs more than $U(s)+.0007 abs(s-theta)$.])
  #sub([全局二择一],[Global alternative])
  #b([若 $V(theta)=U(theta)$，两类同时全局最优，且定理 F 适用于 $V$。若严格小于，取交点处的任一全局最优布局并固定。它在某邻域内仍严格胜过整个并集，因为竞争集紧，代价联合连续。于是该邻域内每个全局最优布局都在并集之外。],[If $V(theta)=U(theta)$ both families win globally and Theorem F applies to $V$. Otherwise fix a global winner at $theta$. It beats the whole union on a neighborhood by compactness of the competitors and joint continuity of cost. All global winners there lie outside the union.])

  #sub([第 XV 篇已确定实际情形],[Resolution by Paper XV])
  #b([第 XV 篇在交点给出一个非对称布局，比两族最优值低超过 $0.000011$。故后一种情形成立。该篇还证明共端点最后全局最优的概率严格小于 $0.163550351077$。这里引用该篇单独核验的结果。],[Paper XV exhibits an asymmetric layout beating both minima by more than $0.000011$ at the switch. The second case therefore holds. The last probability of global hub optimality lies strictly below $0.163550351077$. These inputs use the separate verification in Paper XV.])

  #pagebreak()
  #top([15],[交点处的精确包围],[Enclosure at the switch])
  #b([取固定有理向量 $u$，四个分量的分母均为 $10^15$，分子依次为],[Use a rational vector $u$ with common denominator $10^15$ and successive numerators])
  $ 200974871425127, quad 684668240886958, $
  $ 786523356201462, quad 858560979759957. $
  #b([有 $u in P$。将它代入第 9 节的迭代式，四个加权残差均为 $p$ 的至多二次多项式。对整个 $W$，Lean 用端点约束及非负平方得到],[We have $u in P$. Substitution into Section 9 gives four weighted residuals of degree at most two in $p$. Using endpoint bounds and nonnegative squares, Lean proves on all of $W$ that])
  $ d(u,Phi_(p) (u))<=1/(4 dot 10^12), quad d(u,w(p))<=10^(-12). $
  #b([因此首页四个十位小数在整个 $W$ 上都正确，末间距舍入为 $0.0720376236$。独立程序对每项残差取左、中、右三个值 $a,b,c$，检查二次伯恩斯坦系数 $a,2b-(a+c)/2,c$ 的绝对值即可。],[The four rounded coordinates on the title page therefore hold throughout $W$, and the last gap rounds to $0.0720376236$. Independently, evaluate each residual at the left, middle and right points to get $a,b,c$. Check the absolute values of the Bernstein coefficients $a,2b-(a+c)/2,c$.])
  #sub([其他概率的共端点最优解],[Other optimal hubs])
  #tab((.7fr,1fr,1fr,1fr,1fr,1fr),[$p$],[$a$],[$x$],[$y$],[$z$],[$rho$],
    [$1/8$],[.204973],[.731543],[.791384],[.838385],[.047001],
    [$1/5$],[.202055],[.695400],[.787980],[.854710],[.066730],
    [$9/40$],[.200836],[.683356],[.786331],[.859005],[.072675],
    [$1/4$],[.199495],[.671316],[.784413],[.862836],[.078423])
  #note(b([表中各行由独立程序生成，并由有理数残差复核。Lean 直接证明交点区间的十位舍入与通用误差界。交点之后，表列布局已输给交叉族。],[The separate script verifies these rows by rational residuals. Lean directly checks ten-place rounding on the switch window and the general error bounds. After the switch the displayed hubs lose to the crossing family.]))

  #pagebreak()
  #top([16],[证明索引与文献],[Proof index and references])
  #b([Lean 4.19.0 与 Mathlib v4.19.0。完整重建 203 个模块，其中 27 个为本篇新增。421 条公理报告涵盖 406 个不同声明，仅用三项标准公理。],[Lean 4.19.0 and Mathlib v4.19.0. The rebuild covers 203 modules, 27 new to this paper. The 421 axiom reports cover 406 distinct declarations and use only the three standard axioms.])
  #tab((1fr,2.3fr),b([结论],[Claim]),b([模块],[Modules]),
    [A, B],[Existence30, Triangle30, Growth30, Classify30, GapOrder30],
    [C],[Secant30, Invariant30, Iterate30, Polynomial30],
    [D],[Motion30, Inverse30],
    [E],[Contest30, ContinuationMain],
    [F],[Prices30, Corner30, Separation30, Alternative30],
    [$W$],[Window30])
  #b([在解压目录中执行以下命令。完整说明、校验和及日志随稿提供。],[Run these commands in the extracted directory. The archive includes instructions, checksums and a build log.])
  #block(width:100%,fill:rgb("#edf6f5"),inset:10pt,{set text(size:10.2pt);raw("lake exe cache get\nlake env python3 verify.py --jobs 4 --build-dir .proof\npython3 checks/audit.py",block:true)})
  #sub([本系列前序工作 · Zijia Zhang, 2026],[Earlier papers in this series · Zijia Zhang, 2026])
  #block(width:100%,{
    set text(size:11.4pt)
    set par(leading:.45em)
    [#link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/papers/13.md",text(fill:teal)[XIII]) #h(4pt) #b([三条随机捷径的共端点结构何时失效？],[When do three stochastic shortcuts lose their common endpoint?])

    #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/papers/14.md",text(fill:teal)[XIV]) #h(4pt) #b([三条随机捷径的单次交叉与最优四点间距。],[A single switch between hub and crossing layouts for three stochastic shortcuts.])

    #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/papers/15.md",text(fill:teal)[XV]) #h(4pt) #b([三条随机捷径的对称性破缺与共端点上界。],[Symmetry breaking and a hub bound for three stochastic shortcuts.])

    #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/beb169051bfaefa747146eae0fecc954e870e576/disk",text(fill:teal)[XXIX]) #h(4pt) #b([三条随机捷径共端点最优布局的解析展开与稳定性。],[Analytic expansion and stability of optimal hubs for three stochastic shortcuts.])]
  })
  #note(b([Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化、计算及双语写作。工作稿未经同行评审，不主张优先权。],[Zijia Zhang initiated and directed this work. ChatGPT assisted with derivations, formalization, computation and bilingual drafting. Working manuscript without peer review or a priority claim.]))
  ]
}
