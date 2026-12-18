#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三条随机捷径的概率差异与共端点布局的排除],[When unequal opening probabilities rule out every hub on a path])
  set document(title:if zh {"三条随机捷径的概率差异与共端点布局的排除"} else {"When unequal opening probabilities rule out every hub on a path"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXXII  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 18 日],[WORKING MANUSCRIPT   /   18 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(14.8pt,14.9pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(1em,.8em),justify:true,spacing:.94em)
  show math.equation.where(block:true): set block(above:1em,below:1em)
  let sub(c,e)=block(above:14pt,below:8pt,inset:(top:6pt,bottom:4pt),sans(b(c,e),sz:12.7pt))
  let top(i,c,e) = block(above:0pt,below:14pt, [#sans(i,sz:17pt)#h(12pt)#sans(b(c,e),sz:17.4pt,color:deep)])
  let boxy(it)=block(width:100%,fill:rgb("#edf6f5"),stroke:(left:2.4pt+teal),inset:(x:12pt,y:10pt),above:12pt,below:12pt,it)
  let tab(n,..items) = block(width:100%,above:12pt,below:12pt,{
    set text(size:b(12.4pt,12.6pt))
    table(columns:n,inset:8pt,align:center+horizon,stroke:(x,y)=>(bottom:.45pt+linecol),fill:(x,y)=>if y==0 {rgb("#e1f0ee")},..items)
  })
  let note(body)=block(above:7pt,below:10pt,inset:(top:7pt),text(size:b(11.8pt,12pt),fill:teal,body))
  let code(body)=text(font:"DejaVu Sans Mono",size:11.1pt,fill:teal,body)
  let repo="https://github.com/zzj1108/stochastic-shortcuts-on-a-path/"
  let prior(n)=link(repo+"blob/main/papers/"+n+".md",text(fill:teal,b([第 #n 篇],[Paper #n])))
  [
  #sans(b([组合数学  /  网络优化   ·   第 32 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 32]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,21.4pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
  #b([在单位路径上，三条捷径独立开通。我们给出一个有理数 $P$。只要三条概率中最小值不超过 $P$、最大值不低于 $P$，且极差至多 $10^(-10)$，所有全局最优布局都没有公共端点。证明允许三条捷径的端点自由移动，并给出一个固定布局相对整个共端点类的严格优势。],[Three independent shortcuts open on a unit path. We specify a rational anchor $P$. If the minimum and maximum opening probabilities bracket $P$ and differ by at most $10^(-10)$, every global minimizer has no common endpoint. A single explicit competitor beats the entire hub class, even after all endpoints are reoptimized.])
  #boxy[
  $ P = 0.163550351076339787979308972494. $
  #b([基准值的每一位都参与精确有理数运算。],[All displayed digits of the anchor are exact.])
  ]
  #align(center,image("layouts.svg",width:96%))
  #note(b([图 1　两组有理数布局。蓝、橙、绿依次表示最低、最高和居中的开通概率。弧线交叉处不能换乘。],[Figure 1. Rational layouts on a common scale. Blue, orange and green carry the lowest, highest and intermediate probabilities. Arc crossings create no junctions.]))
  #b([我们还证明一个固定平均概率的胜负反转。等概率时，图中的 $H$ 优于 $W$。在明确给出的同均值扰动下，$W$ 优于每个共端点布局。证明独立于 #prior("31") 的临界概率分类。],[We also prove a reversal at fixed mean. For a specified range of equal rates, $H$ beats $W$. Under explicit mean-preserving perturbations, $W$ beats every hub. The argument is independent of the transition classification in #prior("31").])
  #pagebreak()
  #top([1],[模型与主定理],[Model and main theorem])
  #b([在 $[0,1]$ 上，预先选择三对端点 $u_i=(a_i,b_i)$，其中 $0<=a_i<=b_i<=1$。允许零长度、重复和共用端点。沿路径以通常距离行走，开通的捷径可免费双向通行。设 $D_S (u)$ 是恰好集合 $S$ 开通时，两个独立均匀点间的最短距离期望。],[Choose three labelled pairs $u_i=(a_i,b_i)$ with $0<=a_i<=b_i<=1$ on the unit interval. Repeated endpoints, repeated pairs and loops are allowed. Walking costs ordinary length. Each open shortcut is free in both directions. Write $D_S (u)$ for the mean shortest distance between independent uniform points when exactly $S$ opens.])
  $ F_u (pi)=sum_(S subset.eq {0,1,2}) D_S (u) ∏_(i in S) pi_i ∏_(j in {0,1,2} ∖ S)(1-pi_j). $
  #b([目标为最小化 $F_u$。若有一点同时是三条捷径的端点，则称 $u$ 为共端点布局。记其全体为 $cal(H)$。标签可预先按概率排序。为便于比较，令 $pi=(p,q,r)$ 且 $p<=r<=q$，极差为 $t=q-p$。],[We minimize $F_u$. A hub is a layout with one point incident to all three shortcuts. Let $cal(H)$ be the set of hubs. We number labels so $pi=(p,q,r)$ with $p<=r<=q$, and put $t=q-p$. The numbering still allows every assignment of probabilities to a competing layout.])
  #boxy[
  #sans(b([定理 1　统一排除界],[Theorem 1. A uniform bound]))
  #v(5pt)
  #b([若 $p<=P<=q$ 且 $t<=10^(-10)$，则对第 2 节的固定布局 $W$ 和每个 $u in cal(H)$，有],[Suppose $p<=P<=q$ and $t<=10^(-10)$. For the fixed $W$ of Section 2 and every $u in cal(H)$,])
  $ F_u (pi)-F_W (pi) >= 10^(-34)+16 dot 10^(-6)t . $
  #b([全局最优布局存在，且无一是共端点布局。],[A global minimizer exists and no global minimizer is a hub.])
  ]
  #sub([怎样理解这个区间],[Reading the interval])
  #b([各概率可以分居 $P$ 两侧，也可以有一个或多个恰好等于 $P$。定理包含 $t=0$ 的情形，此时三者必须都等于 $P$。它没有确定非共端点布局之间的优劣，也没有给出最大的有效极差。],[One or more probabilities may equal $P$. The case $t=0$ forces all three to equal $P$. The theorem leaves the identity of the best non-hub open. The width is a sufficient bound and we do not claim it is maximal.])
  #b([取 $p=P-3 dot 10^(-12)$，$q=r=P$。即使重新选择共端点及三个其余端点，成本仍至少比 $W$ 高 $4.8 dot 10^(-17)$。下一节比较同一均值下的等概率情形。],[For example, take $p=P-3 dot 10^(-12)$ and $q=r=P$. Even after moving the hub and its three other endpoints, the excess cost over $W$ is at least $4.8 dot 10^(-17)$. We compare this with equal rates at the same mean.])
  #pagebreak()
  #top([2],[固定平均概率下的反转],[A reversal at fixed mean])
  #b([每组四个坐标依次记为 $a<b<c<d$。令 $H=(a b,a c,a d)$，$W=(a c,a d,b d)$。这里的 $a b$ 表示端点对。下表每个整数均需除以 $10^42$，两种布局分别使用自己的坐标。],[In each row group let $a<b<c<d$. Set $H=(a b,a c,a d)$ and $W=(a c,a d,b d)$, where $a b$ denotes an endpoint pair. Each layout uses its own coordinates. Divide every integer by $10^42$.])
  #tab((1fr,5fr),[Site],[Numerator],
  [H · a],code([203612680738687579983861631063762451420278]),
  [H · b],code([712958850591109563564409608664694143405426]),
  [H · c],code([789916212726711760712193891452650830455637]),
  [H · d],code([847490694434589550169281234679571418386983]),
  [W · a],code([186377319044580920269392109441790092856411]),
  [W · b],code([251513821076411225157411577706726711631249]),
  [W · c],code([715191540902373740345576409986876711702449]),
  [W · d],code([822933280090547725874244952771668293126403]))
  #sans(b([定理 2　同均值比较],[Theorem 2. Equal-mean comparison]))
  #v(5pt)
  #b([令 $10^(-30)<=h$，$3h<=10^(-10)$，$m=P-h$。当三条概率均为 $m$ 时，],[Let $10^(-30)<=h$, $3h<=10^(-10)$, and $m=P-h$. At the uniform vector,])
  $ F_H (m,m,m)+h/10000 <= F_W (m,m,m). $
  #b([保持均值 $m$，若 $3h<=t<=10^(-10)$，则定理 1 成立。这一范围非空，比如取 $(P-3h,P,P)$。],[At the same mean $m$, every vector with $3h<=t<=10^(-10)$ satisfies Theorem 1. The vector $(P-3h,P,P)$ realizes the lower endpoint.])
  #sub([证明的几何部分],[The geometric step])
  #b([因为 $p<=m<P$ 且 $3m=p+q+r<=3q-t$，所以 $q>=m+t/3>=P$。等概率时的不等式将在第 7 节证明。这一比较并未断言 $H$ 在等概率时全局最优。],[We have $p<=m<P$ and $3m=p+q+r<=3q-t$, hence $q>=m+t/3>=P$. Section 7 proves the equal-rate inequality. We make no assertion that $H$ is a global optimizer at equal rates.])
  #pagebreak()
  #top([3],[八种开通状态的精确代价],[Exact costs of the eight states])
  #b([设 $g(i,j)$ 为只开通一条端点为 $i<=j$ 的捷径时，平均距离相对直线路径的变化量。令 $s=j-i$。沿用单边积分公式及 #prior("16") 的交叉双边公式，得到],[Let $g(i,j)$ be the change in average distance when only the shortcut from $i$ to $j$ opens, where $i<=j$ and $s=j-i$. We use the single-edge integral and the crossing-pair identity of #prior("16"). They give])
  $ g(i,j)=-s(1-s)/2-s^3/12+s(i+j-1)^2/2. $
  #b([简写 $g_(i j)=g(i,j)$。下表给出 $D_S-1/3$。状态用开通边的标签串表示，编号从 0 开始，同行两列使用各自的坐标。],[Write $g_(i j)=g(i,j)$. The table gives $D_S-1/3$, with labels starting at 0. Each column uses its own coordinates.])
  #tab((.75fr,1.8fr,2.2fr),[$S$],[$H$],[$W$],
    [$emptyset$],[0],[0],
    [0],[$g_(a b)$],[$g_(a c)$],
    [1],[$g_(a c)$],[$g_(a d)$],
    [2],[$g_(a d)$],[$g_(b d)$],
    [01],[$g_(a b)+g_(b c)$],[$g_(a c)+g_(c d)$],
    [02],[$g_(a b)+g_(b d)$],[$g_(a c)+g_(c d)+v L$],
    [12],[$g_(a c)+g_(c d)$],[$g_(b d)+g_(a b)$],
    [012],[$g_(a b)+g_(b c)+g_(c d)$],[$g_(a b)+g_(b c)+g_(c d)$])
  #b([在 $W$ 列令 $v=b-a$。由坐标直接得 $0<v<=min(c-b,d-c)$，因此交叉双边修正项使用下式。],[In column $W$ put $v=b-a$. The listed coordinates give $0<v<=min(c-b,d-c)$, so the correction for the crossing pair uses the following branch.])
  $ 12L &= -12a c-12a d+24a+3c^2+6c d-3c v-12c \
        &quad -9d^2+3d v+12d+9v^2-6v. $
  #b([一组开通捷径将所有涉及的端点连为一体时，可用连接相邻端点的零代价链等价替换，逐段相加。交叉状态 02 的两条边互不相连，因此需要单独处理。],[When the active edges connect all their endpoints, they may be replaced by a zero-cost chain through those points in order. The consecutive corrections add. The two edges in state 02 of $W$ are disconnected, which explains the extra term.])
  #pagebreak()
  #top([4],[概率扰动与方向导数],[Perturbations and slopes])
  #b([记 $F_u^0=F_u (P,P,P)$，$x=p-P$，$y=q-P$，$z=r-P$。对任一布局令 $(A_u,B_u,C_u)$ 为三个概率在基准处的偏导数。例如],[Write $F_u^0=F_u (P,P,P)$, $x=p-P$, $y=q-P$ and $z=r-P$. Denote the three probability derivatives at the anchor by $(A_u,B_u,C_u)$. For instance,])
  $ A_u &=(1-P)^2(D_0-D_emptyset) + P^2(D_(012)-D_(12)) \
        &quad +P(1-P)(D_(01)-D_1 + D_(02)-D_2). $
  #b([同理交换标签得到另外两项。每个偏导数都是四个成本差的凸组合，绝对值至多为 1。设 $ell_u=A_u x+B_u y+C_u z$。由多重仿射性，只要三项偏移绝对值至多为 $t$ 且概率合法，就有],[The other derivatives follow by permuting labels. Each is a convex combination of four differences of costs in $[0,1]$, so its magnitude is at most one. Put $ell_u=A_u x+B_u y+C_u z$. For valid probabilities with all shifts bounded by $t$ in magnitude, multi-affinity gives])
  $ F_u (pi)=F_u^0+ell_u+R_u, quad |R_u|<=6t^2. $
  #b([将余项写成 $x y,x z,y z$ 乘以对应的二阶混合差分。第一项在第三概率为 $P+z$ 处取值，其余两项在基准处取值，因而三次项只计算一次。每个混合差分的绝对值至多为 2。],[Use the three mixed differences with factors $x y,x z,y z$. Evaluate the first at third probability $P+z$ and the others at the anchor. This counts the cubic once. Each mixed difference has absolute value at most two.])
  #sub([有理数界],[Rational bounds])
  #b([将第 3 节的表代入得到以下精确界。令 $Delta_0=F_H^0-F_W^0$，$J_u=A_u+B_u+C_u$。],[Substitute Section 3 into the expectation and slopes. For $Delta_0=F_H^0-F_W^0$ and $J_u=A_u+B_u+C_u$ one obtains])
  $ 4 dot 10^(-34)<=Delta_0<=5 dot 10^(-34), quad J_H-J_W>=646 dot 10^(-6). $
  #b([以 $10^(-6)$ 为单位，$H$ 的三个偏导数都在 $[-102818,-102328]$ 中，而 $W$ 满足],[In units of $10^(-6)$, each derivative of $H$ lies in $[-102818,-102328]$, while $W$ satisfies])
  $ 10^6 A_W>=-102289, quad 10^6 B_W<=-103795, $
  $ -102330<=10^6 C_W<=-102329. $
  #note(b([这些是外向放宽的界。精确有理数见 Numbers32.lean。],[These bounds are rounded outwards. Numbers32.lean gives the exact fractions.]))
  #pagebreak()
  #top([5],[允许端点重新优化],[Allowing the endpoints to move])
  #b([令 $H_★$ 为等概率 $P$ 下在共端点类中最优的有序布局。应用 #prior("30") 的定量分类，适用条件为 $0<P<=1/4$。对于任何共端点布局 $u$，或者 $F_u^0>F_(H_★)^0+P/100$，或者经反射及重排后是外侧共端点布局，且],[Let $H_★$ be the optimal ordered hub at equal rates $P$. The quantitative dichotomy of #prior("30") applies since $0<P<=1/4$. Each hub $u$ either satisfies $F_u^0>F_(H_★)^0+P/100$ or, after reflection and relabelling, has an outer hub and satisfies])
  $ F_u^0-F_(H_★)^0 >= P/100 (3 delta_a^2 +delta_b^2 +delta_c^2 +delta_d^2) >= 0.0016 D^2. $
  #b([这里 $delta$ 表示相对于 $H_★$ 的四个坐标偏移，$D$ 为其最大绝对值。内侧共端点情形由第一项覆盖。],[The four displacements $delta$ are measured from $H_★$ and $D$ is their maximum absolute value. The first case covers inner hubs.])
  #sub([给最优坐标定位],[Locating the optimizer])
  #b([写 $f=(F_H^0-1/3)/P$，此处把 $H$ 的四个坐标视为变量。用第 3 节对共端点结构的公式，可写成],[Treat the four outer-hub coordinates as variables. With $f=(F_H^0-1/3)/P$, the hub column gives])
  $ f=g_(a b)+(1-P)g_(a c)+(1-P)^2 g_(a d)
      +P(g_(b c)+(1-P)g_(b d)+g_(c d)). $
  #b([第 30 篇的映射 $T(X)=X-"diag"(1/5,4/7,2/5,2/5)nabla f(X)$，在加权范数 $max(2|a|,|b|,|c|,|d|)$ 下收缩率至多为 $3/4$。本篇对 $H$ 的有理坐标检查了适用区域和残差 $norm(T(H)-H)<=10^(-36)/4$。故每个坐标的误差至多 $epsilon=10^(-36)$。],[The map $T(X)=X-"diag"(1/5,4/7,2/5,2/5)nabla f(X)$ of Paper 30 contracts by at most $3/4$ in the norm $max(2|a|,|b|,|c|,|d|)$. The rational point $H$ lies in its certified block and satisfies $norm(T(H)-H)<=10^(-36)/4$. Thus each coordinate error is at most $epsilon=10^(-36)$.])
  #sub([从坐标到成本],[From coordinates to cost])
  #b([每个端点移动至多 $rho$ 时，沿原最短路在每条使用的捷径两端各补一小段，再交换新旧布局。最短路可取为每条边至多用一次，因此各状态成本变化至多 $6rho$，各偏导数变化至多 $12rho$。于是],[Move each endpoint by at most $rho$. Follow a shortest route with a detour at each end of every shortcut used, then interchange the two layouts. A shortest route need use each edge at most once. Each state cost changes by at most $6rho$ and each derivative by at most $12rho$. Hence])
  $ F_(H_★)^0 - F_W^0 >= Delta_0-6epsilon >= 10^(-34). $
  #note(b([相应的形式化结果为 hub_dichotomy30、residual30、center_close 与 anchor_advantage。],[The relevant formal statements are hub_dichotomy30, residual30, center_close and anchor_advantage.]))
  #pagebreak()
  #top([6],[排除所有共端点布局],[Proof of the exclusion bound])
  #b([先处理第 5 节中基准代价较高的情形。由第 4 节的界，$F_u-F_W$ 至少为 $P/100-6t-12t^2$，已强于定理 1。另一种情形下，将 $u$ 反射并重排至与 $H_★$ 对齐。每个端点距 $H$ 的对应坐标至多为 $D+epsilon$。],[In the first case of Section 5, the bounds in Section 4 give $F_u-F_W >=P/100-6t-12t^2$, which suffices. Otherwise align $u$ with $H_★$ by reflection and relabelling. Each endpoint is within $D+epsilon$ of the corresponding coordinate of $H$.])
  #b([将三个偏导按原标签放回。每个偏导都在第 4 节给出的同一区间内，允许两端各放宽 $e=12(D+epsilon)$。反射不改变成本。令 $alpha=10^(-6)$。由 $x<=0<=y$ 及 $x<=z<=y$，得到],[Restore the original labels. All three derivatives lie in the same hub interval from Section 4 enlarged by $e=12(D+epsilon)$ on both sides. Reflection preserves costs. Set $alpha=10^(-6)$. Since $x<=0<=y$ and $x<=z<=y$,])
  $ (A_u-A_W)x &>=(-39alpha+e)x, \
     (B_u-B_W)y &>=(977alpha-e)y, \
     (C_u-C_W)z &>=-489alpha y + 2alpha x-e t. $
  #b([最后一行对 $z$ 分正负，分别使用下界和上界。求和并用 $t=y-x$ 得 $ell_u-ell_W>=37alpha t-3e t$。加入两份余项和第 5 节的代价下界，得到],[For the last line use the lower endpoint if $z>=0$ and the upper endpoint otherwise. Summing and using $t=y-x$ gives $ell_u-ell_W>=37alpha t-3e t$. Include the two remainders and the cost bound of Section 5. Then])
  $ F_u-F_W &>= 10^(-34)+(37alpha-36epsilon)t \
      &quad + 0.0016 D^2-36D t-12t^2 \
      &>= 10^(-34)+(37alpha-36epsilon)t -202512t^2. $
  #b([第二行不等式由 $0.0016(D-11250t)^2>=0$ 得到。这一步对任意 $D$ 同时成立，因而已经包含重新优化端点所能得到的全部收益。由 $t<=10^(-10)$ 得所需界。每个状态成本连续，布局空间紧致，所以全局极小值可达。由于 $W$ 可行，定理 1 得证。],[The last bound follows from $0.0016(D-11250t)^2>=0$. This inequality holds for every displacement simultaneously, allowing complete reoptimization. Now use $t<=10^(-10)$. The state costs are continuous on the compact layout space, so the minimum is attained. Feasibility of $W$ completes Theorem 1.])
  #boxy[
  #b([关键在于两种变化量的阶数。位置移动带来的额外一阶收益至多为 $36 D t$，等概率下则要付出至少 $0.0016D^2$。两者相抵后，重新优化最多抵消 $202500 t^2$ 的优势。],[The cost of moving is at least $0.0016D^2$ at equal rates. Its potential first-order benefit under perturbation is at most $36D t$. Balancing the two can reduce the margin by at most $202500t^2$.])
  ]
  #pagebreak()
  #top([7],[等概率比较与复现],[Uniform comparison and verification])
  #b([设 $m=P-h$。将第 4 节展开式用于 $(-h,-h,-h)$，再用两份余项的绝对值界，得到],[Put $m=P-h$. Use Section 4 with shifts $(-h,-h,-h)$, and bound both remainders. This yields])
  $ F_W (m,m,m)-F_H (m,m,m) \
    >= -5 dot 10^(-34) +646 dot 10^(-6) h-12 h^2 >= h/10000. $
  #b([最后一步用 $h>=10^(-30)$ 及 $h<=10^(-10)$。结合第 2 节的几何推导即证定理 2。],[The last step uses $h>=10^(-30)$ and $h<=10^(-10)$. The geometric step in Section 2 completes Theorem 2.])
  #sub([形式化核验],[Formal verification])
  #b([Lean 4.19.0 与 Mathlib v4.19.0。主文件为 #code([StraddleMain.lean])，命名空间为 #code([LimitPath.Spread32])。证明从原始路径距离和积分出发。第 31 篇仅提供寻找有理见证点的线索，全部不等式在本包内重新验证。],[Use Lean 4.19.0 with Mathlib v4.19.0. The root is #code([StraddleMain.lean]) in #code([LimitPath.Spread32]). The formal argument starts from path distances and integration. Paper 31 suggested where to look for the rational witnesses. All required inequalities are verified within this package.])
  #tab((1.1fr,2fr),[Lean],b([证明内容],[Statement]),
    code([w_scores]),b([交叉布局的精确状态成本],[Exact state costs for the crossing layout]),
    code([center_close]),b([共端点最优解的坐标误差],[Enclosure of the optimal hub]),
    code([all_hubs]),b([允许重新优化的统一下界],[Gap after reoptimization]),
    code([straddle]),b([定理 1 及全局最优解存在性],[Theorem 1 and existence]),
    code([fixed_mean]),b([定理 2 的同均值比较],[Theorem 2 at fixed mean]))
  #b([附带的 Python 脚本对 16 个状态成本独立复算。它先计算端点间最短路，再将源点与终点所在的小矩形按最短路仿射片裁剪，以有理数积分。全局排除由 Lean 证明。],[The accompanying Python audit recomputes 16 state costs. It solves shortest paths between endpoints and integrates the lower envelope on clipped rectangles using rational arithmetic. The global exclusion is proved in Lean.])
  #note(b([系列前作　#prior("16")（交叉区域）、#prior("30")（共端点稳定性）、#prior("31")（等概率相变）。Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。],[Earlier work in this series. #prior("16") on crossing geometry, #prior("30") on hub stability and #prior("31") on the equal-rate transition. Zijia Zhang initiated and directed the research. ChatGPT assisted with derivations, computation, formalization and bilingual writing. Unreviewed working paper without a priority claim.]))
  ]
}
