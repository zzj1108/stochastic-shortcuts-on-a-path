#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三条随机捷径在共同开通概率区间附近的全局最优布局],[Global minimizers for three stochastic shortcuts near an interval of equal rates])
  set document(title:if zh {"三条随机捷径在共同开通概率区间附近的全局最优布局"} else {"Global minimizers for three stochastic shortcuts near an interval of equal rates"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXXIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 18 日],[WORKING MANUSCRIPT   /   18 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(15.5pt,15.4pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(1.17em,1.0em),justify:true,spacing:1.08em)
  show math.equation.where(block:true): set block(above:1.12em,below:1.12em)
  let sub(c,e)=block(above:18pt,below:12pt,inset:(top:6pt,bottom:4pt),sans(b(c,e),sz:12.7pt))
  let top(i,c,e) = block(above:0pt,below:19pt, [#sans(i,sz:17pt)#h(12pt)#sans(b(c,e),sz:17.4pt,color:deep)])
  let boxy(it)=block(width:100%,fill:rgb("#edf6f5"),stroke:(left:2.4pt+teal),inset:(x:12pt,y:10pt),above:12pt,below:12pt,it)
  let tab(n,..items) = block(width:100%,above:12pt,below:12pt,{
    set text(size:b(13pt,13pt))
    table(columns:n,inset:9pt,align:center+horizon,stroke:(x,y)=>(bottom:.45pt+linecol),fill:(x,y)=>if y==0 {rgb("#e1f0ee")},..items)
  })
  let note(body)=block(above:7pt,below:10pt,inset:(top:7pt),text(size:b(12.6pt,12.8pt),fill:teal,body))
  let code(body)=text(font:"DejaVu Sans Mono",size:11.1pt,fill:teal,body)
  let repo="https://github.com/zzj1108/stochastic-shortcuts-on-a-path/"
  let prior(n)=link(repo+"blob/main/papers/"+n+".md",text(fill:teal,b([第 #n 篇],[Paper #n])))
  [
  #sans(b([组合数学  /  网络优化   ·   第 34 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 34]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
  #b([在单位路径上预先布置三条独立开通的免费捷径。我们证明，只要有某个 $r in [0.24,0.26]$ 使三条开通概率分别与 $r$ 相差不超过 $10^(-8)$，全局最优布局就由唯一一组标准坐标、镜像和等概率标签的置换完全决定。],[Consider three independently opening, zero-cost shortcuts on the unit path. If each opening probability lies within $10^(-8)$ of a common $r in [0.24,0.26]$, a unique canonical set of sites, reflection and permutations of tied labels describe every global minimizer.])
  #align(center,image("tube.svg",width:100%))
  #note(b([图 1　左图在任一参考值处放大横向波动。右图示例中 $A<B<C$，依次对应 $a c,b d,a d$。弧线交点不是站点。],[Figure 1. Magnified offsets from a common reference. In this example $A<B<C$ correspond respectively to $a c,b d,a d$. Crossings are not junctions.]))
  #boxy[#b([第 19 篇确定了等概率区间上的最优布局。第 33 篇处理四分之一附近的三维小立方体。本篇把三维分类沿整段区间延伸，允许的独立偏差扩大到原来的 1000 倍。],[Paper 19 treated an interval of equal rates. Paper 33 gave a three-dimensional classification near one quarter. We extend it along the full interval and increase the certified independent offset by a factor of 1000.])]
  #pagebreak()
  #top([1],[模型与定理],[Model and theorem])
  #b([布局 $u$ 由三个带编号的区间端点对构成，允许重合、退化与重复。沿单位路径行走按长度计费，开通的捷径双向免费。令 $D_S (u)$ 为开通集合恰为 $S$ 时，两个独立均匀点之间的平均最短距离。记 $I={0,1,2}$，定义],[A layout $u$ consists of three labelled endpoint pairs on the unit interval. Coincidences, loops and repetitions are allowed. Walking costs length and open edges are free in both directions. With exactly $S$ open, let $D_S (u)$ denote mean shortest distance between independent uniform points. For $I={0,1,2}$ put])
  $ F_u (p)=sum_(S subset.eq I) D_S (u) ∏_(i in S) p_i ∏_(i in I∖S) (1-p_i), quad V(p)=min_u F_u (p). $
  #b([最小值由连续性与紧致性取得。设 $epsilon=10^(-8)$，$J=[0.24,0.26]$，$bold(1)=(1,1,1)$。本文的概率区域为],[Continuity and compactness give attainment. Let $epsilon=10^(-8)$, $J=[0.24,0.26]$ and $bold(1)=(1,1,1)$. The probability region is])
  $ K=union_(r in J) {p:norm(p-r bold(1))_infinity<=epsilon}. $
  #sub([定理 1　布局与可微性],[Theorem 1. Layouts and differentiability])
  #b([同步重新编号使 $p_0<=p_2<=p_1$。对任意 $p in K$，存在唯一标准坐标 $X=(a,b,c,d)$，满足],[Simultaneously relabel so that $p_0<=p_2<=p_1$. For each $p in K$ there is a unique canonical point $X=(a,b,c,d)$ with])
  $ 0<a<b<c<d<1, quad b-a<d-c, $
  $ W(X)=((a,c),(a,d),(b,d)), quad F_(W(X)) (p)=V(p). $
  #b([所有最优解由镜像和等概率标签的置换得到。在上式概率区域定义中将 $<=$ 改为 $<$，得到下表中可微性结论的适用范围。],[All optima arise by reflection and exchanges of equal-rate labels. For the differentiability column below, replace $<=$ by $<$ in the definition of $K$.])
  #tab((1.25fr,1fr,1fr),b([开通概率],[Rates]),b([带编号解数],[Labelled optima]),b([最优值可微],[Differentiable]),
   b([两两不同],[All distinct]),[2],b([是],[Yes]),b([恰有两个相等],[One tied pair]),[4],b([否],[No]),b([全部相等],[All equal]),[12],b([否],[No]))
  #pagebreak()
  #top([2],[带误差的等概率比较],[Comparison with an equal-rate problem])
  #b([固定见证参数 $r in J$，记 $E_u=F_u (r bold(1))$。若布局 $u,v$ 的八个状态成本逐项相差至多 $B$，则按 #prior("33") 的条件期望比较法有],[Fix a witness $r in J$ and write $E_u=F_u (r bold(1))$. If all eight state costs of $u,v$ differ by at most $B$, conditional comparison as in #prior("33") yields])
  $ |(F_u-F_v)(p)-(F_u-F_v)(q)|<=6B norm(p-q)_infinity. $
  #b([依次改变三个概率，每步斜率绝对值至多 $2B$。可取 $B=1$。若各端点位移至多 $D$，最短路最多用三条捷径，给每条捷径的两端补上绕行段再作反向比较，可取 $B=6D$。因此，若 $u$ 在 $p$ 最优，每个竞争布局 $v$ 都满足],[Change rates one at a time. Each slope is bounded by $2B$. We can take $B=1$. If each endpoint moves at most $D$, attach a detour at either end of each of at most three edges on a shortest route and reverse the comparison to get $B=6D$. Thus if $u$ wins at $p$, every competitor $v$ satisfies])
  $ E_u-E_v<=6epsilon, quad E_u-E_v<=36epsilon D. $
  #sub([保留足够的定位精度],[Keeping enough precision])
  #b([第一个界小于 #prior("17") 的公共区间判据所允许的 $r(1-r)^2/20000$。故三个左端点都在三个右端点之前。反射使左端点组的跨度较小或相等。记排序后的六个端点为 $z_1,...,z_6$，并令],[The first bound is below the allowance $r(1-r)^2/20000$ in the overlap criterion of #prior("17"). All left endpoints precede all right endpoints. Reflect to make the left span no larger. Write the ordered endpoints as $z_1,...,z_6$ and set])
  $ C=10^(-6)(174771,281289,681191,832689), $
  $ C'=(C_1,C_1,C_2,C_3,C_4,C_4). $
  #b([这里站点从 1 编号，边从 0 编号。接下来用六种配对次序的有理证书，把近似最优的六端点布局限制在 $C'$ 附近。],[Site indices here start at one and edge indices at zero. Rational certificates for the six matching orders will localize the near-minimizer around $C'$.])
  #pagebreak()
  #top([3],[六种配对与误差预算],[Six matchings and the error allowance])
  #b([令 $S,T,U$ 分别为单开、双开和全开状态的成本之和。取 $H=192 dot 10^12$，并定义],[Let $S,T,U$ be the sums of the one-, two- and three-open state costs respectively. For $H=192 dot 10^12$, define])
  $ P_(x y)=H ((1-x)(1-y) S+((x+y)/2-x y) T+x y U). $
  #b([在 $[.24,.25]$ 和 $[.25,.26]$ 上，分别取 #prior("19") 的固定试探布局 $L,H'$。在端点 $l,h$ 组成的三对 $(l,l),(l,h),(h,h)$ 上，30 份证书和试探布局的精确代入给出],[On $[.24,.25]$ and $[.25,.26]$ use the fixed trials $L,H'$ of #prior("19"), respectively. At the three pairs $(l,l),(l,h),(h,h)$ of subinterval endpoints, 30 certificates and exact trial evaluation give])
  $ P_(x y)(u)-P_(x y)("trial") >= m - 1.35 dot 10^9. $
  #b([具体地，六种配对各用五个控制值。两种配对有 $m=10^(10)$，其余四种有],[Each of the six matchings uses five controls. Two have $m=10^(10)$. In the remaining four,])
  $ m=6 dot 10^12 norm(z-C')_2^2 + 2.5 dot 10^11 (z_2-z_1+z_6-z_5). $
  #b([用权重 $(1-t)^2,2t(1-t),t^2$ 插值，其中 $t=(r-l)/(h-l)$。在 $(r,r)$ 处，左端等于 $H(E_u-E_("trial"))/r$。于是],[Interpolate with weights $(1-t)^2,2t(1-t),t^2$, where $t=(r-l)/(h-l)$. At $(r,r)$ the left side is $H(E_u-E_("trial"))/r$. Hence])
  #boxy[$ m<=1.35 dot 10^9 + 6H epsilon /0.24 <= 1.40 dot 10^9. $]
  #b([排除两种配对。余下布局适当重新编号后为 $((a,c),(x,y),(b,d))$。于是 $norm(X-C)_2<=.0153$，$s=|x-a|$ 与 $t'=|y-d|$ 之和至多 $.0056$，并且 $d-c-(b-a)>=.04498-2(.0153)>.014$。],[This eliminates two matchings. The rest relabel to $((a,c),(x,y),(b,d))$. Thus $norm(X-C)_2<=.0153$, the sum of $s=|x-a|$ and $t'=|y-d|$ is at most $.0056$, and $d-c-(b-a)>=.04498-2(.0153)>.014$.])
  #pagebreak()
  #top([4],[端点合并与站点位移],[Merging endpoints and bounding motion])
  #b([仍取 $s=|x-a|$，本节以 $t=|y-d|$ 代替 $t'$。用 $W(X+s A+t B)$ 与分裂布局比较，位移向量如下。],[Write $s=|x-a|$ and now $t=|y-d|$. Compare the split layout with $W(X+s A+t B)$ using the following shifts.])
  #tab((1fr,2.5fr),b([条件],[Condition]),b([向量乘以 1000],[Vector multiplied by 1000]),
   [$x>=a$],[$1000A=(517,-256,-33,-21)$],[$x<=a$],[$1000A=(-576,159,-96,-22)$],
   [$y<=d$],[$1000B=(6,23,47,-456)$],[$y>=d$],[$1000B=(26,136,45,518)$])
  #b([四种符号组合下，等概率成本减少至少 $r(s+t)/1000$。这是对 #prior("19") 的滑动不等式在新范围上的重新核验。具体做法是先移动 $s A$，再移动 $t B$，将两次差分别提出因子 $r s$ 和 $r t$。剩余式对坐标至多二次，对 $r$ 也至多二次。对 $r$ 使用第 3 节的三个控制值，对坐标以 $C$ 为中心，按各自半径的积估计交叉项。八个精确证书见源码 SlideIIL34 至 SlideOOR34。],[In all four sign cases the equal-rate improvement is at least $r(s+t)/1000$. We recheck the slide inequalities of #prior("19") on the wider ranges. Move by $s A$, then $t B$, factoring out $r s$ and $r t$ respectively. The remaining expressions are at most quadratic in the coordinates and at most quadratic in $r$. Use three controls in $r$ as in Section 3 and bound mixed terms about $C$ by products of radii. The eight exact certificates are in SlideIIL34 through SlideOOR34.])
  #b([端点位移至多 $2(s+t)$。第 2 节给出的误差至多 $72epsilon(s+t)$。由 $.24/1000>72epsilon$，最优性迫使 $s=t=0$。],[Endpoint motion is at most $2(s+t)$. The error in Section 2 is at most $72epsilon(s+t)$. Since $.24/1000>72epsilon$, optimality forces $s=t=0$.])
  #sub([与等概率最优坐标比较],[Comparison with the equal-rate optimum])
  #b([令 $Y$ 为 $r$ 下的标准最优点。由第 19 篇的位移界，$norm(Y-C)_infinity<=.0051$。即使 $X$ 落在扩大后的区域，二者的中点仍在原半径 $.015$ 的区域，且外侧间隔差至少为 $.014$。这正是应用原曲率证书所需的条件。],[Let $Y$ be the canonical optimum at $r$. Paper 19 gives $norm(Y-C)_infinity<=.0051$. Even with $X$ in the enlarged region, their midpoint lies in the original box of radius $.015$ and the outer gaps differ by at least $.014$. This is enough for the original curvature certificates.])
  #pagebreak()
  #top([5],[两次交换的统一正下界],[Uniform margins for two swaps])
  #b([记 $M=(X+Y)/2$，$D=norm(X-Y)_infinity$。中点证书给出],[Put $M=(X+Y)/2$ and $D=norm(X-Y)_infinity$. The midpoint certificates give])
  $ 3D^2/200 &<= E_(W(X))+E_(W(Y))-2E_(W(M)) \
  &<= E_(W(X))-E_(W(Y))<=36epsilon D. $
  #b([于是 $D<=24 dot 10^(-6)$。结合第 19 篇的单调移动界与四分之一处的坐标，设 $h=r-1/4$，得到下列逐项界。],[Hence $D<=24 dot 10^(-6)$. Combining the motion bounds of Paper 19 with the coordinates at one quarter gives the following componentwise enclosure, with $h=r-1/4$.])
  $ v&=(-.13,.35,-.355,.10), \
   |X-C-h v|&<=10^(-6)(725,1225,1375,675). $
  #b([略去布局 $W(X)$。交换 $i,j$ 两个概率前的成本减交换后的成本为 $(p_i-p_j)L_(i j)$，其中],[Suppress $W(X)$. The cost before swapping rates $i,j$ minus the cost after equals $(p_i-p_j)L_(i j)$, where])
  $ L_(0 2)&=(1-p_1)(D_0-D_2)+p_1(D_(0 1)-D_(1 2)), \
  L_(2 1)&=(1-p_0)(D_2-D_1)+p_0(D_(0 2)-D_(0 1)). $
  #b([将 #prior("33") 第 4 节的状态多项式在 $(C,1/4)$ 处展开。一次项保留共同变量 $h$，并用 $|p_i-r|<=epsilon$。高阶项对各变量分别用下列绝对值界，再按单项式相乘。],[Expand the state polynomials of #prior("33"), Section 4, about $(C,1/4)$. Retain the common $h$ in the linear part and use $|p_i-r|<=epsilon$. For higher terms multiply the following absolute bounds on the five offsets monomial by monomial.])
  $ 10^(-6)(2030,4730,4930,1680,10001). $
  #boxy[$ L_(0 2)>=8/10^5, quad L_(2 1)>=3/1000. $]
  #b([两份有理证书分别在 LeftGap34 和 RightGap34 中。逆序交换严格降低成本，因此必须有 $p_0<=p_2<=p_1$。],[The rational certificates are LeftGap34 and RightGap34. Any adjacent inversion strictly improves under a swap, forcing $p_0<=p_2<=p_1$.])
  #pagebreak()
  #top([6],[唯一性与最优布局计数],[Uniqueness and counting])
  #b([第 5 节蕴含所有标准最优点都在以 $C$ 为中心、半径 $.0051$ 的立方体内。现在令 $X,Y$ 为该立方体内任意两点，并记],[Section 5 places every canonical optimizer in the cube of radius $.0051$ around $C$. Now let $X,Y$ be any two points in this cube. Put])
  $ B_p=F_(W(X))(p)+F_(W(Y))(p)-2F_(W(M))(p), $
  $ M=(X+Y)/2, quad D=norm(X-Y)_infinity. $
  #b([若 $D>0$，以中点为中心将线段按 $lambda=1/(100D)$ 缩放。所得两点距 $M$ 均为 $.005$，从而距 $C$ 不超过 $.0101$。这个区域内有 $b-a<=min(c-b,d-c)$，因此每个状态使用同一个至多三次的多项式。由对称二阶差的缩放恒等式，放大后的中点差为 $lambda^2 B_p$。],[If $D>0$, rescale about $M$ by $lambda=1/(100D)$. Both new points are $.005$ from $M$ and at most $.0101$ from $C$. Throughout this region $b-a<=min(c-b,d-c)$, so each state is represented by a single polynomial of degree at most three. The symmetric second difference scales exactly to $lambda^2 B_p$.])
  #b([对缩放后的两个端点分别与中点比较，第 2 节给出 $lambda^2 |B_p-B_(r bold(1))|<=12epsilon$。由等概率曲率下界],[Apply Section 2 to each rescaled endpoint against the midpoint. Then $lambda^2 |B_p-B_(r bold(1))|<=12epsilon$. The equal-rate curvature bound yields])
  #boxy[$ B_p >= (3/200-12 dot 10^4 epsilon) D^2 >= D^2/75. $]
  #b([当 $D=0$ 时也成立。两个不同标准最优点会产生更优的中点，故标准点唯一。最优布局的三个标签按概率排序，只有相等的标签可以互换。三个区间两两不同，且镜像交换两个不相等的外侧间隔。因此各个表示互不重复。若 $m_z$ 为概率值 $z$ 的重数，解数为 $2∏_z m_z!$。],[This holds also at $D=0$. Two distinct canonical optima would admit a better midpoint. The sorted rates determine the labels up to ties. The three intervals are distinct and reflection exchanges the unequal outer gaps. Thus no two representations coincide. With multiplicities $m_z$ for each rate $z$, the count is $2∏_z m_z!$.])
  #pagebreak()
  #top([7],[稳定性与不可微边界],[Stability and tie planes])
  #b([对任意两个都已排序的 $p,q in K$，记 $X=X(p)$，$Y=X(q)$，$s=norm(p-q)_infinity$，$D=norm(X-Y)_infinity$。两个向量可以使用不同的参考值。设 $G=F_(W(Y))-F_(W(X))$。由最优性与第 6 节的中点界，],[For sorted $p,q in K$ put $X=X(p)$, $Y=X(q)$, $s=norm(p-q)_infinity$ and $D=norm(X-Y)_infinity$. The reference rates can be different. Let $G=F_(W(Y))-F_(W(X))$. Optimality and Section 6 give])
  $ D^2/75<=G(p)<=G(p)-G(q)<=36D s. $
  #b([最后一步来自第 2 节。又因 $G(p)>=0$，得到],[The last step uses Section 2. Since $G(p)>=0$, we also obtain])
  $ D<=2700s, quad 0<=F_(W(X))(q)-V(q)<=97200s^2. $
  #sub([严格排序],[Strict ordering])
  #b([若 $p$ 与某个参考值的各项偏差均严格小于 $epsilon$ 且概率互异，附近可保持排序。固定布局的成本是多项式。上面的二次误差说明它在 $p$ 的导数就是 $V$ 的弗雷歇导数。],[If all offsets from some reference are strictly below $epsilon$ and the rates are distinct, the order persists locally. The fixed-layout cost is polynomial. The quadratic error shows that its derivative at $p$ is the Fréchet derivative of $V$.])
  #sub([相等概率],[Tied rates])
  #b([若 $p_i=p_j$，取相邻排序对 $(i,j)=(0,2)$ 或 $(2,1)$。在 $p+t e_i$ 交换两标签，在 $p-t e_i$ 保留原布局，其中 $t>=0$，且两侧均为合法概率。交换系数只依赖第三个概率与固定坐标。单个概率上的仿射性和第 5 节给出],[If $p_i=p_j$ for an adjacent sorted pair $(i,j)=(0,2)$ or $(2,1)$, swap the labels at $p+t e_i$ and keep them at $p-t e_i$, for $t>=0$ with feasible perturbations. The swap coefficient depends only on the third rate and the fixed sites. Affinity in one rate and Section 5 imply])
  $ 2V(p)-V(p+t e_i)-V(p-t e_i)>=8t/10^5. $
  #b([可微时左端应为 $o(t)$。这就证明了定理 1。],[Differentiability would make the left side $o(t)$. This proves Theorem 1.])
  #pagebreak()
  #top([8],[证书、复现与范围],[Certificates and scope])
  #b([例如，$(.25999999,.26000001,.26)$ 的三条概率可用 $r=.26$，因此恰有两个带编号全局最优解。$(.24,.25,.26)$ 则找不到同一个合格的 $r$。本定理没有确定整个三维立方体 $[.24,.26]^3$，也没有证明所取半径最大。],[For example, $(.25999999,.26000001,.26)$ admits $r=.26$ and has exactly two labelled global optima. In contrast, $(.24,.25,.26)$ admits no common witness. The theorem leaves the full cube $[.24,.26]^3$ open and does not claim a maximal radius.])
  #sub([证明索引],[Proof index])
  #b([入口为 #code([TubeMain.lean])。以下分组列出主要证书。第 3 节的六种次序共用第 19 篇原有的 30 份多项式证书。放宽误差预算后的推理及端点合并均重新核验。],[Start at #code([TubeMain.lean]). The six orders in Section 3 reuse the 30 polynomial certificates of Paper 19. The relaxed error allowance and the slide comparisons are checked afresh.])
  #tab((.7fr,2fr,1.6fr),b([章节],[Section]),b([文件],[Modules]),b([内容],[Result]),
  [2–3],code([TubeRates34, Margin34, Link…34, Orient34]),b([近似最优与定位],[Localization]),
  [4],code([Range34, Slide…34, Adjust…34, Merge34]),b([排除端点分裂],[No splitting]),
  [5],code([Track34, LeftGap34, RightGap34, Sort34]),b([追踪与排序],[Tracking and swaps]),
  [6–7],code([Curve34, Class34, Value34, TubeMain]),b([分类与可微性],[Counts and derivatives]))
  #b([Lean 4.19.0 核验记录覆盖 323 个模块，225 个沿用第 33 篇相同依赖的记录。479 条公理报告只涉及标准公理。另以有理多边形积分复查 40 个状态成本，在固定站点检查 135 个概率向量。],[The Lean 4.19.0 log covers 323 modules, including records for 225 unchanged dependencies from Paper 33. The 479 axiom reports list only standard axioms. Separate tests check 40 state costs by rational polygon integration and 135 rate vectors at fixed sites.])
  #note(b([Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化、复算与双语写作。工作稿未经同行评审，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization, checks and bilingual drafting. Unrefereed working manuscript with no priority claim.]))

  ]
}
