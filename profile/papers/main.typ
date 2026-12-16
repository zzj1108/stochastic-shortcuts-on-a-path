#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([低概率下三条随机捷径的最优排列与精确渐近系数],[Optimal triples of stochastic shortcuts at low availability])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第十一篇],[STOCHASTIC SHORTCUTS ON A PATH  /  XI])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.14]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(15.25pt,15pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(18.5pt,16.0pt),justify:true,spacing:0.72em)
  show math.equation.where(block:true): set block(above:0.85em,below:0.85em)
  let sec(t)=block(above:18pt,below:12pt,text(font:sans,weight:"bold",size:14pt,fill:teal,t))
  let top(t)=block(above:0pt,below:13pt,text(font:sans,weight:"bold",size:19.5pt,fill:navy,hyphenate:false,t))
  let tag(t)=text(font:sans,weight:"bold",fill:teal,t)
  let boxnote(t)=block(width:100%,inset:(x:11pt,y:8pt),fill:rgb("#eef7f6"),stroke:(left:2.3pt+teal),t)
  let small(t)=block(text(size:b(11.1pt,11.3pt),fill:muted,t))
  let tab(cols,..args)=block(width:100%,
    text(size:b(11.2pt,11.7pt),table(columns:cols,align:center+horizon,inset:6.5pt,stroke:none,
    fill:(x,y)=>if y==0 {rgb("#d9eae9")} else if calc.odd(y) {rgb("#f2f6f8")} else {white},..args)))
  [
    #top(title)
    #text(font:sans,size:11.6pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,size:9.5pt,fill:muted)[#b([组合优化 · 网络距离 · 形式化证明],[Optimization · Network distances · Formal proof])]
    #v(8pt)
    #b([三条捷径分别以概率 $p$ 独立开通。当 $p$ 很小时，怎样把它们放在单位区间上，才能最小化两个均匀随机点之间的期望距离？第十篇证明最优布局的端点直径与 $p$ 同阶。本篇确定其精确系数和一阶排列。],[Three shortcuts open independently with probability $p$. Where on the unit interval should they be placed to minimize expected distance between two independent uniform points? Paper X established order $p$ for the endpoint diameter at low availability. We determine its leading coefficient and geometry.])
    #align(center,image("wings.svg",width:100%))
    #small[#b([图 1　最优布局的两种镜像一阶排列。$A,B$ 是最佳单条捷径的端点。图中放大了 $h$ 以便观察。不同弧高仅用于区分标签。],[Fig. 1. Reflected first-order configurations. The best single chord has endpoints $A,B$. The offset $h$ is exaggerated. Arc heights distinguish labels only.])]
    #sec(b([摘要],[Abstract]))
    #b([将三条边按长度排列。经过可能的左右反射，左端点均为 $A+o(p)$，右端点依次为 $B-h,B,B+h$ 加上 $o(p)$，其中],[Order the chords by length. After a possible reflection the left endpoints are all $A+o(p)$ and the right endpoints are $B-h,B,B+h$ up to $o(p)$, where])
    $ h=V p, quad V=(11sqrt(2)-12)/7. $
    #boxnote[#b([结论对所有全局最优布局一致成立。相对三条重合的最佳单边，成本改善为 $W p^3+O(p^4)$，其中 $W=(148-103sqrt(2))/7$。若一布局在趋零的两个概率上都最优，这两个概率之比必须趋近 1。],[The estimates are uniform over minimizers. The gain over three copies of the best single chord is $W p^3+O(p^4)$ with $W=(148-103sqrt(2))/7$. Two vanishing probabilities admitting a common minimizer must have ratio tending to one.])]
  ]
  pagebreak()
  [
    #top(b([1　模型与主定理],[1  Model and main theorem]))
    #b([布局 $u=(e_1,e_2,e_3)$ 由带标签的端点对 $e=(a,b)$ 组成，满足 $0≤a≤b≤1$。允许重合或退化。路径按通常长度行走，开通的捷径双向免费。对开通标签集 $F$，令 $C_F$ 为最短路伪度量在单位正方形上的积分。],[A layout $u=(e_1,e_2,e_3)$ consists of labelled chords $e=(a,b)$ with $0≤a≤b≤1$. Repeated or degenerate chords are allowed. Travel costs ordinary length on the line and zero on open chords in either direction. For open set $F$ integrate the shortest path pseudodistance over the unit square to get $C_F$.])
    $ E(u,p)=sum_F p^(|F|)(1-p)^(3-|F|) C_F (u), quad M(p)=min_u E(u,p). $
    #b([第九篇已证明最小值可达。用端点距离 $delta(e,f)=|a-c|+|b-d|$，其中 $f=(c,d)$。记 $D(u)$ 为三对距离的最大值。令],[Paper IX gives attainment. Use $delta(e,f)=|a-c|+|b-d|$ for $f=(c,d)$ and let $D(u)$ be the largest of the three pairwise distances. Put])
    $ tau=2-sqrt(2), quad H=tau/2, quad A=1/2-H, quad B=1/2+H. $
    #b([以 $o=(A,B)$ 为参照捷径，$B_0 (p)=E((o,o,o),p)$。第十篇证明 $o$ 是唯一最佳单条捷径。],[The reference chord $o=(A,B)$ is the unique single-chord optimum by Paper X. Write $B_0 (p)=E((o,o,o),p)$.])
    #boxnote[
      #tag(b([定理 1],[Theorem 1.])) #b([对 $0<p≤1/1000$ 和每个最优 $u$，令 $sigma=sqrt(32000000p^3)$，则],[For every optimizer $u$ at $0<p≤1/1000$, put $sigma=sqrt(32000000p^3)$. Then])
      $ |D(u)-2V p|≤2sigma, $
      $ |B_0 (p)-M(p)-W p^3|≤4000000p^4. $
      #b([经标签交换及可能的左右反射，每个端点与图 1 左图相应坐标的偏差至多为 $5sigma+1600000000p^2$。],[After relabelling and possible reflection, every coordinate differs from the left configuration of Fig. 1 by at most $5sigma+1600000000p^2$.])
    ]
    #b([显式常数偏大，作用在于控制极限。正概率下的端点不必由此精确重合。],[These conservative constants control the limit. The theorem does not force exact coincidences at positive $p$.])
  ]
  pagebreak()
  [
    #top(b([2　从单边最优点展开],[2  Expanding about a single chord]))
    #b([记 $t_e$ 为长度偏差，$z_e$ 为中点偏差的两倍。令],[Write $t_e$ for length deviation and $z_e$ for twice the midpoint deviation. Set])
    $ t_e=b-a-tau, quad z_e=a+b-1, $
    $ a-A=(z_e-t_e)/2, quad b-B=(z_e+t_e)/2. $
    #b([所以 $r_e=delta(e,o)=max(|t_e|,|z_e|)$。记单边开通成本为 $C(e)$，$C_⋆=C(o)$。第十篇的单边公式给出精确恒等式],[Thus $r_e=delta(e,o)=max(|t_e|,|z_e|)$. Let $C(e)$ denote the single open chord cost, with $C_⋆=C(o)$. The single-chord formula of Paper X gives the exact identity])
    $ C(e)-C_⋆=Q(e)-t_e^3 /12 + t_e z_e^2 /2, $
    $ Q(e)=alpha t_e^2+beta z_e^2, quad alpha=sqrt(2)/4, quad beta=tau/2. $
    #sec(b([限制需要考察的范围],[Localization]))
    #b([令 $R=sum_i r_(e_i)$。由第十篇，任意全局最优布局满足 $(1-p)^2 R<48p$。对定理 1 的概率范围，$(1-p)^2≥4/5$。因此每条边满足 $r_e≤60p$。下文把满足此约束的布局称为局部布局。],[Put $R=sum_i r_(e_i)$. Paper X proves $(1-p)^2 R<48p$ for every global optimum. In Theorem 1 we have $(1-p)^2≥4/5$, so each $r_e≤60p$. Call any layout satisfying these three bounds localized.])
    #b([图 1 的左图也是局部布局。令 $h=V p$，取 $v$ 的三条捷径为],[The left configuration in Fig. 1 is also localized. With $h=V p$ take the three chords of $v$ to be])
    $ (A,B-h), quad (A,B), quad (A,B+h). $
    #boxnote[#b([证明思路　单边成本的变化以二次项开始。双边状态的额外收益却从一次项开始。乘上各自开通概率后，它们恰好都在 $p^3$ 阶影响最优解。],[The single-chord cost starts quadratically in the perturbation. The extra saving with two open chords starts linearly. After weighting by probabilities both affect the optimum at order $p^3$.])]
  ]
  pagebreak()
  [
    #top(b([3　双边状态的最短路],[3  Distances with two open chords]))
    #b([固定两条边 $e=(a,b)$ 和 $f=(c,d)$。假设每个左端点与 $A$ 相距不超过 $r$，每个右端点与 $B$ 相距不超过 $r$，其中 $0≤r≤1/10$。令],[Take $e=(a,b)$ and $f=(c,d)$. Assume each left endpoint is within $r$ of $A$ and each right endpoint within $r$ of $B$, where $0≤r≤1/10$. Put])
    $ l=|a-c|, quad s=|b-d|, quad k=min(l,s), $
    $ h_e (x)=min(|x-a|,|x-b|). $
    #b([若只开通 $e$，则 $a,b$ 免费互达。两点要么直接步行，要么各自走到离自己最近的端点，于是],[When only $e$ opens, its endpoints are freely connected. Either walk directly or connect each point to its nearest endpoint. Thus])
    $ d_e (x,y)=min(|x-y|, h_e (x)+h_e (y)). $
    #b([开通 $f$ 后，两个端点集合间的最短距离为 $k$，因为跨侧间距超过同侧间距。先在 $d_e$ 中计算到 $f$ 两端的最近距离，再将它们免费连通，得到],[With $f$ open, the distance between the two endpoint sets is $k$ because cross-side separations exceed same-side separations. Compute the distance to the nearer endpoint of $f$ in $d_e$, then identify its endpoints. This gives])
    $ g(x)=min(h_f (x),h_e (x)+k), $
    $ d_(e f) (x,y)=min(d_e (x,y), g(x)+g(y)). $
    #sec(b([比较两个单边状态的平均值],[Compare with the single-state average]))
    $ P(x,y)=(d_e (x,y)+d_f (x,y))/2-d_(e f) (x,y). $
    #b([额外开通一条边只会降低距离。若删去 $f$，可通过 $e$ 和两段步行替代它，代价至多 $l+s$。最短路至多走一次这条边。反向比较同理，因此],[Opening a second chord only decreases distances. After removing $f$, replace its traversal with $e$ and two walks of total length $l+s$. A shortest path need use the removed chord only once. The reverse comparison is identical. Thus])
    $ 0≤P(x,y)≤l+s≤4r. $
  ]
  pagebreak()
  [
    #top(b([4　把正方形分成常值区域],[4  A partition for the pair saving]))
    #b([由 $0,A,1/2,B,1$ 分出四个区间，从左到右编号 1 到 4。记],[Split the line at $0,A,1/2,B,1$ and number the four intervals from left to right. Put])
    $ X=|t_e-t_f|, quad Y=|z_e-z_f|, $
    $ T=X/2, quad Z=Y/2, quad L=l-k, quad R=s-k. $
    #align(center,image("partition.svg",width:51%))
    #small[#b([图 2　分段常值函数 $P_0$。中间两格的斜线为 $|x-y|=H$，远离主对角线的半格取 $T$。图中 $R$ 仅指右侧的距离差。],[Fig. 2. The step function $P_0$. The oblique cuts are $|x-y|=H$. The half farther from the main diagonal takes value $T$. Here $R$ denotes the right-side gap only.])]
    #sec(b([哪些点可以直接使用图中的值？],[Where is the diagram exact?]))
    #b([从各区间的两端各去掉宽 $r$ 的部分。此时 $h_e (x)$ 在四段依次为 $a-x,x-a,b-x,x-b$，因为两个端点和中点各自偏离参照位置至多 $r$。对 $f$ 同理。在第 2、3 段交叉的格子内还要求 $abs(|x-y|-H)≥r$。下页证明保留区域上 $P=P_0$。],[Trim width $r$ from both ends of each interval. On the four remaining pieces $h_e (x)$ is respectively $a-x,x-a,b-x,x-b$, since both endpoints and the midpoint move by at most $r$. The same holds for $f$. In the cells crossing intervals 2 and 3 also require $abs(|x-y|-H)≥r$. We prove $P=P_0$ on the retained region.])
  ]
  pagebreak()
  [
    #top(b([5　双边收益的一致误差界],[5  A uniform bound for two chords]))
    #b([由对称性只需考虑 $x≤y$。用两位数依次表示两个区间的编号。展开第 3 节的最小值，除直走外，有两条单边路线和两条换边路线。换边时需额外走 $k$。],[By symmetry take $x≤y$. Use two digits for the cell indices. Expanding the minimum in Section 3 leaves the direct walk, two single-chord routes and two mixed routes with switching cost $k$.])
 
    #b([*直走。* 同一段内，四种端点距离和都不小于 $y-x$。在 23 格，若 $y-x≤H-r$，它们都至少为 $2H-2r-(y-x)≥y-x$。故 $P=0$。],[*Walking.* In one interval all four endpoint sums are at least $y-x$. In cell 23 with $y-x≤H-r$ they are at least $2H-2r-(y-x)≥y-x$. Thus $P=0$.])
 
    #b([*同侧。* 在 12 和 34 格，两个单边距离和都等于 $y-x$。最优换边路线节省 $|h_e (x)-h_f (x)|-k$，分别为 $L,R$。],[*Same side.* In 12 and 34 both single sums equal $y-x$. The better mixed route saves $|h_e (x)-h_f (x)|-k$, giving $L,R$ respectively.])
 
    #b([*异侧。* 在 13、14、24 和满足 $y-x≥H+r$ 的 23 格，代入四段公式可见两个单边和都不大于 $y-x$。两点中有一点的两种接入距离相差恰为 $k$，故任何混合路线都能换成不更长的单边路线。于是 $P$ 为两单边和之差的绝对值的一半，依次为 $Z,T,Z,T$。],[*Opposite sides.* In 13, 14, 24 and 23 with $y-x≥H+r$, substitution bounds both single sums by $y-x$. At one point the two access costs differ by exactly $k$, so switching cannot beat the better single route. Half the absolute difference of the two sums gives $Z,T,Z,T$ respectively.])
    #sec(b([按面积求和],[Sum by area]))
    $ F(e,f)=integral P_0=(2A^2+H^2)T+4A H Z+2A H(L+R). $
    #b([固定保留的 $x$，纵向最多五段，每段去掉至多 $2r$，且 $|P-P_0|≤6r$，故每行积分误差至多 $60r^2$。每个横向区间另去掉至多 $2r$，在此用宽松的行误差界 $10r$。四段合计得],[At retained $x$ there are at most five vertical pieces. Each loses at most $2r$ and $|P-P_0|≤6r$, giving row error at most $60r^2$. Each horizontal interval also loses at most $2r$ of rows, where even $10r$ bounds the row error. The four intervals give])
    $ abs(integral P-F(e,f))≤4(60+20)r^2=320r^2. $
  ]
  pagebreak()
  [
    #top(b([6　把八个状态化为一个优化问题],[6  Reducing the eight states]))
    #b([令 $m=tau-1/2$，$n=1-3tau/2$。利用 $tau^2=4tau-2$ 有 $2A^2+H^2=2m$，$2A H=n$。又因 $X,Y$ 是有符号端点差的和与差的绝对值，$L+R=|l-s|=min(X,Y)$。因此],[Put $m=tau-1/2$ and $n=1-3tau/2$. From $tau^2=4tau-2$ we get $2A^2+H^2=2m$ and $2A H=n$. For signed shifts $u=a-c$ and $v=b-d$ we have $X=|v-u|$ and $Y=|v+u|$, so $L+R=|l-s|=min(X,Y)$. Hence])
    $ F(e,f)=m X+n(Y+min(X,Y)). $
    #b([设 $P_(i j)$ 是第 3 节的 $P$ 对边 $i,j$ 的积分，$U$ 为三边全开的成本。每个双边成本等于两个单边成本的平均值减去 $P_(i j)$，且每个单边在三组平均值中出现两次。空集项抵消后，精确得到],[Let $P_(i j)$ be the integral of Section 3’s $P$ for chords $i,j$ and $U$ the cost with all three open. Each pair costs the mean of its two single costs less $P_(i j)$. Each single occurs in two such averages. The empty states cancel, leaving exactly])
    $ E(u,p)-B_0 (p) &= p(1-p) sum_i (C(e_i)-C_⋆) \
      &quad -p^2(1-p) sum_(i<j) P_(i j)+p^3 (U-C_⋆). $
    #sec(b([误差逐项估计],[Uniform error estimate]))
    #b([取局部布局和 $r=60p$。单边中 $Q≤2r^2$，三次项至多 $7r^3/12$。双边用第 5 节和 $0≤P_(i j)≤4r$。全开时逐条移动到 $o$，每次成本变化至多为该边的端点位移和。],[For a localized layout set $r=60p$. Each $Q≤2r^2$ with cubic error at most $7r^3/12$. Apply Section 5 and $0≤P_(i j)≤4r$ to each pair. With all chords open, moving each to $o$ changes cost by at most the sum of its endpoint shifts.])
    #tab((1.1fr,1.9fr,1fr), b([项],[Term]),b([绝对误差上界],[Absolute error bound]),b([项数],[Count]),
      b([单边],[Single]),[$2p^2 r^2+7p r^3/12≤140000p^4$],[3],
      b([双边],[Pair]),[$p^2(320r^2+4p r)≤1160000p^4$],[3],
      b([全开],[Triple]),[$3p^3 r=180p^4$],[1])
    #boxnote[
      $ Phi_p (u)=p sum_i Q(e_i)-p^2 sum_(i<j) F(e_i,e_j), $
      $ |E(u,p)-B_0 (p)-Phi_p (u)|≤4000000p^4. $
    ]
  ]
  pagebreak()
  [
    #top(b([7　精确求出主项的最小值],[7  Minimizing the leading expression]))
    #b([第 6 节的 $min(X,Y)$ 使两个坐标相互影响。为把它们分离，令],[The term $min(X,Y)$ couples the coordinates. To separate them, use])
    $ V=(m+2n)/(alpha+beta)=(11sqrt(2)-12)/7, quad W=2(alpha+beta)V^2. $
    #b([定义 $G(e,f)=alpha V X+beta V Y-F(e,f)$。当 $X≥Y$ 时它等于 $(alpha V-m)(X-Y)$，当 $Y≥X$ 时等于 $(beta V-n)(Y-X)$。直接化简得],[Define $G(e,f)=alpha V X+beta V Y-F(e,f)$. For $X≥Y$ it equals $(alpha V-m)(X-Y)$. For $Y≥X$ it equals $(beta V-n)(Y-X)$. Direct calculation gives])
    $ alpha V-m=(4sqrt(2)-5)/7, quad beta V-n=(13sqrt(2)-18)/14. $
    #b([两个系数都超过 $1/100$，故 $G≥|X-Y|/100$，且恰在 $X=Y$ 时为零。],[Both exceed $1/100$. Thus $G≥|X-Y|/100$ with $G=0$ exactly when $X=Y$.])
    #sec(b([一维配方],[Completing squares on each axis]))
    #b([将任意三个实数从小到大记为 $x_((1)),x_((2)),x_((3))$。三对绝对差之和是极差的两倍。因此对 $h=V p$ 有],[For any triple $x$ write $x_((1)),x_((2)),x_((3))$ for its sorted entries. The three absolute differences sum to twice the range. For $h=V p$,])
    $ S_h (x) &= sum_i x_i^2-h sum_(i<j) |x_i-x_j|+2h^2 \
             &=(x_((1))+h)^2+x_((2))^2+(x_((3))-h)^2. $
    #b([把 $t=(t_(e_i))$ 和 $z=(z_(e_i))$ 分别代入，得到恒等式],[Substitution for $t=(t_(e_i))$ and $z=(z_(e_i))$ gives the identity])
    #boxnote[
      $ Phi_p (u)+W p^3=p alpha S_h (t)+p beta S_h (z)+p^2 sum_(i<j) G(e_i,e_j). $
    ]
    #b([右侧各项非负。第 2 节的候选布局 $v$ 满足 $t=z=(-h,0,h)$，各项同时为零。因此 $Phi_p$ 的最小值恰为 $-W p^3$。这里求解的是主项，下一步再回到原始目标。],[All terms on the right are nonnegative. The trial $v$ from Section 2 has $t=z=(-h,0,h)$ and makes each term zero. Thus the minimum of $Phi_p$ is exactly $-W p^3$. We next transfer this result to the original objective.])
  ]
  pagebreak()
  [
    #top(b([8　从最小值确定每条边的位置],[8  Locating each optimal chord]))
    #b([设 $u$ 为任意最优解。$u,v$ 都是局部布局。令 $K=4000000$。由第 6、7 节和 $E(u,p)≤E(v,p)$，得到],[Let $u$ be any optimizer. Both $u$ and $v$ are localized. Set $K=4000000$. Sections 6 and 7 and $E(u,p)≤E(v,p)$ yield])
    $ -W p^3-K p^4≤M(p)-B_0 (p)≤-W p^3+K p^4, $
    $ 0≤Phi_p (u)+W p^3≤2K p^4. $
    #b([因此定理 1 的收益估计成立。由于 $alpha,beta≥1/4$，第 7 节非负分解中的每一项都受控。记 $Lambda=800000000p^2$，则],[This proves the gain estimate. Since $alpha,beta≥1/4$, bounding each nonnegative term in Section 7 gives, with $Lambda=800000000p^2$,])
    $ S_h (t), S_h (z) ≤ sigma^2, quad sum_(i<j) G(e_i,e_j)≤Lambda/100. $
    #b([按 $t$ 递增重标号，有 $|t_1+h|,|t_2|,|t_3-h|≤sigma$。$z$ 在独立排序后也满足相同界。各条边的半径至多为 $h+sigma$，而最长边与最短边的长度差至少为 $2h-2sigma$。所以],[Sort by increasing $t$. Then $|t_1+h|,|t_2|,|t_3-h|≤sigma$. The independently sorted $z$ obeys the same bounds. Each radius is at most $h+sigma$ and the length range is at least $2h-2sigma$. Hence])
    $ 2h-2sigma≤D(u)≤2h+2sigma. $
    #sec(b([把两组排序对应起来],[Matching the two orderings]))
    #b([在 $t$ 的顺序下，必要时反射使 $z_1≤z_3$。反射只改变 $z$ 的符号。由 $|X-Y|≤Lambda$，有 $z_3-z_1≥2h-2sigma-Lambda$。结合 $|z_i|≤h+sigma$ 得],[Keep the $t$ order and reflect if needed so $z_1≤z_3$. Reflection negates $z$ and preserves $t$. Since $|X-Y|≤Lambda$, we have $z_3-z_1≥2h-2sigma-Lambda$. Using $|z_i|≤h+sigma$ gives])
    $ |z_1+h|, |z_3-h| ≤3sigma+Lambda. $
    #b([两个相邻的 $z$ 差均不超过 $h+2sigma+Lambda$，于是 $|z_2|≤5sigma+2Lambda$。用第 2 节的逆变换即得端点界，定理 1 证毕。因 $sigma/p$ 与 $Lambda/p$ 均趋于零，图 1 给出了一阶极限。],[Each adjacent $z$ gap is at most $h+2sigma+Lambda$, so $|z_2|≤5sigma+2Lambda$. Inversion by Section 2 gives the endpoint bound and completes Theorem 1. As $sigma/p$ and $Lambda/p$ vanish, Fig. 1 gives the first-order limit.])
  ]
  pagebreak()
  [
    #top(b([9　单侧聚集与回归限制],[9  Clustering and re-entry]))
    #b([对 $u=((a_i,b_i))$，令 $D_L$ 和 $D_R$ 分别为三个左端点和三个右端点的极差。定理 1 估计了位置。若只关心同侧端点的相对距离，可以得到更高阶的界。],[For $u=((a_i,b_i))$ let $D_L,D_R$ be the ranges of the three left and the three right endpoints. Theorem 1 estimates positions. Relative distances on one side admit a sharper bound.])
    #boxnote[#tag(b([定理 2　单侧聚集],[Theorem 2. One-sided clustering.])) #b([在定理 1 的条件下，],[Under the hypotheses of Theorem 1,])
      $ min(D_L,D_R)≤400000000p^2. $
    ]
    #b([对每对边有 $max(X,Y)=l+s$ 和 $min(X,Y)=|l-s|$，故 $|X-Y|=2min(l,s)$。为每对边选择间距较小的一侧，平局任选。三对中至少两对选择同一侧。这两对连接了三个端点，由三角不等式和第 8 节，],[For each pair, $max(X,Y)=l+s$ and $min(X,Y)=|l-s|$, so $|X-Y|=2min(l,s)$. Assign each pair to its closer side, breaking ties arbitrarily. At least two pairs choose the same side and together connect all three endpoints there. By the triangle inequality and Section 8,])
    $ min(D_L,D_R)≤sum_(i<j) min(l_(i j),s_(i j))≤50sum_(i<j) G(e_i,e_j)≤Lambda/2. $
    #b([该界允许三个端点整体移动。它不要求在正概率下精确共用一个端点。],[This bound permits common drift. Exact coincidence at positive availability remains open.])
    #sec(b([同一布局何时能再次最优？],[When can a layout win again?]))
    #b([若同一布局在 $0<a≤c≤1/1000$ 都全局最优，两次直径估计给出 $V(c-a)≤sigma(a)+sigma(c)≤2sigma(c)$，即],[If the same layout minimizes at $0<a≤c≤1/1000$, the two diameter bounds give $V(c-a)≤sigma(a)+sigma(c)≤2sigma(c)$, hence])
    $ V(1-a/c)≤2sqrt(32000000c). $
    #b([沿任意这样的序列，当 $c→0$ 时必有 $a/c→1$。每组概率可以选不同布局。该限制排除低概率极限中相隔固定倍数的两次获胜。比值趋近 1 时，能否在中间失去最优性再回归，仍未解决。],[Along every such sequence with $c→0$ we have $a/c→1$. The layout may vary between pairs of probabilities. This rules out repeated wins separated by a fixed factor in the low-availability limit. Loss of optimality followed by a return with ratio tending to one remains unresolved.])
  ]
  pagebreak()
  [
    #top(b([10　用有理数独立复算],[10  Independent rational checks]))
    #b([将 $sqrt(2)$ 向下截到小数点后 24 位，依此计算所有参照坐标和步长。下表用这些有理输入计算参照布局与测试布局的成本差，再除以 $p^3$。表中仅显示部分结果。],[Truncate $sqrt(2)$ downward at 24 decimal places and derive all reference coordinates and offsets from this rational. The table shows selected differences between reference and trial costs divided by $p^3$ for those inputs.])
    #tab((.8fr,1fr,1fr,1fr,1fr),[$p$],b([单侧],[Fan]),b([同心],[Nested]),b([平移],[Shifted]),b([错序],[Mixed]),
      [$10^(-1)$],[0.26050621],[0.00006017],[0.09637835],[0.20003652],
      [$10^(-3)$],[0.33294082],[−0.00808427],[0.09537481],[0.27131575],
      [$10^(-5)$],[0.33370698],[−0.00817853],[0.09534734],[0.27207031],
      [$10^(-8)$],[0.33371472],[−0.00817948],[0.09534706],[0.27207793])
    #small[#b([表 1　设 $q=(-1,0,1)$。按列排列，$(t/h,z/h)$ 分别为 $(q,q)$、$(q,0)$、$(0,q)$、$(q,(0,1,-1))$。负值表示成本升高。单侧布局的镜像给出完全相同的有理数结果。],[Table 1. Let $q=(-1,0,1)$. The columns use $(t/h,z/h)$ equal to $(q,q)$, $(q,0)$, $(0,q)$ and $(q,(0,1,-1))$. Negative values mean higher cost. The reflected fan gives identical rational results.])]
    #sec(b([复算方法],[Integration method]))
    #b([对每种开通状态，以所有开通端点及 0、1 分割区间。先用 Floyd–Warshall 算法求分点间最短路。给定起点和终点各自所在的小段，经各段两端进出的四种路线长度是仿射函数。同段还需沿对角线分割，加入直走路线。],[For each open state, split at all open endpoints and at 0 and 1. Use Floyd–Warshall for distances among the cuts. On a rectangle of two segments, entering and leaving through their ends gives four affine routes. For one shared segment split along the diagonal and add the direct walk.])

    #b([合并相同函数，按每条路线最短的线性不等式裁剪多边形，三角剖分后用面积乘三个顶点函数值的平均来积分。程序还检验了 196 组双边误差界。],[Deduplicate the functions, clip to the polygon where each is minimal, then triangulate. Multiply each triangle’s area by the mean of its three vertex values. The code also checks the pair error bound in 196 instances.])
    #boxnote[#b([单侧列接近 $W≈0.333714725082$。表格只比较指定布局，全局结论由第 3 至 9 节证明。],[The fan column approaches the predicted value $W≈0.333714725082$ over the displayed range. This table compares fixed trials. Sections 3–9 supply the global proof.])]
  ]
  pagebreak()
  [
    #top(b([11　形式化核验与资料],[11  Formal verification and sources]))
    #b([使用 Lean 4.19.0 和 Mathlib v4.19.0。项目包含第十篇的 20 个模块和本篇新增的 12 个模块。下表列出证明入口，定理位于 #raw("LimitPath") 命名空间。],[The project uses Lean 4.19.0 and Mathlib v4.19.0. It includes the 20 modules of Paper X and 12 new modules. The following declarations are in the #raw("LimitPath") namespace.])
    #tab((1.15fr,1.6fr,1.35fr),b([章节],[Sections]),b([模块],[Modules]),b([定理或内容],[Theorem or topic]),
      [§§ 3–5],[Hubs, Zones, Controls],b([距离分区],[Distance regions]),
      [§ 5],[Trim, Strips, Outer],[#raw("pair_error")],
      [§ 6],[Coeffs, Expansion],[#raw("reduced") \ #raw("scaled_error")],
      [§ 7],[Axis, Minimum],[#raw("decompose") \ #raw("fan_zero")],
      [§ 8],[Minimum, Shape],[#raw("optimized") \ #raw("diameter_bound")],
      [§§ 1, 8],[ProfileMain],[#raw("endpoint_profile") \ #raw("profile_limits")],
      [§ 9],[ProfileMain],[#raw("tight_side") \ #raw("same_optimizer") \ #raw("ratio_limit")])
    #b([运行 #raw("lake env python3 verify.py") 检查 32 个模块。77 项公理报告中，本篇新增 18 项，依赖仅涉及 #raw("propext")、#raw("Classical.choice") 和 #raw("Quot.sound")。第 10 节的 Python 程序独立运行。],[Run #raw("lake env python3 verify.py") to check 32 modules. Of 77 axiom reports, 18 are new. Only #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound") occur. The Python computation in Section 10 runs separately.])
    #sec(b([前作与声明],[Earlier work and disclosure]))
    #small[
      1. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/c7f12f6a18ba94947a8ceef8d4e687f68c43258f/continuum")[Z. Zhang. Continuum limits and re-entry of optimal shortcut layouts on paths. Paper IX (2026), working manuscript. ↗]
      2. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/03e646f24cb7b62af6d0d60ad1d9585dfc7af08a/spread")[Z. Zhang. Optimal spread and limits on re-entry for three stochastic shortcuts. Paper X (2026), working manuscript. ↗]

      #b([Zijia Zhang 发起项目并确定研究方向。ChatGPT 参与具体问题的提出、推导、证明、形式化、数值核对、制图和双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated the project and directed the research program. ChatGPT contributed to problem formulation, derivations, proofs, formalization, numerical checks, figures and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.])
    ]
  ]

}
