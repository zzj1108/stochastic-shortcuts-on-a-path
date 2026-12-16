#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([开通概率为四分之一时三条随机捷径的全局最优布局],[Global minimizers for three stochastic shortcuts at opening probability one quarter])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第十八篇],[STOCHASTIC SHORTCUTS ON A PATH  /  XVIII])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.16]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(14.7pt,14.6pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(19.6pt,15.3pt),justify:true,spacing:0.81em)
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
    #b([在单位区间上安装三条双向捷径。每条捷径以四分之一的概率独立开通，通行成本为零。我们最小化两个独立均匀点之间的期望最短距离，允许任意端点重合。],[Place three bidirectional shortcuts on the unit interval. Each opens independently with probability one quarter and costs zero to traverse when open. We minimize expected shortest distance between two independent uniform points, allowing all endpoint coincidences.])
    #v(4pt)
    #boxnote[#b([每个全局最优布局恰有四个不同的站点。忽略捷径编号后，只有图 1 中的两个镜像布局。保留编号时，最优解恰有 12 个。],[Every global minimizer uses exactly four sites. With labels suppressed there are just two layouts, interchanged by reflection. There are exactly 12 labelled minimizers.])]
    #v(9pt)
    #image("orbit.svg",width:100%)
    #small[#b([图 1　按坐标比例绘制。圆点表示站点，弧线交叉处不能换乘。两条外侧短间隔的长度不同。],[Figure 1. Sites are drawn to scale. A crossing of arcs is not a transfer point. The two short outer gaps have unequal lengths.])]
    #sec(b([证明的关键],[Key step]))
    #b([我们把单弦和双弦成本写成同一组六个端点的函数。六份整数多项式证书把整个低成本区域限制到已知局部定理的适用范围。Lean 4 核验从距离定义到全局分类与计数的证明。],[We keep the same six coordinates in all one- and two-chord costs. Six integer polynomial certificates confine the low-cost region to the domain of an earlier local theorem. Lean 4 checks the argument from the distance definitions through the classification and count.])

    #pagebreak()
    #top(b([1　模型与全局定理],[1　Model and global theorem]))
    #b([布局 $w$ 是三个有编号的端点对 $(u_i,v_i)$，其中 $0≤u_i≤v_i≤1$。路径上按通常距离行走。初始距离为 $d_0(x,y)=abs(x-y)$。开通一条弦 $(u,v)$ 时，将当前距离 $d$ 更新为],[A layout $w$ consists of three labelled pairs $(u_i,v_i)$ with $0≤u_i≤v_i≤1$. Walking along the path has its usual cost. Start with $d_0(x,y)=abs(x-y)$. When a chord $(u,v)$ opens, replace the current distance $d$ by])
    $ min { d(x,y), d(x,u)+d(v,y), d(x,v)+d(u,y) }. $
    #b([最短路线无需重复使用新增弦，故三项分别对应不用及沿两个方向使用该弦。设 $d_J$ 是恰好开通集合 $J$ 后的距离。记],[A shortest route can omit repeated uses of the new chord. The alternatives are to skip it or use it in either direction. For open set $J$, let $d_J$ be the resulting distance. Write])
    $ A_J = integral_0^1 integral_0^1 d_J(x,y) dif y dif x, quad E(w) = sum_J (1/4)^(abs(J)) (3/4)^(3-abs(J)) A_J . $
    #b([反射 $R$ 将每一对变为 $(1-v_i,1-u_i)$。以下所有比较都在整个实数可行域上进行。],[Reflection $R$ sends each pair to $(1-v_i,1-u_i)$. Comparisons are over the entire real feasible set.])
    #sec(b([定理 1　全部最优布局],[Theorem 1. All minimizers]))
    #b([存在 $0<a<b<c<d<1$ 且 $b-a<d-c$，使 $w$ 全局最优当且仅当它是下列两个布局之一的重新编号。],[There exist $0<a<b<c<d<1$ with $b-a<d-c$ such that $w$ minimizes $E$ if and only if it is a relabelling of one of])
    $ W = ((a,c),(a,d),(b,d)), quad R(W). $
    #b([两个编号集合互不相交。下表给出经证明的逐坐标误差界。],[The two sets of relabellings are disjoint. Each coordinate has the certified error shown below.])
    #tab((1fr,2fr,2fr),[#b([位置],[Site])],[#b([有理中心],[Rational centre])],[#b([绝对误差],[Absolute error])],
      [$a$],[0.174770954648],[$< 4 dot 10^(-12)$],
      [$b$],[0.281288827615],[$< 4 dot 10^(-12)$],
      [$c$],[0.681191163258],[$< 4 dot 10^(-12)$],
      [$d$],[0.832688881121],[$< 4 dot 10^(-12)$])
    #b([令 $N$ 为采用表中有理中心的布局成本。则],[Let $N$ be the cost at the rational centres in the table. Then])
    $ N - 1/(4 dot 10^24) ≤ E(W) ≤ N, quad N approx 0.24999183063324709330. $

    #pagebreak()
    #top(b([2　为何只需考察六种次序],[2　Why six orders suffice]))
    #b([我们证明更强的定位结论。固定成本门槛],[We prove a localization statement for a whole sublevel set. Fix])
    $ C = 0.2499918307. $
    #b([若 $E(w)≤C$，则第十七篇的公共区间定理适用。事实上，取第 1 节表格中各数四舍五入至六位小数得到的参照布局 $w_0$，有],[For $E(w)≤C$ the common-interval theorem of Paper XVII applies. Indeed, take $w_0$ from the table in Section 1 rounded to six decimal places. Then])
    $ C < E(w_0) + (1/4)(3/4)^2 / 20000. $
    #b([由前作的 `active17`，最小右端点与最大左端点之差严格大于 $0.19$。把左端点依次称为 A、B、C，按右端点的先后写出三个字母。相等时可任选次序。],[By `active17`, the smallest right end exceeds the largest left end by more than $0.19$. Name the chords A, B, C by left-end order and list their names in right-end order. Break ties arbitrarily.])
    #image("six.svg",width:100%)
    #small[#b([图 2　六种配对的次序示意。最后一行中，C 的覆盖区间同时包含于另两条弦的覆盖区间中。],[Figure 2. The six possible orders, shown schematically. In the bottom row the span of C lies inside both other spans.])]
    #v(8pt)
    #b([将端点记为 $q_1≤dots≤q_6$。反射交换左右两组端点的跨度，并保持成本。因此可选取方向使],[Write the endpoints as $q_1≤dots≤q_6$. Reflection interchanges the ranges of the two triples of ends and preserves cost. We may thus orient the layout so that])
    $ q_3-q_1 ≤ q_6-q_4. $
    #b([下文对六种次序给出在闭区域上成立的不等式。即使一个布局在排序时有多种写法，也不会遗漏任何边界。],[Each inequality below holds on a closed region. Multiple descriptions of a tied layout cause no gap at a boundary.])

    #pagebreak()
    #top(b([3　六个端点与各状态的成本],[3　Costs on the same six endpoints]))
    #b([设 $S$ 为三个单开状态的 $A_J$ 之和，$T$ 为三个双开状态的 $A_J$ 之和，$U$ 为全开成本。全关时成本为 $1/3$。逐项乘以相应概率，得到],[Let $S$ sum the three single-open costs $A_J$, let $T$ sum the three double-open costs, and write $U$ for the all-open cost. The empty state costs $1/3$. Weighting by the state probabilities gives])
    $ 64 E = 9 + 9 S + 3 T + U. $
    #b([置 $q_0=0$，$q_7=1$，$g_i=q_(i+1)-q_i$，其中 $0≤i≤6$。定义尾段和内部间隔的贡献],[Put $q_0=0$, $q_7=1$, $g_i=q_(i+1)-q_i$ for $0≤i≤6$. The terminal and internal contributions are])
    $ t(x)=x^2-2x^3/3, quad m(x)=x^2/2-x^3/4. $
    #b([单弦 $(u,v)$ 的精确成本为 $t(u)+m(v-u)+t(1-v)$。若全开时额外允许所有端点免费互通，任意距离只会减小或保持不变。因此],[The exact cost with one chord $(u,v)$ is $t(u)+m(v-u)+t(1-v)$. Giving all six endpoints free mutual access in the all-open state can only decrease distances. Hence])
    $ U ≥ U_0 := t(g_0)+sum_(i=1)^5 m(g_i)+t(g_6). $
    #b([可直接对合并后的网络积分。长 $x$ 的尾段内，两点的距离积分为 $x^3/3$。该段与其余部分间的有序点对所贡献的段内路程为 $x^2(1-x)$。内部间隔两端合一，成为周长为 $x$ 的环。环内两点的平均距离及到合并点的平均距离均为 $x/4$，所以贡献为 $x^3/4+x^2(1-x)/2$。],[Integrate on the identified network. On a terminal segment of length $x$, internal pairs contribute $x^3/3$. Its share of the travel for ordered pairs with one point outside is $x^2(1-x)$. An internal gap becomes a loop of circumference $x$. Both its mean internal distance and mean distance to the identified point are $x/4$, giving $x^3/4+x^2(1-x)/2$.])
    #sec(b([下界多项式],[The lower bound]))
    $ F := 12(9 S + 3 T + U_0 - 7) ≤ 768(E-1/4). $
    #b([只在全开状态作了放宽。下节保留每一对弦的真实成本，三对弦共享同一组变量 $q_i$。],[Only the all-open state was relaxed. We retain the exact cost for each pair of chords in the same variables $q_i$.])

    #pagebreak()
    #top(b([4　双开状态的显式公式],[4　Exact two-chord formulas]))
    #b([把这一对弦的端点排成 $A≤B≤C≤D$，记],[For a pair of chords with sorted endpoints $A≤B≤C≤D$, set])
    $ l=A, quad r=1-D, quad x=B-A, quad y=C-B, quad z=D-C. $
    #b([记 $B_0=t(l)+t(r)+m(x)+m(y)+m(z)$。把两条弦各自的两端合一后，两个合并点的距离记为 $s$。以下两种情形的成本均为 $B_0+s P/4$。],[Set $B_0=t(l)+t(r)+m(x)+m(y)+m(z)$. Identify each chord's ends and let $s$ be the distance between the resulting two sites. In both cases the exact cost is $B_0+s P/4$.])
    #sec(b([交叉配对　$(A,C),(B,D)$],[Crossing pair　$(A,C),(B,D)$]))
    #b([三个间隔都连接这两个点，故 $s=min(x,y,z)$。令 $h=x+y+z$。],[All three gaps connect the two sites, so $s=min(x,y,z)$. Put $h=x+y+z$.])
    $ P_X &= 8l r +(l+r)(4h-6s)+5s^2-5s h \
            &quad + (x+z)^2+2x z+y^2+4y(x+z). $
    #sec(b([嵌套配对　$(A,D),(B,C)$],[Nested pair　$(A,D),(B,C)$]))
    #b([中间段成为自环，故 $s=min(x,z)$。],[The middle gap is a loop, so $s=min(x,z)$.])
    $ P_N &= 4(l+r)(x+2y+z-s)+s(2s-3x-4y-3z) \
            &quad +(x+z)^2+2x z+4y(x+z). $
    #sec(b([公式的核验],[Verification of the formulas]))
    #b([按四个端点切分积分区间。两个不同区间内的点可分别从各自两端出入，距离为四个仿射函数的最小值。若两点在同一段，还要和直接距离比较。段端之间只需填入 $0$ 或 $s$，尾段按到最近端点的路程单独计入。],[Partition at the four endpoints. For points on distinct internal intervals the distance is the minimum of four affine costs, one for each pair of exits. On the same interval include the direct distance. Endpoint distances are $0$ or $s$, with travel along terminal segments added separately.])
    #b([形式化证明用 `pair_cells` 对分块积分，再用 `cellsX17` 与 `cellsN17` 化简。`crossEq`、`nestEq` 给出上述精确等式，包含零长度间隔。],[The proof integrates the cells with `pair_cells` and simplifies with `cellsX17` and `cellsN17`. The equalities `crossEq` and `nestEq` also cover zero gaps.])

    #pagebreak()
    #top(b([5　把低成本布局限制到局部区域],[5　Localizing every low-cost layout]))
    #b([定义六维参照点 $K$ 以及平方距离 $D$。],[Define the reference vector $K$ and the squared deviation $D$.])
    $ K = 10^(-6)(174771,174771,281289,681191,832689,832689), $
    $ D = sum_(i=1)^6 (q_i-K_i)^2. $
    #boxnote[#tag(b([引理 2　联合下界。],[Lemma 2. Joint bound.])) #b([在第 2 节选定的方向上，六种次序均满足],[For each oriented order of Section 2,])
      $ F+0.00627445-D/2 ≥ delta, $
      #b([其中 CAB、CBA 的 $delta=1/20$，其余四种取 $delta=0$。],[where $delta=1/20$ for CAB and CBA, and $delta=0$ otherwise.])]
    #v(6pt)
    #b([第 6、7 节证明引理。先看它如何起作用。若 $E≤C$，则],[Sections 6 and 7 prove the lemma. To see its force, suppose $E≤C$. Then])
    $ D/2 + delta ≤ 768(C-1/4)+0.00627445 = 0.0000004276. $
    #b([所以 CAB 与 CBA 均不可能。其余四种满足 $D≤0.0000008552<10^(-6)$，每个端点与对应参照坐标的距离都小于 $0.001$。],[This excludes CAB and CBA. The remaining four have $D≤0.0000008552<10^(-6)$, so every coordinate lies within $0.001$ of its reference value.])
    #sec(b([统一写法],[A common parametrization]))
    #b([重新编号后写成 $L=((i,k),(x,y),(j,l))$。取 $j=q_3$，$k=q_4$，其余下标按表选取。],[Relabel as $L=((i,k),(x,y),(j,l))$. Take $j=q_3$ and $k=q_4$. The other four entries follow from the order.])
    #tab((1.6fr,1fr,1fr,1fr,1fr),[#b([次序],[Order])],[$i$],[$x$],[$y$],[$l$],
     [ABC],[$q_1$],[$q_2$],[$q_5$],[$q_6$],
     [ACB],[$q_1$],[$q_2$],[$q_6$],[$q_5$],
     [BAC],[$q_2$],[$q_1$],[$q_5$],[$q_6$],
     [BCA],[$q_2$],[$q_1$],[$q_6$],[$q_5$])
    #b([于是 $(i,x,j,k,y,l)$ 在以 $K$ 为中心、各坐标半宽 $0.001$ 的盒内。这就是第十六篇的 `zone16`。],[Thus $(i,x,j,k,y,l)$ belongs to the box of coordinate radius $0.001$ about $K$. This is exactly `zone16` of Paper XVI.])

    #pagebreak()
    #set par(leading:b(21pt,17.8pt),spacing:1em)
    #top(b([6　引理 2 的整数证书],[6　Integer certificates for Lemma 2]))
    #b([固定一种次序。十个变量依次为七个间隔 $g_0,dots,g_6$ 以及按 AB、AC、BC 排列的三个 $s$。记 $H=sum_(i=0)^6 g_i$。实际布局中 $H=1$。令 $q_i$ 为前 $i$ 个间隔之和。把 $F$ 中每个次数为 $j$ 的项乘上 $H^(3-j)$，得到齐次三次式 $F_h$。],[Fix an order. Use ten variables, the seven gaps $g_0,dots,g_6$ followed by the three values of $s$ for AB, AC, BC. Set $H=sum_(i=0)^6 g_i$. Actual layouts have $H=1$. Write $q_i$ as the sum of the first $i$ gaps. Multiply each term of degree $j$ in $F$ by $H^(3-j)$ to form the homogeneous cubic $F_h$.])
    #b([要证明非负的整数多项式为],[The integer polynomial to certify is])
    $ 10^30 (F_h+(0.00627445-delta) H^3-H/2 sum_(i=1)^6 (q_i-K_i H)^2). $
    #sec(b([非负因子与恒等为零的项],[Nonnegative factors and vanishing terms]))
    #b([列出非负线性式 $L_r$。先列十个变量，再逐对列 $x-s,z-s$，交叉配对额外列 $y-s$，最后列 $q_6-q_4-q_3+q_1$。证书把目标精确写成],[List nonnegative forms $L_r$. Start with all ten variables. For each pair append $x-s,z-s$ and, in crossing pairs only, $y-s$. End with $q_6-q_4-q_3+q_1$. The certificate represents the target exactly as])
    $ sum_r L_r sum_j n_(r j) B_(r j)^2 + sum_(i,j,k) m_(i j k) L_i L_j L_k + Z. $
    #b([系数 $n,m$ 是非负整数，$B$ 是整系数线性式。$Z$ 的每个交叉项为 $(x-s)(z-s)(y-s)$ 的整数倍，每个嵌套项为 $(x-s)(z-s)$ 乘任一整系数线性式。因 $s$ 取最小值，相应乘积为零。],[The weights $n,m$ are nonnegative integers and each $B$ is an integer linear form. Each crossing term in $Z$ is an integer multiple of $(x-s)(z-s)(y-s)$. Each nested term is $(x-s)(z-s)$ times an integer linear form. In each case one factor vanishes by the definition of $s$.])
    #tab((1.6fr,1fr,1fr,1fr,1fr,1fr,1fr),[#b([次序],[Order])],[ABC],[ACB],[BAC],[BCA],[CAB],[CBA],
     [#b([平方项],[Squares])],[124],[97],[110],[97],[79],[78],
     [#b([三因子项],[Products])],[312],[330],[317],[321],[339],[331])
    #b([六份证书的全部系数存放在 `CertABC18.lean` 等文件中，属于证明的一部分。],[All coefficients in the six files beginning with `Cert` form part of this proof.])

    #pagebreak()
    #top(b([7　从数值搜索到精确证明],[7　From search to an exact proof]))
    #b([为了寻找平方项，我们先为每个 $L_r$ 配一个半正定二次型。求解数值松弛后，将特征向量近似成有理方向。固定方向，再用线性规划选取稀疏权重。按 $10^30$ 缩放并取整后，用整数算术计算残差。六份残差的所有单项式系数都为正，直接加入三因子项。],[For discovery, attach a positive semidefinite quadratic form to each $L_r$. Approximate eigenvectors from the numerical relaxation by rational directions. With directions fixed, use linear programming to select sparse weights. Scale to $10^30$, round and compute the residual with integers. All residual coefficients are positive in each of the six cases. Include them in the product sums.])
    #sec(b([为何只需一次大整数比较],[Why a large-integer comparison works]))
    #b([对十个变量选取下列指数，令基数 $M=10^45$。],[Use base $M=10^45$ and these exponents for the ten variables.])
    $ (e_0,dots,e_9)=(0,4,7,20,25,69,132,227,324,395). $
    #b([用 $M^(e_i)$ 代入变量 $i$。允许重复的无序三元组共有 220 个。它们的指数和互异，均小于 1200。`recover` 检查每个有序三元组都能由指数和恢复排序结果。],[Substitute $M^(e_i)$ for variable $i$. The 220 unordered triples with repetition have distinct exponent sums below 1200. The theorem `recover` checks that each ordered triple can be decoded from its sum into its sorted form.])
    #b([令系数绝对值之和的上界随表达式递归计算。加法取上界之和，乘法取积，整数倍取绝对倍数。对每份证书，Lean 检查两边编码值相等且两个上界之和小于 $M$。],[Bound the sum of absolute coefficients recursively by adding bounds at sums, multiplying at products and using absolute scalar factors. For each certificate Lean checks equality of both encoded values and that the sum of the bounds is less than $M$.])
    #boxnote[#b([两边相减，常数位是 $M$ 的倍数，绝对值又小于 $M$，故为零。除以 $M$ 并重复，所有位均为零。指数和互异，故原三次式的每个系数都相同。这就证明了引理 2。],[Subtract. The lowest digit is divisible by $M$ and has magnitude less than $M$, so it is zero. Divide by $M$ and repeat. Every digit vanishes. Distinct exponent sums give equality coefficient by coefficient, proving Lemma 2.])]
    #v(6pt)
    #small[#b([证明只依赖整数证书。半正定规划、线性规划与浮点舍入都只用于搜索。],[The proof uses the integer witnesses alone. The solvers and floating-point rounding are confined to discovery.])]

    #pagebreak()
    #top(b([8　由定位得到全局唯一性],[8　From localization to uniqueness]))
    #b([第十六篇在第 5 节的盒内证明了以下局部定理。存在第 1 节所列精度内的四个坐标 $a,b,c,d$。令 $W=((a,c),(a,d),(b,d))$，则在整个盒内],[Paper XVI proves the following local theorem on the box of Section 5. There are coordinates $a,b,c,d$ with the enclosures in Section 1. For $W=((a,c),(a,d),(b,d))$ and every $L$ in that box,])
    $ E(L)-E(W) &≥ ((i-a)^2+(j-b)^2+(k-c)^2+(l-d)^2)/48 \
                     &quad + 3/4000 (abs(x-i)+abs(y-l)). $
    #b([局部定理的两步分别控制端点合并和站点移动。将 $x,y$ 分别移到 $i,l$ 至少节省右端的绝对值项。合并后，在四维盒内对成本的二次余项作下界，再把极小点与当前点的中点代入，得到平方项。对应声明为 `saves16`、`strong16` 和 `sharp16`。],[The two steps of the local theorem control splitting and moving sites. Moving $x,y$ to $i,l$ saves at least the absolute-value term. After merging, a quadratic remainder estimate in the four-dimensional box applied at the midpoint with a minimizer gives the squared term. See `saves16`, `strong16` and `sharp16`.])
    #sec(b([定理 1 的证明],[Proof of Theorem 1]))
    #b([第十六篇给出的 $E(W)≤N$ 与精确比较 $N+6 dot 10^(-11)<C$ 表明，任何成本不高于 $W$ 的布局都适用第 5 节的结论。反射和重新编号均不改变成本。对相应的 $L$ 应用上式，右端所有非负项都必须为零，故],[Paper XVI gives $E(W)≤N$, and exact arithmetic gives $N+6 dot 10^(-11)<C$. Thus Section 5 applies to any layout costing at most $E(W)$. Reflection and relabelling preserve cost. For the resulting $L$, every nonnegative term in the bound must vanish. Hence])
    $ (i,j,k,l,x,y)=(a,b,c,d,a,d). $
    #b([这既排除了更优布局，又给出了全部等号情形。反过来，重新编号及镜像都保持最优性。由于 $b-a<d-c$，反射交换两个不同的端点跨度，两种方向不可能只靠重新编号重合。每种方向有 $3!$ 种编号，合计 $2 dot (3!) = 12$。证毕。],[This excludes any improvement and identifies every equality case. Conversely, relabelling and reflection preserve optimality. Since $b-a<d-c$, reflection exchanges unequal endpoint ranges, so the two orientations cannot coincide by relabelling. Each orientation admits $3!$ labellings, giving $2 dot (3!) = 12$ in total. This proves the theorem.])
    #small[#b([上述不等式还控制近优布局。只要成本不超过 $C$，适当反射和重新编号后，成本差同时控制站点的平方偏差与端点分离量。],[The estimate also gives stability. Up to the cutoff $C$, after orientation and relabelling the energy excess controls both squared site displacement and endpoint splitting.])]

    #pagebreak()
    #top(b([9　形式化证明与独立复算],[9　Formal proof and independent checks]))
    #b([完整工程使用 Lean 4.19.0 和 Mathlib v4.19.0，随稿提供全部本地依赖、六份证书、构建日志和脚本。下表给出复核顺序。],[The project uses Lean 4.19.0 and Mathlib v4.19.0. It includes all local dependencies, six certificates, build logs and scripts. The table gives entry points for review.])
    #tab((1fr,1.18fr),[#b([论证步骤],[Step])],[#b([文件或声明],[File or declaration])],
     [#b([公共区间],[Common interval])],[`active17`],
     [#b([单开、双开、全开放宽],[State costs and relaxation])],[`Bridge18.lean`],
     [#b([多项式编码的可靠性],[Soundness of encoding])],[`Rep.sound`, `equal`],
     [#b([六份整数恒等式],[Six integer identities])],[`CertABC18.lean` #b([等],[and five others])],
     [#b([低成本区域与反射],[Sublevel set and reflection])],[`Orient18.lean`],
     [#b([稳定性与全局分类],[Stability and classification])],[`tube18`, `global_quarter18`],
     [#b([带编号解的基数],[Cardinality with labels])],[`twelve18`])
    #b([构建遍历 206 个模块，366 条公理报告对应 331 个不同声明。报告中仅出现命题外延、经典选择和商类型公理。整数证书通过内核规约检查。],[The build covers 206 modules with 366 axiom reports for 331 distinct declarations. Only propositional extensionality, classical choice and quotient soundness occur in these reports. The kernel reduces the integer checks.])
    #v(4pt)
    #sec(b([独立算术核对],[Independent arithmetic checks]))
    #b([Python 程序从 Lean 源文件读取权重和线性式。它用有序下标的稀疏多项式逐项重算全部 $6 dot 220$ 个系数。另一程序用有理数求端点间的最短路，对平面下包络作多边形裁剪与积分，检查 774 个四等分网格布局和另外 24 个布局。],[A Python program reads weights and linear forms from the Lean files. It recomputes all $6 dot 220$ coefficients with sparse polynomials indexed by sorted tuples. A rational integration routine computes shortest paths between sites and clips polygons under lower envelopes of planes. It checks 774 quarter-grid layouts and 24 additional layouts.])
    #v(5pt)
    #boxnote[#b([积分还精确复现了六位小数参照布局和十二位小数中心布局的期望距离。两者相差约 $1.36 dot 10^(-14)$。有限次积分用于交叉复核，连续区域上的结论来自形式化证明。],[The integration also reproduces the exact costs at the six- and twelve-decimal trials. They differ by about $1.36 dot 10^(-14)$. These finite checks complement the formal proof over the continuum.])]

    #pagebreak()
    #top(b([10　结果的范围与复现],[10　Scope and reproduction]))
    #sec(b([数值界],[Numerical enclosures]))
    #b([第 1 节中的 $N$ 是有理数。直接对表中布局的八个开通状态积分得到],[The number $N$ in Section 1 is rational. Integrating the eight states at the tabulated layout gives])
    #align(center)[#text(size:11pt)[$ N = 47998431481583441913928919278961370553 / 192000000000000000000000000000000000000. $]]
    #b([这里给出的是全局极小值的上下界。定理没有断言最优坐标恰好等于截断小数。],[This supplies an enclosure of the global minimum. The coordinate centres need not be exact optimizers.])
    #sec(b([范围与下一问题],[Scope and next question]))
    #b([结论适用于连续单位路径、三条免费双向捷径和共同开通概率 $1/4$。下一问题是找出包含 $1/4$ 的最大概率区间，使得所有最优布局都保留这一四站结构。有限路径上捷径有单位长度，还须处理取整及最优端点是否精确重合。],[The result concerns three free bidirectional shortcuts on the continuous unit path at common probability $1/4$. A next question is the largest interval containing $1/4$ on which all optima retain this four-site structure. Unit-length shortcuts on finite paths require separate control of rounding and exact endpoint coincidence.])
    #sec(b([工程根目录下的复现命令],[Reproduction from the project directory]))
    #block(width:100%,inset:8pt,fill:rgb("#eef4f6"))[#set text(size:10pt)
    ```sh
    lake exe cache get
    lake env python3 verify.py --jobs 4 --build-dir check
    python3 -B checks/audit.py
    ```]
    #sec(b([本系列前置论文],[Earlier work in the series]))
    #small[
    1. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/f6763e9d061da4e090c560b43e0c6864eafec5dc/split")[Z. Zhang. Endpoint splitting and strict local optimality for three stochastic shortcuts. XVI (2026). ↗]
    2. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/70ccffdc7ce68b95e64a48472e0d2c7b67033aa0/coregap")[Z. Zhang. A common interval for three stochastic shortcuts and a sharp two-shortcut bound. XVII (2026). ↗]
    ]
    #v(5pt)
    #small[#b([Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、计算复核、制图和双语写作。本稿未经同行评审，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, numerical checks, figures and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.])]
  ]
}
