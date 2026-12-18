#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([开通概率接近四分之一时三条随机捷径的最优布局与不可微边界],[Optimal layouts and tie planes for three stochastic shortcuts near one-quarter availability])
  set document(title:if zh {"开通概率接近四分之一时三条随机捷径的最优布局与不可微边界"} else {"Optimal layouts and tie planes for three stochastic shortcuts near one-quarter availability"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXXIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 18 日],[WORKING MANUSCRIPT   /   18 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(15.6pt,15.6pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(1.18em,1.04em),justify:true,spacing:1.08em)
  show math.equation.where(block:true): set block(above:1.23em,below:1.23em)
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
  #sans(b([组合数学  /  网络优化   ·   第 33 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 33]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(20.5pt,20pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
  #b([在单位路径上安排三条独立开通的免费捷径。若每条开通概率与 $1/4$ 相差不超过 $10^(-11)$，则全部全局最优布局都使用四个站点。我们确定各边应分配的概率，证明定向后的坐标唯一，并给出坐标随概率变化的显式上界。],[We place three independent, zero-cost shortcuts on the unit path. When every opening probability lies within $10^(-11)$ of $1/4$, all global minima use four sites. We determine the assignment of rates, prove uniqueness of the oriented coordinates and bound their motion.])
  #align(center,image("phases.svg",width:99%))
  #note(b([图 1　左图为平均概率固定在 $1/4$ 时的截面，$A,B,C$ 表示三条边的开通概率。每个扇区内部有两个带编号最优解，橙色界线上除中心外有四个，中心有十二个。右图标出各边的概率排序，弧线相交处不能换乘。],[Figure 1. A section at mean rate $1/4$. Letters denote rates. Each open sector has two labelled optima, each orange ray has four away from the centre, and the centre has twelve. At right, the arcs show the rate assignment. Crossings are not junctions.]))
  #boxy[
    #b([在概率立方体内部，最小期望距离可微当且仅当三条概率两两不同。任意两条概率相等的平面同时决定最优解数量的变化与不可微的位置。],[In the open cube, minimum expected distance is differentiable exactly where the rates are pairwise distinct. The same planes govern both the count of minimizers and the failure of differentiability.])
  ]
  #pagebreak()
  #top([1],[模型与全局分类],[Model and global classification])
  #b([给定三对带编号的端点 $u_i=(l_i,r_i)$，其中 $0<=l_i<=r_i<=1$，$i in I={0,1,2}$。允许重复边、退化边和端点重合。活动的捷径双向免费，沿路径移动按长度计费。令 $D_S (u)$ 为恰好开通集合 $S$ 时两个独立均匀点间的平均最短距离。],[Choose labelled pairs $u_i=(l_i,r_i)$ with $0<=l_i<=r_i<=1$ for $i in I={0,1,2}$. Repeated edges, loops and coincident endpoints are allowed. Open shortcuts are free in both directions, and walking costs length. Let $D_S (u)$ be mean shortest distance between two independent uniform points with exactly $S$ open.])
  $ F_u (p) = sum_(S subset.eq I) D_S (u) ∏_(i in S) p_i ∏_(i in I ∖ S) (1-p_i), quad V(p)=min_u F_u (p). $
  #b([记 $Q=(1/4,1/4,1/4)$，$epsilon=10^(-11)$，$K={p: norm(p-Q)_infinity <= epsilon}$。各状态成本连续，布局集合紧致，故最小值可达。以下先把概率重新编号成 $p_0<=p_2<=p_1$，最后按原编号还原。],[Write $Q=(1/4,1/4,1/4)$, $epsilon=10^(-11)$ and $K={p: norm(p-Q)_infinity <= epsilon}$. The state costs are continuous on the compact layout space, so the minimum exists. Relabel the rates so $p_0<=p_2<=p_1$, then restore the original labels.])
  #sub([定理 1　所有最优布局],[Theorem 1. All minimizing layouts])
  #b([对每个 $p in K$，存在唯一一组标准坐标 $X=(a,b,c,d) in T$（第 3 节）满足下式，且 $W(X)$ 为全局最优布局。],[For each sorted $p in K$, there is a unique canonical point $X=(a,b,c,d)$ in the box $T$ of Section 3 with the following order and a globally optimal $W(X)$.])
  $ 0<a<b<c<d<1, quad b-a<d-c, $
  $ W(X)=((a,c),(a,d),(b,d)). $
  #b([所有带编号最优解恰为该布局及其镜像，再任意置换概率相等的标签。特别地，长边 $a d$ 取得最高概率。],[All labelled optima are obtained by reflection and by permutations preserving the rates. The longest shortcut $a d$ carries the highest rate.])
  #tab((2fr,1fr,1fr),b([概率关系],[Rates]),b([允许置换数],[Permutations]),b([最优解数],[Optima]),
    b([两两不同],[All distinct]),[1],[2],
    b([恰有两个相等],[Exactly two equal]),[2],[4],
    b([全部相等],[All equal]),[6],[12])
  #pagebreak()
  #top([2],[概率变化如何影响比较],[How costs change with rates])
  #sub([定理 2　坐标稳定性与不可微边界],[Theorem 2. Stability and tie planes])
  #b([设 $p,q in K$ 都按第 1 节排序，$X(p)$ 为相应的标准坐标。则],[For sorted $p,q in K$, let $X(p)$ denote the canonical point. Then])
  $ norm(X(p)-X(q))_infinity <= 1800 norm(p-q)_infinity, $
  $ 0<=F_(W(X(p))) (q)-V(q)<=64800 norm(p-q)_infinity^2. $
  #b([在 $K$ 内部，$V$ 可微当且仅当三条概率两两不同。可微时，其导数可通过先固定最优布局再求导得到。若 $p_0=p_2$，取 $i=0$。若 $p_2=p_1$，取 $i=2$。在任一情形，对仍为合法概率的两侧扰动 $t>=0$，均有],[In the interior of $K$, $V$ is differentiable precisely at pairwise distinct rates. There its derivative is obtained by holding the optimal layout fixed. Take $i=0$ if $p_0=p_2$ and $i=2$ if $p_2=p_1$. For either tie and every $t>=0$ keeping both vectors feasible,])
  $ 2V(p)-V(p+t e_i)-V(p-t e_i) >= t/4000. $
  #sub([比较引理],[Comparison lemma])
  #b([记 $G_(u v)=F_u-F_v$。若每个状态都有 $|D_S (u)-D_S (v)|<=B$，则对任意两个概率向量有],[Let $G_(u v)=F_u-F_v$. If every state satisfies $|D_S (u)-D_S (v)|<=B$, then for any two feasible vectors])
  $ |G_(u v) (p)-G_(u v) (q)|<=6 B norm(p-q)_infinity. $
  #b([逐个改变概率。固定其余两项，一个条件期望差在 $[-B,B]$ 内，故相应斜率的绝对值至多 $2B$。三次相加即得。任意布局都可取 $B=1$。若每个端点的位移至多为 $D$，则可取 $B=6D$。沿原最短路行走，在每条用到的捷径两端各补一段，再交换新旧布局即可。每条边最多使用一次。],[Change one coordinate at a time. Conditional differences lie in $[-B,B]$, giving slopes bounded by $2B$. Sum over the three coordinates. We can always take $B=1$. If each endpoint moves by at most $D$, take $B=6D$. Follow a shortest route and add a detour at both ends of each shortcut used, then interchange the layouts. Each edge need be used at most once.])
  #pagebreak()
  #top([3],[从六个端点约化到四个站点],[From six endpoints to four sites])
  #b([以下坐标均为精确有理数。记 $C$ 为下式给出的点，$R$ 为以 $(.174771,.281289,.681191,.832689)$ 为中心、半径为 $10^(-3)$ 的闭立方体。],[All displayed coordinates are rational. Let $C$ be the point below. Let $R$ be the closed cube of radius $10^(-3)$ about $(.174771,.281289,.681191,.832689)$.])
  $ C=10^(-12)(174770954648,281288827615, \
                  681191163258,832688881121). $
  #b([以下使用 #prior("16") 与 #prior("18") 的已核验结论。$Q$ 下的标准最优点 $Y$ 距 $C$ 小于 $4 dot 10^(-12)$。若 $F_u (Q)<=0.2499918307$，则经过反射与重排，$u$ 可写为],[We use the certified results of #prior("16") and #prior("18"). The canonical optimum $Y$ at $Q$ is within $4 dot 10^(-12)$ of $C$. If $F_u (Q)<=0.2499918307$, reflection and relabelling put $u$ in the form])
  $ L=((a,c),(x,y),(b,d)), quad X=(a,b,c,d) in R, $
  #b([其中 $x,y$ 分别在第一和第四坐标的区间内。该区域内有两条下界。],[where $x,y$ lie in the first and fourth intervals of $R$. In this region,])
  $ F_L (Q)-F_(W(X)) (Q) &>= 3/4000 (|x-a|+|y-d|), \
    F_(W(X)) (Q)-F_(W(Y)) (Q) &>= norm(X-Y)_2^2/48. $
  #b([现在令 $u$ 为 $p in K$ 时的任意最优布局。第 2 节的比较引理给出 $F_u (Q)<=V(Q)+6epsilon$。而 $F_(W(C)) (Q)$ 低于上述门槛超过 $6 dot 10^(-11)$，从而可以应用约化。同步置换概率与布局的标签不改变目标。],[For any minimizer $u$ at $p in K$, Section 2 gives $F_u (Q)<=V(Q)+6epsilon$. The cost of $W(C)$ at $Q$ is more than $6 dot 10^(-11)$ below the cutoff, so the reduction applies. Relabelling the layout and rates together preserves the objective.])
  #b([令 $E=|x-a|+|y-d|$。合并端点引起的比较误差至多 $36epsilon E$，严格小于正分裂的代价，故 $E=0$。再令 $D=norm(X-Y)_infinity$，得 $D^2/48<=36epsilon D$。所以 $D<=1728epsilon$，最优坐标落在小立方体 $T={X:norm(X-C)_infinity<=10^(-6)}$ 中。],[Set $E=|x-a|+|y-d|$. Merging changes the comparison by at most $36epsilon E$, less than the cost of any positive split. Thus $E=0$. Next $D=norm(X-Y)_infinity$ satisfies $D^2/48<=36epsilon D$. Hence $D<=1728epsilon$ and $X$ belongs to the smaller cube $T={X:norm(X-C)_infinity<=10^(-6)}$.])
  #pagebreak()
  #top([4],[为什么最长边取得最高概率],[Why the longest edge gets the top rate])
  #b([固定 $X in R$，略去 $W(X)$，用下标数字串表示开通集合。设 $s=j-i$，$v=b-a$，并记],[Fix $X in R$. Suppress $W(X)$ and use strings of indices for open sets. Put $s=j-i$, $v=b-a$ and define])
  $ g_(i j) &= -s(1-s)/2-s^3/12+s(i+j-1)^2/2, \
    12L &= -12a c-12a d+24a+3c^2+6c d-3c v \
        &quad -12c-9d^2+3d v+12d+9v^2-6v. $
  #b([由于 $0<v<=min(c-b,d-c)$，#prior("32") 的状态公式适用。下表给出各状态相对 $D_emptyset=1/3$ 的变化。],[Since $0<v<=min(c-b,d-c)$, the state formula in #prior("32") applies. Subtract $D_emptyset=1/3$ to obtain the entries below.])
  #tab((1fr,3fr,1fr,3fr),[$S$],[$D_S-1/3$],[$S$],[$D_S-1/3$],
    [0],[$g_(a c)$],[01],[$g_(a c)+g_(c d)$],
    [1],[$g_(a d)$],[12],[$g_(b d)+g_(a b)$],
    [2],[$g_(b d)$],[02],[$g_(a c)+g_(c d)+v L$],
    [$emptyset$],[$0$],[012],[$g_(a b)+g_(b c)+g_(c d)$])
  #b([交换 $i,j$ 的概率，交换前成本减去交换后成本等于 $(p_i-p_j)L_(i j)$。展开独立开通的权重得到],[The cost before swapping rates $i,j$ minus the cost afterwards equals $(p_i-p_j)L_(i j)$. Expanding the independent weights gives])
  $ L_(0 2)&=(1-p_1)(D_0-D_2)+p_1(D_(0 1)-D_(1 2)), \
    L_(2 1)&=(1-p_0)(D_2-D_1)+p_0(D_(0 2)-D_(0 1)). $
  #b([代入 $C,Q$ 后，有理数运算给出两者都至少为 $3/10000$。在 $T times K$ 内，状态变化使每个差值至多改变 $12 dot 10^(-6)$，权重变化再贡献至多 $2epsilon$。故两系数均大于等于 $1/4000$。任何逆序都可通过交换严格改进，因此最优布局必须满足 $p_0<=p_2<=p_1$。],[At $C,Q$ exact substitution gives both coefficients at least $3/10000$. On $T times K$, each state difference changes by at most $12 dot 10^(-6)$ and reweighting contributes at most $2epsilon$. Both coefficients thus exceed $1/4000$. A swap strictly improves any adjacent inversion, forcing $p_0<=p_2<=p_1$ at optimality.])
  #pagebreak()
  #top([5],[用放大的线段证明唯一性],[Uniqueness by rescaling a segment])
  #b([对 $X,Y in T$，令 $M=(X+Y)/2$，$Z=(Y-X)/2$，$D=norm(X-Y)_infinity$，并写 $f_p (X)=F_(W(X)) (p)$。考虑中点差],[For $X,Y in T$ put $M=(X+Y)/2$, $Z=(Y-X)/2$, $D=norm(X-Y)_infinity$ and write $f_p (X)=F_(W(X)) (p)$. Consider the midpoint difference])
  $ B_p (r)= f_p (M+r Z)+f_p (M-r Z)-2 f_p (M). $
  #b([由 #prior("16") 的中点估计，$B_Q (1)>=norm(X-Y)_2^2/48$。直接扰动概率会产生与 $D$ 无关的误差。为保留二次下界，先在较大区域上做比较。],[By the midpoint estimate of #prior("16"), $B_Q (1)>=norm(X-Y)_2^2/48$. A direct perturbation bound incurs an error independent of $D$. To keep a quadratic bound, first compare on a larger region.])
  #sub([放大与缩回],[Scaling out and back])
  #b([若 $D>0$，取 $r=1/(1000D)$。此时 $norm(r Z)_infinity=1/2000$。中点距 $R$ 中心至多 $10^(-6)+5 dot 10^(-7)$，故放大后的整段仍在 $R$ 内。第 4 节的每个状态都是坐标的至多三次多项式。相加时奇次项消去，减去中点值的两倍后只余二次项。],[For $D>0$ take $r=1/(1000D)$. Then $norm(r Z)_infinity=1/2000$. The midpoint is within $10^(-6)+5 dot 10^(-7)$ of the centre of $R$, so the enlarged segment stays in $R$. Each state in Section 4 is at most cubic in the sites. The odd powers cancel, and subtracting twice the midpoint value leaves only the quadratic term.])
  $ B_p (r)=r^2 B_p (1), quad |B_p (r)-B_Q (r)| <=12 epsilon. $
  #b([第二式来自第 2 节的两次比较，各取 $B=1$。除以 $r^2$ 得到],[The second bound uses Section 2 twice with $B=1$. Divide by $r^2$ to get])
  #boxy[$ B_p (1) >= (1/48-12 dot 10^6 epsilon) D^2 >= D^2/50. $]
  #b([当 $D=0$ 时等式显然成立。若两个不同的标准点都最优，其中点将严格更好，矛盾。],[For $D=0$ equality holds. If two distinct canonical points were both optimal, their midpoint would strictly improve the cost.])
  #pagebreak()
  #top([6],[从唯一坐标到精确计数],[From unique sites to exact counts])
  #sub([定理 1 的证明],[Proof of Theorem 1])
  #b([取任一全局最优布局。第 3 节给出镜像方向、边的排列以及 $T$ 中的四个坐标。同步重排后的概率由第 4 节强制排好序。三个概率的有序序列唯一，所以一旦输入已排序，最后的置换只能在相等的概率之间进行。第 5 节证明所有最优布局得到同一个 $X$。],[Take any global minimizer. Section 3 selects an orientation, a labelling and four coordinates in $T$. Section 4 forces the simultaneously relabelled rates into sorted order. The sorted list of three rates is unique. Thus for sorted input the final permutation can only exchange equal rates. Section 5 gives the same $X$ for every minimizer.])
  #b([反过来，镜像保持均匀分布和路径长度，交换相等概率的标签保持各状态权重。因此得到的布局全都最优。还需排除重复计数。],[Conversely, reflection preserves the uniform law and path lengths, while permuting equal rates preserves the state weights under relabelling. All resulting layouts are optimal. It remains to rule out double counting.])
  #boxy[
    #b([四个站点严格递增，因此三条边不同，非平凡置换必改变带编号布局。镜像把外侧两段长度 $b-a$ 和 $d-c$ 对调，二者严格不等。即使忽略标签，也能区分这两个方向。],[The four sites are strictly ordered, so the edges are distinct and every nonidentity permutation changes the labelled layout. Reflection exchanges the two unequal outer gaps $b-a$ and $d-c$. The orientations remain distinct even if labels are suppressed.])
  ]
  #b([于是若每个不同的概率值 $z$ 出现 $m_z$ 次，最优布局总数为],[Consequently, writing $m_z$ for the multiplicity of each distinct rate $z$, the number of labelled minimizers is])
  $ 2 ∏_z m_z ! in {2,4,12}. $
  #sub([例　只改变标签],[Example. A change of labels])
  #b([在 $p_0=p_2<p_1$ 时，边 $a d$ 只有一种标签选择，$a c$ 与 $b d$ 有两种分配。两个方向各给两个解。若稍微拉开这两个概率，每个方向只剩一种分配。],[When $p_0=p_2<p_1$, the edge $a d$ has one possible label and the pair $a c,b d$ has two assignments. Each orientation gives two optima. Separating the tied rates leaves one assignment per orientation.])
  #pagebreak()
  #top([7],[固定布局的误差与可微性],[Error from holding the layout fixed])
  #b([令 $p,q in K$ 同时满足 $p_0<=p_2<=p_1$ 与 $q_0<=q_2<=q_1$。记 $s=norm(p-q)_infinity$，$X=X(p)$，$Y=X(q)$，$D=norm(X-Y)_infinity$。],[Take $p,q in K$ with $p_0<=p_2<=p_1$ and $q_0<=q_2<=q_1$. Set $s=norm(p-q)_infinity$, $X=X(p)$, $Y=X(q)$ and $D=norm(X-Y)_infinity$.])
  #sub([移动坐标的代价],[Cost of moving the sites])
  #b([由于 $X$ 在 $p$ 时最优，中点的成本不低于 $f_p (X)$。由第 5 节的下界和 $Y$ 在 $q$ 时的最优性得],[Optimality of $X$ at $p$ puts the midpoint cost above or equal to $f_p (X)$. Section 5 and optimality of $Y$ at $q$ give])
  $ D^2/50 &<= B_p (1) <= f_p (Y)-f_p (X) \
    &<= [f_p (Y)-f_p (X)]-[f_q (Y)-f_q (X)] \
    &<= 36 D s. $
  #b([最后一步使用第 2 节引理，取 $B=6D$。无论 $D$ 是否为零，均得 $D<=1800s$。上式中两个非负损失之和受控，因此还得到],[The last step uses Section 2 with $B=6D$. This yields $D<=1800s$, including when $D=0$. Since the bound controls the sum of two nonnegative losses, it also gives])
  $ 0<= f_q (X)-V(q)<=36 D s<=64800 s^2. $
  #sub([严格排序区域内部],[Inside a strict ordering region])
  #b([若 $p$ 在立方体内部且三个概率互异，取足够小的邻域可保持排序。固定 $X$ 后，$f_q (X)$ 是关于 $q$ 的多项式，在 $q=p$ 与 $V$ 相等。二次误差除以 $s$ 趋于零，所以二者在 $p$ 具有相同的弗雷歇导数。置换坐标为可逆线性变换，结论适用于所有六种排序。],[At an interior point $p$ with distinct rates, the ordering persists in a neighbourhood. With $X$ fixed, $f_q (X)$ is polynomial in $q$ and equals $V$ at $p$. The quadratic error divided by $s$ tends to zero, giving the same Fréchet derivative at $p$. A permutation of coordinates is invertible and linear, so this applies to all six orderings.])
  #note(b([例如 $p=(1/4-h,1/4+h,1/4)$，$h=5 dot 10^(-12)$。与 $Q$ 的标准最优点相比，各坐标变化不超过 $9 dot 10^(-9)$。],[For instance, take $p=(1/4-h,1/4+h,1/4)$ with $h=5 dot 10^(-12)$. No site moves by more than $9 dot 10^(-9)$ from the canonical optimum at $Q$.]))
  #pagebreak()
  #top([8],[概率相等处的折角],[A corner at every tie])
  #b([现在假设有两个相邻的排序概率相等。取 $(i,j)=(0,2)$ 或 $(2,1)$，满足 $p_i=p_j$，并令 $u=W(X(p))$。记 $p^+=p+t e_i$，$p^-=p-t e_i$，其中 $t>=0$ 且两侧概率均合法。],[Suppose two consecutive sorted rates are equal. Choose $(i,j)=(0,2)$ or $(2,1)$ with $p_i=p_j$ and let $u=W(X(p))$. Write $p^+=p+t e_i$ and $p^-=p-t e_i$ for $t>=0$ keeping both vectors feasible.])
  #sub([正向交换，反向保留],[Swap on one side and keep on the other])
  #b([在正向扰动下，将布局 $u$ 的第 $i,j$ 条边交换，记所得布局为 $u'$。交换系数仅依赖第三条边的概率与原坐标，故第 4 节的下界仍然适用。反向扰动直接保留 $u$。],[On the positive side let $u'$ be the layout obtained by interchanging edges $i,j$ in $u$. The swap coefficient depends only on the third rate and the original sites, so the lower bound from Section 4 still holds. Keep $u$ on the negative side.])
  $ V(p^+) &<= F_(u') (p^+) = F_u (p^+) - t L_(i j), \
    V(p^-) &<= F_u (p^-). $
  #b([固定布局的成本对单个概率是仿射函数。两式相加即得],[For a fixed layout the cost is affine in any single rate. Adding yields])
  #boxy[$ 2 V(p) - V(p^+) - V(p^-) >= t/4000. $]
  #b([若 $V$ 在 $p$ 可微，则两次扰动的一阶项相消，左端应为 $o(t)$，矛盾。三条概率全相等时两种交换均可采用。由置换对称性，所有相等平面都已覆盖。结合第 7 节即证定理 2。],[If $V$ were differentiable at $p$, the two first-order terms would cancel and the left side would be $o(t)$, a contradiction. At a triple tie either swap works. Permutation symmetry covers every tie plane. Together with Section 7 this proves Theorem 2.])
  #note(b([无需假设两侧试探布局仍然最优。例如在 $Q$，取 $t=5 dot 10^(-12)$，上述对称差至少为 $1.25 dot 10^(-15)$。],[Neither trial layout needs to remain optimal. At $Q$, for example, $t=5 dot 10^(-12)$ gives a symmetric deficit of at least $1.25 dot 10^(-15)$.]))
  #pagebreak()
  #top([9],[核验范围与复现],[Scope and reproducibility])
  #b([本文对 $K$ 内每个概率向量比较全部合法布局。半径 $10^(-11)$ 由充分估计得到，未证明最大。#prior("19") 讨论三条概率共同变化的情形。本文允许三条概率独立变化，但尚未把此分类延伸到 #prior("32") 研究的较低概率区域。],[The comparison ranges over every feasible layout at each rate vector in $K$. The radius $10^(-11)$ is sufficient and has not been shown maximal. #prior("19") treats a common rate. Here all three rates can vary independently. This classification does not reach the lower-rate region studied in #prior("32").])
  #sub([Lean 4.19.0 与 Mathlib],[Lean 4.19.0 and Mathlib])
  #b([入口文件为 #code([ChambersMain.lean])，以下定理均在 #code([LimitPath.Split33]) 命名空间内。],[Start with #code([ChambersMain.lean]). These declarations are in the namespace #code([LimitPath.Split33]).])
  #tab((1.03fr,1.35fr),b([声明],[Declaration]),b([覆盖范围],[Coverage]),
    code([chambers]),b([排序后的全部最优布局],[All optima for sorted rates]),
    code([classification]),b([闭立方体上的精确计数],[Counts on the closed cube]),
    code([lipschitz, envelope]),b([坐标位移与二次误差],[Displacement and quadratic error]),
    code([derivative, corners]),b([导数与折角下界],[Derivative and corner bound]),
    code([phase_diagram]),b([内部的可微性判据及计数],[Interior criterion and counts]))
  #b([核验记录覆盖 225 个模块，其中 138 个复用相同依赖的既有记录。411 项公理报告涉及 374 个不同声明，仅涉及 Lean 标准公理。独立的有理多边形积分另核对了 128 个恒等式。抽样检验不参与全称证明。],[The log covers 225 modules, reusing records for 138 unchanged dependencies. The 411 axiom reports cover 374 distinct declarations and use only standard Lean axioms. Independent rational polygon integration checked 128 identities at sample points. The proofs do not rely on sampling.])
  #note(b([Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, computation, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.]))
  ]
}
