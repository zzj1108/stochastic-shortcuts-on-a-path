#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f76")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([路径图上两条随机捷径的临界指数谱],[The exponent spectrum for two stochastic shortcuts on a path])
  set document(title: title,author: "Zijia Zhang")
  set page(paper: "a4",margin:(left:20mm,right:20mm,top:22mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:muted,weight:"bold")
      #if counter(page).get().first() <= 3 {b([01  /  临界指数谱 · 形式化证明],[01  /  EXPONENT SPECTRUM · FORMAL PROOF])} else {text(fill:rust,b([02  /  临界值分布 · 形式化证明],[02  /  LIMIT LAW · FORMAL PROOF]))}
      #h(1fr) ZIJIA ZHANG   /   2026.12.13
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans, size:8.5pt,fill:muted)
      #b([研究工作稿  ·  未经同行评审],[WORKING MANUSCRIPT  ·  NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(11.55pt,12.1pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(8pt,6.6pt),justify:true,spacing:0.81em)
  show math.equation.where(block:true): set block(above:0.62em,below:0.62em)
  let sectionTitle(t)=block(above:12pt,below:6pt,text(font:sans,weight:"bold",size:14pt,fill:teal,t))
  let top(t)=block(above:0pt,below:10pt,text(font:sans,weight:"bold",size:20pt,fill:navy,hyphenate:false,t))
  let tag(t)=text(font:sans,fill:teal,weight:"bold",t)
  let note(t)=block(width:100%,inset:(x:11pt,y:8pt),fill:rgb("#edf6f5"),stroke:(left:2.3pt+teal),t)
  let small(t)=block(text(size:b(9.3pt,9.8pt),fill:muted,t))
  let src=link("https://www.alphaxiv.org/abs/2611.stochastic-shortcuts-path-layout")[alphaXiv 2611.stochastic-shortcuts-path-layout]
  [
    #top(title)
    #text(font:sans,size:11.6pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,size:9.5pt,fill:muted)[#b([组合优化 · 最短路 · 佩尔方程],[Combinatorial optimization · shortest paths · Pell equations])]
    #v(4pt)
    #note[
      #tag(b([主要定理],[Main theorem])) #b([设 $p_n$ 为下述模型的首个临界概率。能在子序列上实现的幂律指数恰好组成闭区间 $[1,2]$。更强地，任给实数 $1<alpha<2$ 和 $C>0$，存在严格递增的整数列 $n_i$，使],[Let $p_n$ be the first transition probability in the model below. The set of subsequential power-law exponents is precisely $[1,2]$. For every real $1<alpha<2$ and every $C>0$, there are strictly increasing integers $n_i$ such that])
      $ n_i^alpha p_(n_i) arrow.r C. $
      #b([系数可以任意指定这一结论仅限于开区间。],[The assertion about arbitrary coefficients applies only to the open interval.])
    ]
    #sectionTitle(b([1　哪一次相交决定了最优布局的改变？],[1   Which crossing changes the optimum?]))
    #b([在顶点为 $0,dots,n-1$ 的无向路径上预设两条不同的捷径，各自连接不相邻的顶点，允许共用端点。所有边长度为一。两条捷径独立地以概率 $p$ 开通，状态揭晓后选择最短路。记 $W$ 为无序顶点对的距离总和，$g(e)$ 为只加入 $e$ 时 $W$ 的减少量。布局 $X=brace.l e,f brace.r$ 的两个指标为],[On the undirected path with vertices $0,dots,n-1$, choose two distinct shortcuts, each joining nonadjacent vertices. They may share an endpoint. All lengths are one. Shortcuts are available independently with probability $p$. Routes are chosen after availability is known. Let $W$ sum distances over unordered vertex pairs and let $g(e)$ be the reduction from adding $e$ alone. For layout $X=brace.l e,f brace.r$ write])
    $ S_X=g(e)+g(f), quad T_X=W(P_n)-W(P_n+e+f). $
    #b([期望收益为 $p(1-p)S_X+p^2 T_X$。除以 $p>0$ 后得到直线 $(1-p)S_X+p T_X$。当 $p$ 足够小时，按字典序最大的 $(S_0,T_0)$ 最优。两指标相同的布局始终打平。令 $L=S_0-S_X$，$H=T_X-T_0$。首个能改变最优性的交点是],[The expected saving is $p(1-p)S_X+p^2 T_X$. Dividing by $p>0$ gives the line $(1-p)S_X+p T_X$. The lexicographically largest profile $(S_0,T_0)$ wins for small positive $p$. Identical profiles tie throughout. Put $L=S_0-S_X$ and $H=T_X-T_0$. The first crossing that changes the optimum is])
    $ p_n=min_(X: L>0, H>0) L/(L+H). quad (1) $
    #b([空集表示没有内部转变。以下只考虑临界值存在的规模。],[An empty minimum means no interior transition. We consider sizes for which the threshold exists.])
    #sectionTitle(b([2　区间的两端],[2   The two endpoints]))
    #b([称指数 $alpha$ 可实现，若有固定常数 $0<A<=B<infinity$，使任意大的某些 $n$ 满足 $A<=n^alpha p_n<=B$。这等价于在某条严格递增的子序列上 $p_n=Theta(n^(-alpha))$。前作 \[1\] 的定理 1 和 2 给出],[An exponent $alpha$ occurs if fixed $0<A<=B<infinity$ satisfy $A<=n^alpha p_n<=B$ at arbitrarily large sizes. Equivalently, $p_n=Theta(n^(-alpha))$ on a strictly increasing subsequence. Theorems 1 and 2 of the preceding paper \[1\] give])
    $ c_0 n^(-2) <= p_n <= C_0 n^(-1) quad #b([对所有充分大的 $n$ 成立。],[for all sufficiently large $n$.]) $
    #b([因此 $alpha<1$ 时归一化量趋于零，$alpha>2$ 时趋于无穷。前作的佩尔初值 $(7,5)$ 与 $(21,15)$ 分别实现指数 1 与 2，后一列满足 $n^2p_n arrow.r 28+20sqrt(2)$。剩下的问题是如何连续地填满两个端点之间的指数。],[Thus the normalized quantity tends to zero for $alpha<1$ and to infinity for $alpha>2$. The Pell seeds $(7,5)$ and $(21,15)$ attain orders 1 and 2 respectively, with $n^2p_n arrow.r 28+20sqrt(2)$ on the latter. It remains to fill the entire interval between the two endpoints.])
    #small[\[1\] Z. Zhang. #emph[The First Change of Optimal Layout for Two Independently Available Shortcuts on a Path.] #src (2026).]
  ]
  [
    #sectionTitle(b([证明思路],[Idea of the construction]))
    #b([在前作的两类例子中，三个最好的候选捷径之间的单边收益差为 0 或 1。我们的做法是让这个差随 $n$ 增大，同时保持它远小于 $n$。这样既能调节交点，又能保证其他布局来不及在这一交点前取胜。],[The two earlier examples have a gap of zero or one between the best individual shortcuts. We let the gap grow while keeping it small compared with $n$. This makes the crossing adjustable while keeping every outside layout from winning earlier.])
    #b([例如，取 $alpha=3/2$，可以分别构造子序列使 $n^(3/2)p_n$ 趋于 $1/10$、$1$ 或 $100$。这些极限描述选出的路径规模。第 4 页开始另行研究依次遍历所有规模时的分布。],[For example, at $alpha=3/2$ separate subsequences give limits $1/10$, $1$ or $100$ for $n^(3/2)p_n$. Part II studies the distinct question of how often different scales occur.])
  ]
  pagebreak()
  [
    #top(b([可变收益差与全局比较],[Variable gaps and global comparison]))
    #sectionTitle(b([3　三个中心候选],[3   Three central shortcuts]))
    #b([设 $n=2(ell+m+1)$，$ell>=0$，$m>=3$。令 $a=ell$，$b=a+2m+1$，考虑],[Write $n=2(ell+m+1)$ with $ell>=0$, $m>=3$. Put $a=ell$, $b=a+2m+1$ and take])
    $ q=(a,b), quad u=(a,b-1), quad v=(a+1,b). $
    #image("centers.svg",width:100%)
    #align(center, text(size:9pt,fill:muted,b([左为初始布局，右为最先赶上的布局。弧线交点不代表顶点。],[Initial layout (left) and first rival (right). Arcs cross without a vertex.])))
    #b([由反射对称性与 \[1\] 的式 (5)、(8)，有],[By reflection and equations (5) and (8) of \[1\],])
    $ d &= g(q)-g(u)=g(q)-g(v)=ell(ell+1)-m(m-1)/2, \
      J &= T(u,v)-T(q,u)=(ell+1)(m-ell-1). $
    #note[
      #tag(b([可变差引理],[Variable-gap lemma])) #b([若 $ell$、$m$、$m-ell$ 均与 $n$ 同阶，且 $0<d=o(n)$，则沿此序列对一切充分大的 $n$，初始布局为 $brace.l q,u brace.r$ 或其镜像，$brace.l u,v brace.r$ 最先追平并超越，故],[If $ell$, $m$ and $m-ell$ are each of order $n$, and $0<d=o(n)$, then eventually $brace.l q,u brace.r$ or its reflection is initial, and $brace.l u,v brace.r$ first ties and overtakes it. Thus])
      $ p_n=d/(d+J). quad (2) $
    ]
    #b([*证明。* 对每个合法的 $j$，令 $ell_j=n/2-j-1$，$A_j,B_j$ 分别是跨度 $2j+1,2j$ 的最大单边收益。记 $d_j=ell_j(ell_j+1)-j(j-1)/2$。由 \[1\] 的式 (6)，相邻差为],[*Proof.* For legal indices put $ell_j=n/2-j-1$. Let $A_j,B_j$ be the best single gains at spans $2j+1,2j$ and set $d_j=ell_j(ell_j+1)-j(j-1)/2$. Equation (6) of \[1\] gives])
    $ d_(j+1)-d_j=-2ell_j-j, quad A_(j+1)-A_j=2d_j-(n-2), quad B_(j+1)-B_j=2d_j-j. $
    #b([两列收益的一阶差严格递减。在 $j=m$ 时均为负，绝对值至少为 $n$ 的某个固定正倍数。在 $j=m-1$ 时，代入 $d_(m-1)=d+2ell+m+1$，两者分别为 $2d+2ell+2$ 和 $2d+4ell+m+3$。因此每个奇偶类都在 $m$ 取到唯一的最优跨度，换到其他跨度至少损失 $eta n$，其中 $eta>0$ 与规模无关。],[Both rows have strictly decreasing increments. At $j=m$ both are negative of magnitude at least a fixed positive multiple of $n$. At $j=m-1$, substituting $d_(m-1)=d+2ell+m+1$ gives $2d+2ell+2$ and $2d+4ell+m+3$. Thus each parity class has a unique optimal span at index $m$. Any other span costs at least $eta n$ for a fixed $eta>0$.])

    #b([跨度 $k$ 固定时，收益中只有 $(k-1)l r$ 随左右尾长 $l,r$ 变化，见 \[1\] 式 (2)。偏离中心后乘积至少减少 1。减小 $eta$ 后，三条候选以外的每条边至多得到 $M-eta n$，其中 $M=g(q)$。因此 $S_0=2M-d$，任一含外部边的布局都有 $L>=eta n-d>=eta n/2$。],[For fixed span $k$ the only position-dependent term is $(k-1)l r$ in the left and right tails $l,r$ by (2) of \[1\]. Leaving a central position loses at least one in the product. Decreasing $eta$ if needed, every edge outside the triple gains at most $M-eta n$, where $M=g(q)$. Hence $S_0=2M-d$ and every outside layout has $L>=eta n-d>=eta n/2$.])

    #b([令 $R$ 为布局端点相对 $q$ 的最大对应位移。前作式 (4) 给出 $L>=c n R^2-C n$ 及 $H<=C n^2(R+1)$。在 $R$ 有界时用上面的线性损失，在 $R$ 足够大时用二次下界，都得到 $H/L=O(n)$。外部布局的交点至少为常数乘 $1/n$。三条候选中仅剩 $brace.l u,v brace.r$，它有 $L=d$、$H=J=Theta(n^2)$，所以交点是 $o(1/n)$，证明完毕。],[Let $R$ be the largest corresponding endpoint displacement from $q$. Equation (4) of \[1\] gives $L>=c n R^2-C n$ and $H<=C n^2(R+1)$. Use the linear loss just proved for bounded $R$ and the quadratic bound for large $R$. Both give $H/L=O(n)$, so outside crossings are bounded below by a positive multiple of $1/n$. The remaining pair $brace.l u,v brace.r$ has $L=d$ and $H=J=Theta(n^2)$. Its crossing is $o(1/n)$, proving (2).])
    #small[#tag(b([形式化版本],[Formal version])) #b([令 $w_0=min(ell,m)-2d$。Lean 的充分条件是 $m>=3$，$ell+1<=m$，$d>=1$，$n<=16w_0$，$2d<=w_0$，$J>6000n d$。这些常数方便核验，未作最优化。],[With $w_0=min(ell,m)-2d$, Lean uses $m>=3$, $ell+1<=m$, $d>=1$, $n<=16w_0$, $2d<=w_0$ and $J>6000n d$. These sufficient bounds are conservative.])]
  ]
  pagebreak()
  [
    #top(b([构造任意指数和系数],[Prescribing the exponent and coefficient]))
    #sectionTitle(b([4　用奇数放大佩尔解],[4   Odd dilations of Pell solutions]))
    #b([从 $(z,w)=(7,5)$ 开始，反复使用 $(z,w) mapsto (3z+4w,2z+3w)$。两坐标一直是正奇数，且 $z^2-2w^2=-1$，故 $w arrow.r infinity$，$z/w arrow.r sqrt(2)$。每一步另选奇数 $t>=3$，设],[Starting at $(z,w)=(7,5)$, iterate $(z,w) mapsto (3z+4w,2z+3w)$. Both entries remain positive and odd with $z^2-2w^2=-1$. Hence $w arrow.r infinity$ and $z/w arrow.r sqrt(2)$. At each step choose an odd $t>=3$ and put])
    $ ell=(t w-1)/2, quad m=(t z+1)/2, quad n=t(z+w)+2. $
    #b([放大后的范数为 $-t^2$。代入引理的精确表达式得到],[The dilated norm is $-t^2$. Substitution in the lemma gives])
    $ d=(t^2-1)/8, quad J=((t w+1)t(z-w))/4. quad (3) $
    #b([给定 $1<alpha<2$ 和 $C>0$，取],[For given $1<alpha<2$ and $C>0$, choose])
    $ beta=2/alpha-1, quad c=frac((2(sqrt(2)-1)C)^(1/alpha),sqrt(2)+1), quad t=2 floor(c w^beta/2)+3. $
    #b([因为 $0<beta<1$ 且 $0<=t-c w^beta<=3$，故 $t arrow.r infinity$，$t/w^beta arrow.r c$，$t/w arrow.r 0$。于是 $d/n=O(t/w)=o(1)$，三个长度比例均有正极限。式 (2) 最终适用。将分子分母同除以 $t^2 w^2/8$ 得],[Since $0<beta<1$ and $0<=t-c w^beta<=3$, we have $t arrow.r infinity$, $t/w^beta arrow.r c$ and $t/w arrow.r 0$. Thus $d/n=O(t/w)=o(1)$ and all three length ratios have positive limits. Equation (2) applies eventually. Dividing numerator and denominator by $t^2w^2/8$ gives])
    $ w^2p_n = frac(1-t^(-2), (1-t^(-2))w^(-2)+2(1+(t w)^(-1))(z/w-1)) arrow.r 1/(2(sqrt(2)-1)). $
    #b([又有 $n/w^(1+beta) arrow.r c(sqrt(2)+1)$ 且 $(1+beta)alpha=2$。故],[Also $n/w^(1+beta) arrow.r c(sqrt(2)+1)$ and $(1+beta)alpha=2$. We conclude that])
    $ n^alpha p_n = (n/w^(1+beta))^alpha w^2 p_n arrow.r frac((c(sqrt(2)+1))^alpha,2(sqrt(2)-1))=C. $
    #b([舍去有限前项即可。因 $w$ 严格递增而 $t$ 不减，规模严格递增。结合第 1 页的区间限制与端点，主要定理得证。Lean 采用便于检查的充分条件 $w>=2 000 000 t$，由 $t/w arrow.r 0$ 可知最终满足。],[Discard a finite prefix. The sizes increase strictly since $w$ increases and $t$ never decreases. Together with the endpoint argument this proves the main theorem. Lean uses the sufficient condition $w>=2 000 000 t$, which eventually follows from $t/w arrow.r 0$.])
    #small[#tag(b([构造样本　],[Construction sample   ])) $alpha=3/2$, $C=1$. #b([各行都满足充分条件，末列已舍入。],[Each row meets the sufficient bound. Only the last column is rounded.])]
    #set table(stroke:none,align:center)
    #block(above:3pt,below:4pt)[
      #set text(size:9.6pt)
      #table(columns:(0.6fr,1fr,3fr,1.6fr),inset:(y:2.3pt),fill:(a,y)=>if y==0 {rgb("#d8eaeb")} else if calc.odd(y) {rgb("#f1f5f6")},
        [$i$],[$t$],[$n$],[$n^(3/2)p_n$],
        [11],[401],[1 269 893 200 764],[1.00392092],
        [17],[13 589],[1 687 013 461 245 094 240],[1.00025972],
        [23],[461 549],[2 246 244 815 589 000 133 925 580],[1.00000954])
    ]
    #sectionTitle(b([5　可独立复算的有限例子],[5   An independently checkable finite example]))
    #b([取 $(z,w,t)=(239,169,7)$，得到 $n=2858$、$q=(591,2266)$、$d=6$、$J=145040$。这个规模小于上述充分条件，需要单独核验。对每条外部边 $e$，令 $D_e$ 为两个对应端点相对 $q$ 的位移绝对值之和。程序逐条验证],[Take $(z,w,t)=(239,169,7)$. Then $n=2858$, $q=(591,2266)$, $d=6$ and $J=145040$. This size is outside the sufficient bound and needs a separate check. For each outside edge $e$, let $D_e$ sum its absolute endpoint displacements from $q$. The program verifies])
    $ J(M-g(e)-d)-d binom(n,2)(D_e+1) >= 70 666 164 >0. $
    #b([在最短路中用 $q$ 和原路段模拟两条边，得 $H<=binom(n,2)(D_e+D_f)$。若另一条为中心候选，$D_f<=1$；若两条均为外部边，则相加两条不等式。因此所有外部布局满足 $J L>d H$。对 4,079,793 条外部边的检查与两次全源广度优先搜索给出 $p_(2858)=3/72523$。Lean 另以解析界证明同一临界值。],[Simulating both edges by $q$ and path segments gives $H<=binom(n,2)(D_e+D_f)$. If $f$ is special then $D_f<=1$. For two outside edges add the inequalities. Thus $J L>d H$ in all outside layouts. Checking 4,079,793 edges and using two all-sources breadth-first searches gives $p_(2858)=3/72523$. Lean independently proves the same threshold via analytic bounds.])
  ]
  pagebreak()
  [
    #top(b([按顶点数取样，临界概率如何分布？],[The distribution under sampling by size]))
    #b([本部分研究全部路径规模。Lean 以经验分布函数在连续点的收敛表述分布定理。记 $r=sqrt(2)$，$d=r-1$，$s=2-r$，$K=10+7r$，$h=4+3r$，$v=7/2-2r$。这里的 $d$ 是常数，与第一部分的收益差区别使用。],[Lean states this limit law as convergence of the empirical distribution function at continuity points. Write $r=sqrt(2)$, $d=r-1$, $s=2-r$, $K=10+7r$, $h=4+3r$ and $v=7/2-2r$. Here $d$ is a constant, distinct from the gap in Part I.])
    #note[
      #tag(b([分布定理],[Limit law])) #b([从 $1,dots,X$ 等概率选一个整数 $n$，忽略没有首交的有限多个规模。当 $X arrow.r infinity$ 时，$n p_n$ 的分布弱收敛到以下混合分布。先以各半概率选择偶数或奇数对应的函数，再把均匀分布于 $[0,1]$ 的 $x$ 代入。],[Sample an integer $n$ uniformly from $1,dots,X$, omitting the finitely many undefined sizes. As $X arrow.r infinity$, the law of $n p_n$ converges weakly to an equal mixture of $F_0(U)$ and $F_1(U)$ for $U$ uniform on $[0,1]$.])
    ]
    #grid(columns:(1fr,1fr),align:center,text(fill:teal,weight:"bold",b([偶数规模　$F_0(x)$],[Even sizes   $F_0(x)$])),text(fill:rust,weight:"bold",b([奇数规模　$F_1(x)$],[Odd sizes   $F_1(x)$])))
    #image("law.svg",width:100%)
    #small[#b([横轴 $x$ 是连续最优跨度到最近同类整数的距离，纵轴为 $n p_n$ 的极限值。虚线处存在跳跃，断点赋值不影响分布。],[The horizontal coordinate is the distance from the continuous optimal span to the nearest integer of the prescribed parity. The ordinate is the limiting scale of $n p_n$. Values at jumps do not affect the law.])]
    #align(center,table(columns:(1fr,1.45fr,1.8fr,1fr,1fr),align:center,stroke:none,inset:(y:3.1pt,x:3pt),fill:(a,y)=>if y==0 {rgb("#d8eaeb")} else if calc.odd(y) {rgb("#f1f5f6")},
      [#b([规模],[Size])],[$x$],[#b([函数值],[Value])],[#b([初始],[Initial])],[#b([对手],[Rival])],
      [$2k$],[$(0,s/2)$],[$r+(2+r)x$],[$Q E$],[$M E$],
      [$2k$],[$(s/2,d)$],[$K(d-x)$],[$Q E$],[$E E'$],
      [$2k$],[$(d,v)$],[$h x$],[$E E'$],[$M E$],
      [$2k$],[$(v,1)$],[$6-r+r x$],[$E E'$],[$M V$],
      [$2k+1$],[$(0,s)$],[$2+2r$],[$Q E$],[$T E$],
      [$2k+1$],[$(s,2d)$],[$K(x-s)$],[$Q R$],[$Q E$],
      [$2k+1$],[$(2d,1)$],[$2+2r$],[$Q R$],[$T V$]))

    #b([表中的坐标在下一页定义。奇数分支有两段平台，因此混合分布在 $2+2sqrt(2) approx 4.82843$ 处有质量],[The coordinates of the layouts are defined on the next page. The two flat pieces of the odd branch give an atom at $2+2sqrt(2) approx 4.82843$ of mass])
    $ (s+1-2d)/2=(5-3sqrt(2))/2 approx 0.37868. $
    #b([这意味着先令规模上界趋于无穷，再把该点周围的区间缩小，仍留下约 37.87% 的概率。对 $0<y<sqrt(2)$，混合分布的累积分布函数为 $y/K$。],[Thus about 37.87% remains in shrinking neighborhoods when the size limit is taken first. For $0<y<sqrt(2)$, the limiting cumulative distribution function equals $y/K$.])
  ]
  pagebreak()
  [
    #top(b([从最短路到整数坐标],[From shortest paths to lattice coordinates]))
    #sectionTitle(b([6　只需考虑有界的端点位移],[6   Bounded endpoint displacements suffice]))
    #b([设跨度为 $k$，端点为 $a,b$，用 $u=a+b-(n-1)$ 表示偏心量的两倍。前作的单边公式可精确写为],[For a shortcut of span $k$ with endpoints $a,b$, put $u=a+b-(n-1)$. Rewrite the single-edge formula of \[1\] exactly as])
    $ P(k)&=((k-1)(n-1-k)^2+(n-1-k)k^2)/4+(k^3+3k^2)/24, \
      g(e)&=P(k)+k/12-(k-1)u^2/4-bold(1)_(k " odd") (2n-k-1)/8. $
    #b([函数 $P$ 在区间内的最大点为 $kappa=2n-1-sqrt(2(n-1)^2+1)$，且 $-P''(k)=(2n-k-1)/4$。将跨度取整并置中最多损失 $O(n)$，故最优单边有 $k=kappa+O(1)$、$u=O(1)$。由前作的一致上界，首交布局满足 $L<=O(1/n) H$。与第 2 页的位移估计结合得 $R^2<=O(R+1)$，故初始和首交布局全都只有有界位移。],[The interior maximizer of $P$ is $kappa=2n-1-sqrt(2(n-1)^2+1)$, with $-P''(k)=(2n-k-1)/4$. Rounding and centering costs $O(n)$, so the best single edge has $k=kappa+O(1)$ and $u=O(1)$. The uniform upper bound gives $L<=O(1/n)H$ at the first crossing. The displacement estimates on page 2 imply $R^2<=O(R+1)$, so both initial and first-crossing layouts have bounded offsets.])

    #b([取最接近 $kappa$ 且与 $n-1$ 同奇偶的整数 $k_0$，令 $x=abs(kappa-k_0)$，$sigma$ 为 $kappa-k_0$ 的符号，零时取 1。把每条边写作 $(i,u)$，其中 $k=k_0+sigma i$，$i equiv u mod 2$。记 $epsilon=n mod 2$，$A=r/8$，$B=(3-2r)/4$，$D=2d$。在任意固定有界范围内泰勒展开得到],[Take $k_0$ nearest to $kappa$ with the parity of $n-1$. Let $x=abs(kappa-k_0)$ and $sigma$ be the sign of $kappa-k_0$, taking 1 at zero. Encode an edge by $(i,u)$ where $k=k_0+sigma i$ and $i equiv u mod 2$. Write $epsilon=n mod 2$, $A=r/8$, $B=(3-2r)/4$ and $D=2d$. Taylor expansion uniformly on any fixed box gives])
    $ f(i,u)=(i-x)^2+D u^2+bold(1)_(i equiv epsilon mod 2), quad
    g(e)=P(kappa)+kappa/12-A n f(i,u)+O(1). $
    #small[$Q=(0,0)$, $E=(1,1)$, $E'=(1,-1)$, $M=(-1,-1)$, $R=(2,0)$, $T=(0,-2)$, $V=(2,2)$.]
    #sectionTitle(b([7　两条捷径同时开通时的首项],[7   The joint gain to leading order]))
    #b([对边对 $Y$，记 $a_*=abs(Delta i)$，$b_*=abs(Delta u)$。则相对最优单边收益 $M_0$，有],[For pair $Y$ put $a_*=abs(Delta i)$, $b_*=abs(Delta u)$. Relative to the best single gain $M_0$,])
    $ T_Y=M_0+B n^2 G_Y+O(n), quad G_Y=a_*+r b_*+r(min(a_*,b_*)-2)_+. $
    #b([将路径缩放到单位长度。极限端点是 $rho=d/2$ 和 $1-rho$，跨度为 $s$。按两点相对端点的位置划分。一次捷径严格胜过直走的区域中，外外、内内、外内、内外的面积依次为 $rho^2=s^2/8=B$、$B$、$rho s/2=r B$、$r B$。四类分别对应跨度差的两个相反符号与端点和之差的两个相反符号。逐点取较优者，前两类合计贡献 $B a_*$，后两类合计贡献 $r B b_*$。],[Rescale the path to unit length. Limiting endpoints are $rho=d/2$ and $1-rho$, with span $s$. Where one shortcut beats walking, the exterior–exterior rectangle and interior–interior triangle have area $rho^2=s^2/8=B$ each. The two mixed rectangles have area $rho s/2=r B$ each. The first two regions give opposite signs of the span difference, the last two opposite signs of the endpoint-sum difference. Taking the better edge contributes $B a_*+r B b_*$ per unit area scale.])

    #b([更具体地，对缩放后的点 $xi<eta$，比较 $eta-xi$ 和 $abs(xi-rho)+abs(eta-(1-rho))$。在内部三角形中，单边占优等价于 $eta-xi>s/2$。若 $xi<rho$ 且 $eta$ 在两个端点之间，占优条件为 $eta>1/2$。另一混合情形由反射得到。区域内的整点数是面积乘 $n^2$ 加 $O(n)$，因为多边形边界仅穿过 $O(n)$ 个网格单元。],[More explicitly, for rescaled stations $xi<eta$ compare $eta-xi$ with $abs(xi-rho)+abs(eta-(1-rho))$. In the interior triangle the shortcut wins for $eta-xi>s/2$. For $xi<rho$ and interior $eta$, it wins for $eta>1/2$. Reflection gives the other mixed case. Region counts equal area times $n^2$ up to $O(n)$ because the polygon boundaries meet only $O(n)$ grid cells.])

    #b([同向连用需折返几乎整个跨度，保留第一条即可。反向连用却可绕过同侧两端点间的小段。左侧最多节省 $(abs(Delta a)-abs(Delta b)-2)_+$，右侧对称，两者之和等于 $(min(a_*,b_*)-2)_+$。两侧各自在原本直走且跨越相应端点的区域生效，面积均为 $r B$。分界线附近固定宽度内只有 $O(n)$ 对点，每对影响有界，故误差为 $O(n)$。],[Using both in the same direction requires walking back almost the entire span, so retaining the first suffices. In opposite directions they may bypass the short segment between two left endpoints, saving $(abs(Delta a)-abs(Delta b)-2)_+$, or symmetrically on the right. The sum is $(min(a_*,b_*)-2)_+$. Each applies in a direct-route region straddling the corresponding endpoint, of area $r B$. Fixed-width boundary strips contain $O(n)$ pairs, each with bounded error. This proves the expansion.])
  ]
  pagebreak()
  [
    #top(b([七个区间如何覆盖所有竞争者],[Certifying all seven intervals]))
    #sectionTitle(b([8　有限比较与误差控制],[8   A finite comparison with uniform errors]))
    #b([对边对 $Y$，令 $U_Y$ 为两条边的 $f$ 值之和。固定 $y=n p$，减去共同项并除以 $A n$ 后，最大化收益相当于最小化],[For a pair $Y$, let $U_Y$ sum the two values of $f$. For bounded $y=n p$, remove common terms and divide by $A n$. Maximizing the line is equivalent to minimizing])
    $ U_Y-lambda G_Y + O(1/n), quad lambda=(B/A)y=(3r-4)y. $
    #b([先忽略误差。表中各行的 $lambda$ 在首交时均小于 2，初始代价 $U$ 小于 6。由 $min(a_*,b_*)<=(a_*+b_*)/2$ 和三角不等式，扣除 $2x^2$ 后，每个布局的代价至少是两条边下式之和],[First drop the error. Each listed first crossing has $lambda<2$ and each initial cost is below 6. Use $min(a_*,b_*)<=(a_*+b_*)/2$ and the triangle inequality. After subtracting $2x^2$, the cost is bounded below by the sum over the two edges of])
    $ i^2-(4+r)abs(i)+D u^2-3r abs(u). $
    #b([前一部分始终大于 $-8$，当 $abs(i)>=10$ 时大于 45。后一部分始终大于 $-6$，当 $abs(u)>=10$ 时大于 40。因此若任一坐标绝对值至少为 10，总代价严格超过初始布局。余下 $[-9,9]^2$ 内同奇偶的点共 181 个，产生 16,290 个无序异点对。],[The first two terms exceed $-8$, and exceed 45 for $abs(i)>=10$. The last two exceed $-6$, and exceed 40 for $abs(u)>=10$. Any coordinate of magnitude at least 10 therefore excludes the layout. There remain 181 points in $[-9,9]^2$ of matching parity, hence 16,290 unordered distinct pairs.])

    #b([对表中每行，令 $I$ 为初始布局，$Z$ 为该行对手，$F$ 为给定的仿射函数。逐一核验 $G_Z>G_I$，以及对每个 $Y$，在该行区间的两端均有],[In each row let $I$ denote the initial layout, $Z$ the named rival and $F$ the displayed affine function. Check $G_Z>G_I$ and, for every $Y$ at both ends of the interval, verify])
    $ U_Y-U_I >= 0, quad U_Y-U_I-(3r-4)F(x)(G_Y-G_I) >= 0, $
    #b([且第二式在 $Y=Z$ 时取等。两个差均为 $x$ 的仿射函数，所以整段成立。对 $lambda$ 再用线性插值即覆盖所有更早的概率。代码 #raw("envelope.py") 用整数对表示 $a+b sqrt(2)$，通过符号和平方比较核验了 $7 times 2 times 2 times 16 290=456 120$ 个不等式。],[with equality in the second for $Y=Z$. The differences are affine in $x$, so the tests cover full intervals. Linearity in $lambda$ covers every earlier probability. The script #raw("envelope.py") represents $a+b sqrt(2)$ by integer pairs and checks signs using squares. It tests $7 times 2 times 2 times 16 290=456 120$ inequalities exactly.])

    #b([同一检查还表明，各段内部的初始布局在反射之外唯一。反射使两项真实收益都相等。取离各断点距离至少为 $C_1/n$ 的 $x$。在第 6 节给出的固定有界范围内，非镜像布局的 $U$ 差至少为某个正数乘到最近断点的距离，因为只有有限条仿射函数。取 $C_1$ 足够大，真实初始布局不变。],[The same test shows that within each open interval the initial layout is unique up to reflection, which preserves the exact profile. Stay at least $C_1/n$ away from all breakpoints, including 0 and 1. In the fixed bounded set from Section 6, non-reflected rivals have a positive cost gap at least a constant times the distance to the nearest breakpoint, by finiteness and affinity. Take $C_1$ large enough to preserve the initial layout.])

    #b([对 $G_Y>G_I$，式 (1) 的归一化交点等于 $(A/B)(U_Y-U_I)/(G_Y-G_I)+O(1/n)$。对 $G_Y<G_I$，最终不能超越。若 $G_Y=G_I$，则 $H=O(n)$，增大 $C_1$ 可使 $L$ 大到排除 $n p<=7$ 的交点。表中对手的归一化交点至多为 $6+O(1/n)$，故在例外区间以外一致有],[For $G_Y>G_I$, the scaled crossing in (1) is $(A/B)(U_Y-U_I)/(G_Y-G_I)+O(1/n)$. Negative gain differences preclude overtaking eventually. When $G_Y=G_I$, we have $H=O(n)$, so increasing $C_1$ makes $L$ large enough to rule out crossings with $n p<=7$. The named rival crosses at most at $6+O(1/n)$ on this scale. Uniformly outside the exceptional windows,])
    $ n p_n = F_epsilon(x)+O(1/n). quad (4) $
    #sectionTitle(b([算例　为什么第 4 段需要反向连用？],[Example   Why the fourth branch uses both edges]))
    #b([初始布局 $E E'$ 有 $G=2r$。对手 $M V$ 的两个坐标差均为 3，所以 $G=3+4r$，其中额外的 $r$ 来自经过两条捷径的绕行。代价差是 $4+3D+2x$，归一化交点为],[The initial pair $E E'$ has $G=2r$. The rival $M V$ has both coordinate differences equal to 3, hence $G=3+4r$. The extra $r$ comes from using both edges in opposite directions. The cost difference is $4+3D+2x$, giving the scaled crossing])
    $ A/B dot (4+3D+2x)/(3+2r)=6-r+r x. $
    #small[#b([取 $n=11 584$，由实际最短路求出这一对布局的 $n L/(L+H) approx 5.76950$，极限公式给出 $5.76768$。此项只比较指定的两个布局。],[For $n=11 584$ the exact path metrics of this pair of layouts give $n L/(L+H) approx 5.76950$, compared with $5.76768$ from the limiting formula. This check compares only the specified layouts.])]
  ]
  pagebreak()
  [
    #top(b([从分布到稀有规模的计数],[Counting rare sizes]))
    #sectionTitle(b([9　相位的均匀分布],[9   Equidistribution of the phase]))
    #b([有 $kappa=1+s(n-1)+O(1/n)$。固定奇偶性并令 $n$ 每次加 2。忽略 $O(1/n)$ 的扰动，则 $(kappa-(n-1))/2$ 的小数部分按步长 $1-r$ 在单位圆上旋转。记无扰动相位到最近整数的距离的两倍为 $x_0$，则 $abs(x-x_0)=O(1/n)$。],[We have $kappa=1+s(n-1)+O(1/n)$. Within a fixed parity, increasing $n$ by 2 rotates the fractional part of $(kappa-(n-1))/2$ by $1-r$ modulo one, up to the stated perturbation in the phase. Write $x_0$ for twice the distance of the unperturbed phase to the nearest integer. Then $abs(x-x_0)=O(1/n)$.])

    #b([对旋转序列任意连续 $N$ 项和区间 $I$，$x_0$ 落在 $I$ 内的次数为 $N abs(I)+O(log(2N))$。为证此式，写 $(1+r)^j=P_j+Q_j r$。当 $j>=1$ 时范数为 $plus.minus 1$，故 $P_j,Q_j$ 互素且 $abs(r-P_j/Q_j)<1/Q_j^2$。任一长度 $Q_j$ 的块与平移后的等距网格逐点相差至多 $1/Q_j$，区间计数误差有界。由 $Q_(j+1)=2Q_j+Q_(j-1)$，贪心分块仅用 $O(log(2N))$ 块。折叠相位的区间原像至多是两个区间，总长不变。],[For any $N$ consecutive terms and interval $I$, the count for $x_0$ is $N abs(I)+O(log(2N))$. Indeed, write $(1+r)^j=P_j+Q_j r$. Norm $plus.minus 1$ gives coprimality and $abs(r-P_j/Q_j)<1/Q_j^2$ for $j>=1$. A block of length $Q_j$ lies pointwise within $1/Q_j$ of a shifted uniform grid, giving bounded interval error. Since $Q_(j+1)=2Q_j+Q_(j-1)$, greedy decomposition takes $O(log(2N))$ blocks. Folding has at most two preimage intervals of the same total length.])

    #b([在 $[N,2N)$ 内，断点的 $O(1/n)$ 邻域最多包含 $O(log(2N))$ 个规模。式 (4) 对其余规模成立，也能以 $x_0$ 代替 $x$。两类奇偶数各占一半，对任意有界连续测试函数取平均，即得第 4 页的弱收敛。],[In $[N,2N)$ only $O(log(2N))$ sizes lie in the $O(1/n)$ windows about breakpoints. Elsewhere (4) holds with $x_0$ in place of $x$. Averaging bounded continuous test functions and using the equal weights of the two parities proves the weak convergence on page 4.])
    #sectionTitle(b([10　缩小的区间],[10   Shrinking targets]))
    #note[
      #b([任给 $1<alpha<2$ 和 $c>0$，该论证进一步给出],[For each $1<alpha<2$ and $c>0$ the argument further gives])
      $ N_c(X)=\# brace.l n<=X: n^alpha p_n<=c brace.r tilde.op frac(c X^(2-alpha),K(2-alpha)). $
    ]
    #b([当 $n$ 足够大，只有两段靠近零。偶数情形是 $d$ 左侧，奇数情形是 $s$ 右侧。令 $b=alpha-1$，在各自对应的一侧所需区间长度为 $(c/K)n^(-b)$，端点误差为 $O(1/n)$。固定 $q>1$，按 $[Y,q Y)$ 分块，以 $Y^(-b)$ 和 $(q Y)^(-b)$ 夹住变化的宽度，并在两端各放宽或收紧 $O(1/Y)$。每块每种奇偶的计数误差为 $O_q(log(2Y))$，总误差为 $O_q(log^2(2X))$。],[For large $n$, only two pieces approach zero, to the left of $d$ for even sizes and to the right of $s$ for odd sizes. Put $b=alpha-1$. The target width on the appropriate side is $(c/K)n^(-b)$ up to $O(1/n)$ endpoint errors. Fix $q>1$. In blocks $[Y,q Y)$ bound the varying factor by $Y^(-b)$ and $(q Y)^(-b)$, adjusting endpoints by $O(1/Y)$. The counting error per parity and block is $O_q(log(2Y))$, totaling $O_q(log^2(2X))$.])

    #b([合并两个奇偶类，对比 $(c/K) sum_(n<=X)n^(-b)$，下界与上界分别带因子 $q^(-b)$ 和 $q^b$。先令 $X arrow.r infinity$，再令 $q$ 降至 1，得到所示渐近式。相减即得任意固定区间 $(a,c]$ 的计数，分子中的 $c$ 换成 $c-a$，其中 $0<a<c$。这一步需要上面的误差控制，单靠弱收敛无法推出。],[Combine the two parities. Relative to $(c/K) sum_(n<=X)n^(-b)$, the bounds have factors $q^(-b)$ and $q^b$ up to vanishing errors. Send $X$ to infinity, then $q$ down to 1. Subtracting two counts replaces $c$ by $c-a$ for a window $(a,c]$ with $0<a<c$. The uniform estimates are essential here, since weak convergence alone does not control shrinking targets.])
      #sectionTitle(b([复核范围与研究说明],[Verification and provenance]))
    #small[
      #b([Lean 4.19.0 和 Mathlib 已核验指数谱、$p_(2858)$、七段极限分布、原子质量和第 10 节的计数公式。工程入口为 #raw("LawMain.lean")。80 个模块编译通过，108 次公理检查只出现标准公理。图表及取整后的小数另由 Python 复算。],[Lean 4.19.0 and Mathlib verify the spectrum, $p_(2858)$, the seven-piece limit law, its atom and the counts in §10. All 80 modules compile. The 108 axiom checks use only standard axioms. Start at #raw("LawMain.lean"). Plots and rounded values are separate computations.])

      #b([形式化证明直接以无扰动相位展开，并用取整和递推证明区间计数误差界。应研究发起者的要求，OpenAI 的 ChatGPT 推导论证、起草并翻译工作稿、编写并调试证明和复算程序。本文尚未经同行评审，未主张优先权。],[The formal proof expands at the unperturbed phase and bounds discrepancy by floor-sum recursion. At the project initiator’s request, OpenAI’s ChatGPT developed the arguments, drafted and translated the manuscript and implemented the proofs and checks. No priority claim is made.])
    ]
  ]
}
