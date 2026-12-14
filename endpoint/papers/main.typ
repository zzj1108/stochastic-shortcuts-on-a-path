#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([两条随机捷径的端点谱与对数计数],[The endpoint spectrum and logarithmic counts for two stochastic shortcuts])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第三篇],[STOCHASTIC SHORTCUTS ON A PATH  /  III])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.14]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   定理 A 至 F 经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   THEOREMS A–F CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(12.5pt,12.6pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(9.7pt,7.85pt),justify:true,spacing:0.72em)
  show math.equation.where(block:true): set block(above:0.57em,below:0.57em)
  let sec(t)=block(above:13pt,below:8pt,text(font:sans,weight:"bold",size:13.2pt,fill:teal,t))
  let top(t)=block(above:0pt,below:13pt,text(font:sans,weight:"bold",size:19.5pt,fill:navy,hyphenate:false,t))
  let tag(t)=text(font:sans,weight:"bold",fill:teal,t)
  let boxnote(t)=block(width:100%,inset:(x:11pt,y:8pt),fill:rgb("#eef7f6"),stroke:(left:2.3pt+teal),t)
  let small(t)=block(text(size:b(10.05pt,10.6pt),fill:muted,t))
  let tab(cols,..args)=block(width:100%,
    text(size:b(10.7pt,11.2pt),table(columns:cols,align:center+horizon,inset:5pt,stroke:none,
    fill:(x,y)=>if y==0 {rgb("#d9eae9")} else if calc.odd(y) {rgb("#f2f6f8")} else {white},..args)))
  [
    #top(title)
    #text(font:sans,size:11.5pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,fill:muted,size:9.2pt)[#b([组合优化 · 佩尔方程 · 渐近计数],[Combinatorial optimization · Pell equations · Asymptotic counting])]
    #v(4pt)
    #b([在无向路径 $P_n$ 上预设两条单位长度的捷径，各自独立地以概率 $p$ 开通。令 $p_n$ 为最小化期望总距离时的首次布局切换概率。前作 \[1, 2\] 给出了两种端点速率，并对每个 $1<alpha<2$ 实现了 $n^alpha p_n$ 的任意正子序列极限。本文研究 $alpha=2$。在这一尺度，单边收益的整数差决定哪些极限可以出现。我们分类了全部有限极限，证明固定窗口的对数计数律，并给出通向增长窗口的统一估计。第 10 至 12 节研究相邻间距与三条捷径。],[Place two unit shortcuts on an undirected path $P_n$, each available independently with probability $p$. Let $p_n$ be the first change in the layout minimizing the expected sum of distances. Earlier work \[1, 2\] gave two endpoint rates and realized every positive subsequential limit of $n^alpha p_n$ for $1<alpha<2$. We study $alpha=2$, where the integral loss in single-edge gains restricts the possible limits. We classify all finite limits, count visits to fixed windows and obtain a uniform estimate for growing windows. Sections 10–12 study return gaps and three shortcuts.])
    #sec(b([1　哪些极限值可以出现？],[1   Which finite limits occur?]))
    #b([写 $r=sqrt(2), d=r-1, s=2-r$，并定义],[Write $r=sqrt(2), d=r-1, s=2-r$ and set])
    $ beta=d^3/4, quad K=1/beta=28+20r, quad lambda=3+2r, quad W_n=n^2 p_n. $
    #b([令 $R(M)$ 表示满足 $z^2-2w^2=M$ 且 $z>0, 0<=3w<2z$ 的整数对数。令 $R_-(h)=R(8h-1)$，$R_+(h)=R(8h+1)$。略去临界值未定义的有限个规模。],[Let $R(M)$ count integral solutions of $z^2-2w^2=M$ with $z>0$ and $0<=3w<2z$. Put $R_-(h)=R(8h-1)$ and $R_+(h)=R(8h+1)$. Omit the finitely many undefined sizes throughout.])
    #boxnote[
      #tag(b([定理 A],[Theorem A])) #b([$W_n$ 的全部有限子序列极限恰为],[The finite subsequential limits of $W_n$ are exactly])
      $ {K h : h in ZZ, h>=1, R_-(h)+R_+(h)>0}. $
      #b([因此 $"lim inf"_(n->infinity) W_n=K$。前六档全部出现，第七档缺失。可出现的档位在正整数中密度为零。],[In particular, $"lim inf"_(n->infinity) W_n=K$. Levels 1 through 6 occur, level 7 is absent, and the admissible indices have natural density zero.])
    ]
    #align(center,image("levels.svg",width:98%))
    #small(b([图 1　横轴为档位 $h$。每格代表一个约化解，绿色对应 $8h-1$，蓝色对应 $8h+1$。橙色底纹标出前 24 档中缺失的 7、18、23。每个约化解产生两条路径规模序列。],[Figure 1. Each square counts one reduced solution at level $h$, green for $8h-1$ and blue for $8h+1$. Shading marks the gaps at 7, 18 and 23. Each square generates two sequences of path sizes.]))
    #b([第 7 节还将证明，在最低极限 $K$ 处已有无限多个规模落在阈值下方，其个数为 $(2/ln lambda) ln X+O(1)$。将临界值稍稍提高至任意固定的 $K<c<2K$，对数项的系数就增至三倍。],[At the lowest limit $K$, infinitely many sizes already lie below the threshold. Section 7 counts them as $(2/ln lambda) ln X+O(1)$. Raising the threshold to any fixed $K<c<2K$ triples the logarithmic coefficient.])
    #sec(b([判据怎么用],[Using the test]))
    #b([例如 $h=7$ 给出 $55=5 times 11$ 和 $57=3 times 19$。若 $z^2-2w^2$ 是 5 的倍数，则 $z,w$ 都能被 5 整除，范数必为 25 的倍数。模 3 也有同样推论，故这两数均不可能。相反，$h=8$ 时 $8h-1=9^2-2 times 3^2$ 可由 $(9,3)$ 表示。],[For $h=7$ we obtain $55=5 times 11$ and $57=3 times 19$. Divisibility of $z^2-2w^2$ by 5 forces both coordinates divisible by 5 and hence the norm divisible by 25. The same argument with 3 excludes 57. At $h=8$ the level returns because $8h-1=9^2-2 times 3^2$ is represented by $(9,3)$.])
  ]
  pagebreak()
  [
    #top(b([从原图到有界偏移],[From graph distances to bounded offsets]))
    #sec(b([2　布局比较与局部化],[2   Comparing layouts and localizing competitors]))
    #b([顶点为 $0,...,n-1$。所有边长均为一。布局由两条不同的无向非相邻顶点连边组成，允许共用端点。开通状态揭晓后选择路线。记 $g(e)$ 为单独加入 $e$ 后所有无序顶点对的距离总和减少量。布局 $A={e,f}$ 的单边指标为 $S_A=g(e)+g(f)$，两边同时加入的减少量为 $T_A$。按字典序最大化 $(S,T)$ 得初始布局 $A_0$。除以 $p>0$ 后的期望收益为 $(1-p)S+p T$，故],[The vertices are $0,...,n-1$. All edges have length one. Choose two distinct undirected edges joining nonadjacent vertices. Shared endpoints are allowed. Routes are chosen after availability is revealed. Let $g(e)$ be the distance sum saved over unordered pairs by adding $e$ alone. For layout $A={e,f}$ put $S_A=g(e)+g(f)$ and let $T_A$ be the saving with both edges. The initial layout $A_0$ maximizes $(S,T)$ lexicographically. Dividing expected saving by $p>0$ gives $(1-p)S+p T$, so])
    $ p_n=min_(A:L>0,H>0) L/(L+H), quad L=S_0-S_A, quad H=T_A-T_0. quad (1) $
    #b([空集时不定义 $p_n$。对边 $(a,b)$ 写 $k=b-a$, $u=a+b-(n-1)$。记],[An empty minimum leaves $p_n$ undefined. For $(a,b)$ write $k=b-a$, $u=a+b-(n-1)$. Put])
    $ P(k)=((k-1)(n-1-k)^2+(n-1-k)k^2)/4+(k^3+3k^2)/24. $
    #b([令 $l=a$，$v=n-1-b$，$B_j=max(0,2j-k-1)$。两点分居区间外两侧各节省 $k-1$。仅一点在区间外时，$j$ 取另一点到同侧端点的距离。两点均在区间内时，$j$ 取两点间距。这两类均节省 $B_j$，同侧外点对节省为零，故],[Let $l=a$, $v=n-1-b$ and $B_j=max(0,2j-k-1)$. Opposite exterior pairs save $k-1$. With one point outside, take $j$ as the distance from the inside point to the endpoint on the outside point’s side. For two inside points use their separation. Both cases save $B_j$. Same-side exterior pairs save nothing. Thus])
    $ g=(k-1)l v+(l+v) sum_(j=0)^k B_j+sum_(j=0)^k (k+1-j) B_j. $
    #b([从 $j> (k+1)/2$ 开始求和，按奇偶化简即得],[Summing over $j>(k+1)/2$ and simplifying by parity gives])
    $ g=P(k)+k/12-((k-1)u^2)/4-bold(1)_(k equiv 1 mod 2) (2n-k-1)/8. quad (2) $
    #b([有 $-P''(k)=(2n-k-1)/4$。令 $k_0 = 1+s(n-1)$，则 $P'(k_0)=-1/8$。可选两条不同的边使 $|k-k_0|+|u|=O(1)$，故 $S_0>=2P(k_0)-O(n)$。任一布局中两条边的最大 $|k-k_0|+|u|$ 记作 $D$。曲率与偏心惩罚给出绝对常数 $c,C>0$，使得],[We have $-P''(k)=(2n-k-1)/4$. Take $k_0 = 1+s(n-1)$, so $P'(k_0)=-1/8$. Two distinct edges with $|k-k_0|+|u|=O(1)$ give $S_0>=2P(k_0)-O(n)$. Let $D$ be the largest $|k-k_0|+|u|$ among the two edges in a layout. Curvature and the eccentricity penalty give absolute $c,C>0$ with])
    $ L>=c n D^2-C n, quad H<=C n^2 (D+1). quad (3) $
    #b([当 $k>=n/4$ 时，式 (2) 直接控制两个平方项。当 $k<n/4$ 时，跨度损失已有 $Omega(n^3)$，且 $|u|<=n$。第一式也表明初始布局的 $D=O(1)$。为证第二式，将对手最短路上的每条捷径替换成一条初始捷径及两端路径段，至多替换两次。每对顶点增加的距离至多 $O(D+1)$。],[For $k>=n/4$, (2) controls both squares. For $k<n/4$ the span loss is already $Omega(n^3)$ and $|u|<=n$. The first bound also gives $D=O(1)$ for the initial layout. For the second, simulate each shortcut on a rival shortest path with an initial shortcut and two path segments. At most two replacements cost $O(D+1)$ per vertex pair.])

    #b([这也给出了充分大规模的存在性证明。保留一条初始边，用 $(0,floor(n/8))$ 替换另一条。旧边集中在同一位置，删去一条至多损失 $O(n^2)$。而 $0<=x<=n/64$，$n/8<=y<=9n/64$ 的点对均在两条初始捷径左侧，新边为每对节省 $Omega(n)$。于是 $H>0$，且由 (3) 有 $L>0$。],[This also gives existence for large $n$. Keep one initial edge and replace the other by $(0,floor(n/8))$. The removed edge costs only $O(n^2)$ by proximity to the retained one. Pairs with $0<=x<=n/64$, $n/8<=y<=9n/64$ lie to the left of both original shortcuts and now save $Omega(n)$ each. Thus $H>0$ and (3) gives $L>0$.])
    #boxnote[
      #tag(b([局部化],[Localization])) #b([沿 $n p_n -> 0$ 的任意序列，由 $L=p_n H/(1-p_n)$ 和 (3) 得 $D^2<=O(1)+o(1)(D+1)$。故首个对手也满足 $D=O(1)$，且 $L=o(n)$。],[Along any sequence with $n p_n -> 0$, (1) and (3) give $D^2<=O(1)+o(1)(D+1)$. Thus the first rival also has $D=O(1)$ and $L=o(n)$.])
    ]
  ]
  pagebreak()
  [
    #top(b([四条相邻候选边的精确比较],[Exact comparisons among four nearby edges]))
    #sec(b([3　联合收益的两个差值],[3   Two differences of joint gains]))
    #b([设 $a+b=n-1$，$k=b-a>=4$，$m=floor(k/2)$，$t=floor((k-1)/2)$。记],[Suppose $a+b=n-1$, $k=b-a>=4$, $m=floor(k/2)$ and $t=floor((k-1)/2)$. Set])
    $ O=(a,b), quad I=(a+1,b-1), quad U=(a,b-1), quad V=(a+1,b). $
    #b([反射交换 $U,V$。以下用 $O U$ 表示含 $O$ 和 $U$ 的布局。令 $X_0=(a+1)^2$，$Y=(a+1)t$，$Z=binom(m,2)$。则],[Reflection interchanges $U,V$. Write $O U$ for the layout containing $O$ and $U$. With $X_0=(a+1)^2$, $Y=(a+1)t$ and $Z=binom(m,2)$, we have])
    #boxnote[
      $ T_(U V)-T_(O U)=T_(I U)-T_(O I)=Y-X_0, $
      $ T_(U V)-T_(I U)=T_(O U)-T_(O I)=Y-Z. quad (4) $
    ]
    #b([对 $x<y$，直走的代价为 $D=y-x$，经 $O$ 的正向代价为 $C=|x-a|+1+|y-b|$。设 $epsilon_x$ 在 $x<=a$ 时为 $1$，其余为 $-1$，$epsilon_y$ 在 $y>=b$ 时为 $1$，其余为 $-1$。经 $U,V,I$ 的代价依次为],[For $x<y$, walking costs $D=y-x$ and a forward route via $O$ costs $C=|x-a|+1+|y-b|$. Set $epsilon_x=1$ for $x<=a$ and $-1$ otherwise, and $epsilon_y=1$ for $y>=b$ and $-1$ otherwise. The costs via $U,V,I$, respectively, are])
    $ C+epsilon_y, quad C+epsilon_x, quad C+epsilon_x+epsilon_y. $
    #b([单边反向走不优于直走。若连续用了两条捷径，考察从第一条入口到第二条出口的一段。若两端同侧，沿路径至多一步。若异侧，走第一条再沿路径至多一步即可。因此只需取直走与两种单边代价的最小值。],[Using one edge backwards cannot improve on walking. For a route using both, consider the segment from the entrance of the first to the exit of the second. Endpoints on the same side are at most one step apart. On opposite sides, take the first edge and walk at most one more step. Thus it suffices to minimize over walking and the two forward costs.])

    #b([四个有贡献的区域为 $A_0'=(x<=a,y>=b)$，$A_l=(a<x<=a+t,y>=b)$，$A_r=(x<=a,b-t<=y<b)$，$A_i=(a<x<y<b,y-x>=ceil(k/2))$。其余区域由直走截断，四个差值全为零。],[The active regions are $A_0'=(x<=a,y>=b)$, $A_l=(a<x<=a+t,y>=b)$, $A_r=(x<=a,b-t<=y<b)$ and $A_i=(a<x<y<b,y-x>=ceil(k/2))$. Elsewhere the walking option makes all four differences zero.])

    #b([以 $a<x$ 且 $y>=b$ 为例，$V$ 的代价为 $C-1$，$O,I$ 为 $C$，$U$ 为 $C+1$。因此含 $V$ 的布局 $U V$ 比 $O U,I U$ 各多省一步的条件是 $C<=D$，即 $2(x-a)<=k-1$，正好给出 $A_l$。],[For example, if $a<x$ and $y>=b$, edge $V$ costs $C-1$, edges $O,I$ cost $C$ and $U$ costs $C+1$. Thus $U V$ saves one more step than either $O U$ or $I U$ precisely when $C<=D$, or $2(x-a)<=k-1$. This is exactly $A_l$.])
    #tab((2.4fr,1fr,1fr,1fr,1fr), b([每对顶点的收益差],[Saving difference per pair]),[$A_0'$],[$A_l$],[$A_r$],[$A_i$],
      [$T_(U V)-T_(O U)$],[$-1$],[1],[0],[0],
      [$T_(I U)-T_(O I)$],[$-1$],[0],[1],[0],
      [$T_(U V)-T_(I U)$],[0],[1],[0],[$-1$],
      [$T_(O U)-T_(O I)$],[0],[0],[1],[$-1$],
      b([区域大小],[Region size]),[$X_0$],[$Y$],[$Y$],[$Z$])

    #b([逐项取最小值得上表，求和即得 (4)。在 $O$ 上加 $U$，节省一步的区域为 $A_r$ 及内部距离 $y-x>=ceil((k+1)/2)$ 的点对。在 $I$ 上加 $U$ 则为 $A_0'$ 和 $A_r$。因此],[Taking the minima gives the table and summation gives (4). Adding $U$ to $O$ saves one step on $A_r$ and on interior pairs with $y-x>=ceil((k+1)/2)$. Adding $U$ to $I$ saves one step on $A_0'$ and $A_r$. Hence])
    $ T_(O U)-g(O)=Y+binom(t,2), quad T_(I U)-g(I)=X_0+Y. quad (5) $
  ]
  pagebreak()
  [
    #top(b([为什么只剩四类切换],[Why only four types of crossing remain]))
    #sec(b([4　相位与整数损失],[4   Phase and integral loss]))
    #b([取与 $n-1$ 同奇偶且最接近 $k_0$ 的整数 $q$。令 $k_0-q=sigma x$，$0<=x<=1$，$sigma=plus.minus 1$。一条边由跨度 $q+sigma i$ 和偏心量 $u equiv i mod 2$ 唯一指定。对有界偏移，在 (2) 中展开得到],[Let $q$ be the nearest integer to $k_0$ of parity $n-1$. Write $k_0-q=sigma x$ with $0<=x<=1$, $sigma=plus.minus 1$. Each edge is specified by its span $q+sigma i$ and offset $u equiv i mod 2$. For bounded offsets, expanding (2) gives])
    $ g=P(k_0)+k_0/12-(r n)/8 f(i,u)+O(1), $
    $ f(i,u)=(i-x)^2+2d u^2+bold(1)_(i equiv n mod 2). quad (6) $
    #b([沿 $n p_n ->0$ 的序列，取子列让奇偶性、方向和各偏移固定，$x$ 收敛。由第 2 节，初始与首个竞争布局在极限相位必须同时最小化两条不同边的 $f$ 之和。只须比较],[Along a sequence with $n p_n ->0$, pass to a subsequence with fixed parity, direction and offsets, and with $x$ convergent. By Section 2 both initial and first rival pairs must minimize the sum of $f$ over distinct edges at the limiting phase. The only candidates are])
    $ Q=(0,0), quad E^plus.minus=(1,±1), quad F^plus.minus=(-1,plus.minus 1), quad B_2=(2,0). $
    #b([第二小的代价至多 $2+2d$，因为 $Q,E^+$ 都不超过它。其余跨度偏差至少为 2，或 $|u|>=2$，均超出此界。记 $E$ 代表任一镜像。],[The second lowest cost is at most $2+2d$ by $Q,E^+$. All omitted edges have span error at least 2 or $|u|>=2$ and exceed this bound. Use $E$ for either reflection.])

    #b([当 $0<x<1$ 时，$F$ 劣于 $E$，$B_2$ 劣于 $Q$。偶数 $n$ 有 $f(E)-f(Q)=2(d-x)$，故最优对从 $Q E$ 变为 $E^+ E^-$。奇数 $n$ 时 $Q$ 最好，$f(B_2)-f(E)=2(s-x)$，故从 $Q E$ 变为 $Q B_2$。在 $x=1$ 仍各有唯一最优对。镜像的 $(S,T)$ 完全相同。],[For $0<x<1$, $F$ costs more than $E$ and $B_2$ more than $Q$. For even $n$, $f(E)-f(Q)=2(d-x)$, so the best pair changes from $Q E$ to $E^+ E^-$. For odd $n$, $Q$ is best and $f(B_2)-f(E)=2(s-x)$, giving a change from $Q E$ to $Q B_2$. At $x=1$ each parity still has a unique best pair. Reflections have identical profiles.])

    #b([在极限 $x=0$ 处，候选为 $Q E,Q F$。将 $Q$ 分别看成 (5) 的外边或内边。两次的 $Y$ 相差 $O(n)$，且 $binom(t,2)$ 与 $X_0$ 均为 $d^2 n^2/4+O(n)$，故 $H=O(n)$。这与 $L>=1$ 和 $n p_n -> 0$ 矛盾。],[At limit $x=0$, the candidates are $Q E,Q F$. Treat $Q$ as the outer or inner edge in (5). The two values of $Y$ differ by $O(n)$, and both $binom(t,2)$ and $X_0$ equal $d^2 n^2/4+O(n)$. Thus $H=O(n)$, contradicting $L>=1$ and $n p_n ->0$.])

    #b([仅余 $x->d$ 或 $x->s$。将 $Q,B_2$ 中较长者记作 $O$，较短者为 $I$，两条 $E$ 即 $U,V$。由 $a=d n/2+O(1)$ 和 $m,t=s n/2+O(1)$，式 (4) 的两种差值具有相同的正主项。],[Only $x->d$ or $x->s$ remains. Call the longer of $Q,B_2$ the edge $O$ and the shorter $I$, so the two $E$ edges are $U,V$. Since $a=d n/2+O(1)$ and $m,t=s n/2+O(1)$, both differences in (4) have the same positive leading term.])
    $ H/n^2 -> (d s)/4-d^2/4=(d s)/4-s^2/8=beta. $
    #b([因此在偶数相位，竞争布局必须为 $U V$。在奇数相位，竞争布局必须是 $Q E$。依据 $sigma$ 展开这两种可能性，得到下表。],[Consequently the rival must be $U V$ at the even boundary, or $Q E$ at the odd boundary. Splitting by the sign of $sigma$ gives the table.])
    #tab((0.65fr,1fr,1fr,0.7fr,1.65fr,1.6fr,1.15fr),b([类],[Type]),[$n$],[$k_0-q ->$],[$Q$],b([初始 → 对手],[Initial → rival]),[$h=L$],[$H$],
      [A],b([偶],[even]),[$-d$],[$O$],[$O U -> U V$],[$g(O)-g(U)$],[$Y-X_0$],
      [B],b([偶],[even]),[$+d$],[$I$],[$I U -> U V$],[$g(I)-g(U)$],[$Y-Z$],
      [C],b([奇],[odd]),[$-s$],[$O$],[$O I -> O U$],[$g(I)-g(U)$],[$Y-Z$],
      [D],b([奇],[odd]),[$+s$],[$I$],[$O I -> I U$],[$g(O)-g(U)$],[$Y-X_0$])
    #small(b([必须有 $h>0$。若相等，联合收益较高者一开始就胜出。反之，在表内相位若 $0<h=o(n)$，候选交点满足 $n p->0$，更早的对手也必须通过上述分类。除镜像外只余这一对，故交点确为首次切换。],[We need $h>0$. At equality the larger joint gain already wins initially. Conversely, at the stated limiting phase with $0<h=o(n)$, the other pairs have a strict limiting cost gap up to reflection. The candidate gives $n p->0$, so any earlier rival would pass the same classification. This leaves only the displayed crossing.]))
  ]
  pagebreak()
  [
    #top(b([把切换条件化成范数方程],[From crossings to norm equations]))
    #sec(b([5　整数参数与单侧逼近],[5   Integer parameters and one-sided limits]))
    #b([令 $G_O=g(O)-g(U)$，$G_I=g(I)-g(U)$。由 (2) 化简得到],[Let $G_O=g(O)-g(U)$ and $G_I=g(I)-g(U)$. Substitution in (2) gives])
    #tab((1fr,2fr,2fr),[$k$],[$G_O$],[$G_I$],
      [$2m+1$],[$a(a+1)-Z$],[$Z-(a+1)(a+2)$],
      [$2m$],[$X_0-binom(m-1,2)$],[$Z-X_0$])

    #b([设 $N=z^2-2w^2$，$delta=n-z-w$。分别将上表乘以 8 并配方，再用 (4)，得到下表。每行的 $n$ 由 $z+w+delta$ 确定。],[Put $N=z^2-2w^2$ and $delta=n-z-w$. Multiply the preceding differences by eight, complete squares and use (4). Each row determines $n=z+w+delta$.])
    #tab((0.7fr,1.1fr,1.1fr,1.2fr,1.35fr,0.6fr,3fr),b([类],[Type]),[$k$],[$z$],[$w$],[$N$],[$delta$],[$H$],
      [A],[$2m+1$],[$2m-1$],[$2a+1$],[$-8h-1$],[2],[$(w+1)(z-w)\/4$],
      [B],[$2m+1$],[$2m-1$],[$2a+3$],[$8h-1$],[0],[$(z+1)(2w-z-1)\/8$],
      [C],[$2m$],[$2m-1$],[$2a+2$],[$8h+1$],[0],[$(z-1)(2w-z-1)\/8$],
      [D],[$2m$],[$2m-3$],[$2a+2$],[$1-8h$],[2],[$w(z+1-w)\/4$])

    #b([例如 A 类中，$8h=2(2a+1)^2-(2m-1)^2-1$，且 $H=(a+1)(m-a-1)$。反过来，取表中任意一行的正整数解，令 $n->infinity$ 且 $h/n->0$，$h>=1$。模 8 化简可知 $z$ 为奇数，$w$ 在 A、B 中为奇数，在 C、D 中为偶数。于是逆推的 $m,a$ 确为整数。由 $z-r w=N/(z+r w)$ 得],[For example, in A we have $8h=2(2a+1)^2-(2m-1)^2-1$ and $H=(a+1)(m-a-1)$. Conversely take positive integral solutions from any row with $n->infinity$, $h>=1$ and $h/n->0$. Reduction modulo eight forces $z$ odd and $w$ odd in A, B or even in C, D. Thus the recovered $m,a$ are integers. From $z-r w=N/(z+r w)$ we get])
    $ w=d(n-delta)+O(h/n), quad z=s(n-delta)+O(h/n). quad (7) $
    #b([所以四条边最终合法。按 A 至 D 的顺序，表中 $Q$ 的跨度依次为 $z+2,z,z+1,z+1$。从 $k_0$ 减去它们得到的极限依次是 $-d,+d,-s,+s$。这也验证了最近同奇偶跨度的选择。故第 4 节的逆向论证适用。],[All four edges are eventually feasible. The spans of $Q$ in order A through D are $z+2,z,z+1,z+1$. Subtracting them from $k_0$ gives limits $-d,+d,-s,+s$, confirming the nearest parity choice. The converse in Section 4 now applies.])

    #b([将 (7) 代入 $H$ 的精确表达式，得到 $H=beta n^2+b_j n+O(h+1)$，其中],[Insert (7) in the exact values of $H$ to obtain $H=beta n^2+b_j n+O(h+1)$, where])
    $ (b_A,b_B,b_C,b_D)=(d^2/4-4beta,-d^2/4,-d/4,d/4-4beta). $
    #boxnote[
      $ W_n=(n^2h)/(H+h)=K h-(K^2h b_j)/n+O((h(h+1))/n^2). quad (8) $
      #b([前三个系数 $b_j$ 为负，只有 $b_D>0$。所以 A、B、C 从上方逼近同档阈值，D 从下方逼近。],[The first three coefficients are negative and only $b_D>0$. Thus A, B and C approach their thresholds from above, D from below.])
    ]
    #b([以上判定在 $n$ 充分大且 $W_n/n$ 充分小时统一成立，此时 $h=O(W_n)$。逆向条件为 $h/n$ 充分小。可再缩小常数，使 (8) 的方向严格且 $|W_n-K h|<K/3$。否则依次取规模趋于无穷、比值趋于零的反例，与前述子列论证矛盾。行别由奇偶性和 $k_0-q$ 的符号唯一确定，跨度 $q$ 随即给出唯一的 $z,w$。],[These conclusions hold uniformly for large $n$ and sufficiently small $W_n/n$, with $h=O(W_n)$. The inverse condition is sufficiently small $h/n$. Reducing the constants gives the strict signs in (8) and $|W_n-K h|<K/3$. Otherwise a sequence of counterexamples with size tending to infinity and ratio tending to zero contradicts the subsequence argument. Parity and the sign of $k_0-q$ fix the row, then $q$ fixes $z,w$ uniquely.])
  ]
  pagebreak()
  [
    #top(b([哪些整数能通过筛选],[Which integers pass the test?]))
    #sec(b([6　约化解与定理 A 的证明],[6   Reduced solutions and proof of Theorem A]))
    #b([对正范数 $M=z^2-2w^2$ 及 $z>0,w>=0$，置 $u=z+r w$。乘以单位 $lambda$ 对应递推],[For positive norm $M=z^2-2w^2$ and $z>0,w>=0$ put $u=z+r w$. Multiplication by the unit $lambda$ induces the recurrence])
    $ (z,w) |-> (3z+4w,2z+3w). quad (9) $
    #b([沿轨道逆推，恰有一个代表满足 $1<=u/sqrt(M)<lambda$，等价于 $0<=3w<2z$。事实上 $z-r w=M/u$，故每次乘除 $lambda$ 都保留整坐标，且比值唯一落入这个半开区间。此时 $w^2<4M$，$z^2<9M$，所以约化解有限。],[Stepping backwards yields exactly one representative with $1<=u/sqrt(M)<lambda$, equivalently $0<=3w<2z$. Indeed $z-r w=M/u$ and multiplication or division by $lambda$ preserves integrality. The half-open interval selects a unique power. It implies $w^2<4M$ and $z^2<9M$, so there are finitely many representatives.])

    #b([乘以 $tau=1+r$ 把 $(z,w)$ 变为 $(z+2w,z+w)$，范数变号。反向映射为 $(2w-z,z-w)$，当 $z/w->r$ 时两坐标均为正。每个 $8h+1$ 的约化解产生 C、A 两类序列，每个 $8h-1$ 的约化解产生 B、D 两类序列。第 $j$ 步规模满足 $n_j ≍ sqrt(M) lambda^j$，比较常数与 $h$ 无关。],[Multiplication by $tau=1+r$ sends $(z,w)$ to $(z+2w,z+w)$ and reverses the norm. Its inverse $(2w-z,z-w)$ has positive coordinates when $z/w$ is close to $r$. Each seed for $8h+1$ gives types C and A, each for $8h-1$ gives B and D. At step $j$ we have $n_j ≍ sqrt(M) lambda^j$ with absolute comparison constants.])

    #b([固定 $h$，沿任一这样的序列，(7) 和 (8) 给出 $W_n->K h$。反之，若 $W_n$ 有有限极限，则 $h$ 有界，取子列即可固定 $h$，再由上述约化得到所需代表。这样就证明了定理 A 的分类。],[For fixed $h$, (7) and (8) give $W_n->K h$ on each such sequence. Conversely a finite limit forces $h$ bounded. Pass to a subsequence with fixed $h$ and reduce as above. This proves the classification in Theorem A.])
    #sec(b([素因子判据与稀疏性],[Prime factors and sparsity]))
    #b([对奇数 $M>0$，若某个 $p equiv 3,5 mod 8$ 的指数为奇数，则 $R(M)=0$。否则],[For odd $M>0$, if some prime $p equiv 3,5 mod 8$ occurs to odd exponent, then $R(M)=0$. Otherwise])
    $ R(M)=product_(p ∣ M, p equiv 1,7 mod 8) (1+v_p(M)). quad (10) $
    #b([在 $ZZ[sqrt(2)]$ 中将商的两个系数分别取整到最近整数，误差的绝对范数至多 $1/2$，故可用唯一分解。由 2 的二次剩余判据，奇素数模 8 为 3、5 时惰性，为 1、7 时分裂为两个共轭因子。惰性因子对范数贡献偶次幂，分裂因子的指数有 $v_p(M)+1$ 种分配。用 $tau$ 和符号调整范数及实嵌入的正负，剩余的正实、范数一单位恰为 $lambda$ 的整数次幂，参见 \[3\]。每种分配对应一个代表。],[In $ZZ[sqrt(2)]$ rounding the two coefficients of a quotient gives absolute norm error at most $1/2$, hence unique factorization. The quadratic residue criterion for 2 makes odd primes inert in classes 3, 5 modulo 8 and split into conjugate factors in classes 1, 7. Inert primes contribute even exponents to norms. At split primes there are $1+v_p(M)$ allocations. Adjust the norm and real sign by $tau$ and $-1$. Positive norm-one units are precisely powers of $lambda$ \[3\], giving one representative per allocation.])

    #b([前六档的见证依次为 $(3,0),(5,2),(5,0),(7,3),(7,2),(7,0)$。第七档的 $55$ 和 $57$ 分别含一次因子 5 和 3。奇数平方给出无穷多档。],[Witnesses for the first six levels are $(3,0),(5,2),(5,0),(7,3),(7,2),(7,0)$. At level seven, 55 and 57 contain 5 and 3 to exponent one, respectively. Odd squares give infinitely many levels.])

    #b([令 $chi_8$ 在分裂、惰性素数上分别取 $+1,-1$，偶数处取零。该模 8 特征的部分和有界，故当 $t$ 从右趋于 1 时 $L(t,chi_8)$ 有界。欧拉乘积给出],[Let $chi_8$ be the character modulo eight taking $+1$ on split primes, $-1$ on inert primes and zero on even numbers. Its bounded partial sums keep $L(t,chi_8)$ bounded as $t$ decreases to 1. Euler products give])
    $ 2 sum_(chi_8(p)=-1) p^(-t)=ln zeta(t)-ln L(t,chi_8)+O(1)->infinity. $
    #b([故惰性素数的倒数和发散。对每种符号，排除 $v_p(8h plus.minus 1)=1$ 留下的比例为 $1-(p-1)/p^2$。对有限多个惰性素数由中国剩余定理相乘，乘积趋零。两集合的并仍为零密度。],[Thus reciprocals of inert primes have divergent sum. For each sign, excluding $v_p(8h plus.minus 1)=1$ retains a fraction $1-(p-1)/p^2$. The Chinese remainder theorem multiplies these fractions for finite sets of inert primes. The products tend to zero, hence so does the density of the union.])
    #small(b([有限范围内下降可能很慢。配套表中前 1000 档仍有 750 档可出现。零密度描述的是上限趋于无穷时的比例。],[The decline can be slow. The accompanying table still finds 750 admissible indices among the first 1,000. The density statement concerns the limiting proportion.]))
  ]
  pagebreak()
  [
    #top(b([端点访问次数与增长窗口],[Counting visits to fixed and growing windows]))
    #sec(b([7　对数计数律],[7   A logarithmic counting law]))
    #b([设 $N_c(X)$ 为 $n<=X$ 中满足 $W_n<=c$ 的规模个数。在正整数以外令 $R_-$ 为零。令],[Let $N_c(X)$ count sizes $n<=X$ with $W_n<=c$. Extend $R_-$ by zero off the positive integers. Define])
    $ D(c)=2 sum_(1<=h<c/K) (R_-(h)+R_+(h))+R_-(c/K). $
    #boxnote[
      #tag(b([定理 B],[Theorem B])) #b([对任意固定 $c>0$，有],[For every fixed $c>0$,])
      $ N_c(X)=D(c) (ln X)/(ln lambda)+O_c(1). quad (11) $
      #b([对整数 $J>=1$ 和实数 $X>=J$，以下估计中的常数是绝对的。],[For integers $J>=1$ and real $X>=J$, the following bound has an absolute constant.])
      $ N_(K J)(X)=D(K J) (ln(X/J))/(ln lambda)+O(J). quad (12) $
    ]
    #b([固定 $c$ 时，满足条件的 $h$ 有界。低于阈值的每个代表贡献两条序列，高于阈值的最终都不计入。恰在阈值时，(8) 只允许 D 类，即 $R_-(c/K)$ 条序列。由 (9)，每条计入的序列贡献 $(ln X)/(ln lambda)+O_c(1)$ 个规模，且最终互不重复，得 (11)。],[For fixed $c$, the relevant $h$ are bounded. Each representative below threshold supplies two sequences, and those above threshold eventually supply none. At equality (8) admits only type D, giving $R_-(c/K)$ sequences. By (9) each included sequence contributes $(ln X)/(ln lambda)+O_c(1)$ sizes. They are eventually disjoint, proving (11).])

    #b([例如 $R(7)=2$，代表为 $(3,1),(5,3)$，而 $R(9)=1$，代表为 $(3,0)$。故 $D(K)=2$，$K<c<2K$ 时 $D(c)=6$。],[For example $R(7)=2$ with seeds $(3,1),(5,3)$, while $R(9)=1$ with seed $(3,0)$. Hence $D(K)=2$ but $D(c)=6$ for $K<c<2K$.])
    #sec(b([统一误差的证明],[Proof of the uniform bound]))
    #b([先估算 $S(J)=sum_(1<=h<=J)(R_-(h)+R_+(h))$。令 $M=8J+1$。在 $0<=3w<2z$ 中，$z$ 为奇数恰使范数模 8 为 $1$ 或 $7$。所以只需求范数不超过 $M$ 的奇 $z$ 格点数，再减去范数为一的代表。在 $u=z+r w,v=z-r w$ 下，区域为 $1<=u/v<lambda^2,0<u v<=M$。],[First estimate $S(J)=sum_(1<=h<=J)(R_-(h)+R_+(h))$. Set $M=8J+1$. In the sector $0<=3w<2z$ the norm is 1 or 7 modulo eight exactly when $z$ is odd. Count odd-$z$ points of norm at most $M$ and subtract the unique norm-one seed. In coordinates $u=z+r w,v=z-r w$ the region is $1<=u/v<lambda^2,0<u v<=M$.])

    #b([令 $t=u v$，$y=(ln(u/v))/2$，则面积元为 $(dif t thin dif y)/(2r)$。原区域面积为 $M ln lambda/(2r)$。按 $2 times 1$ 的矩形分块，每块恰含一个奇 $z$ 格点。边界为固定分段光滑曲线放大 $sqrt(M)$ 倍，只触及 $O(sqrt(M))$ 块。因此],[With $t=u v$ and $y=(ln(u/v))/2$, the area element is $(dif t thin dif y)/(2r)$, giving area $(M ln lambda)/(2r)$. Each half-open $2 times 1$ integer tile contains one odd-$z$ point. The boundary is a fixed piecewise smooth curve scaled by $sqrt(M)$, meeting $O(sqrt(M))$ tiles. Thus])
    $ S(J)=r J ln lambda+O(sqrt(J)), quad D(K J)=2r J ln lambda+O(sqrt(J)). quad (13) $
    #b([第二式由 $2S(J-1)<=D(K J)<=2S(J)$ 得到。略去 $n<A J$，代价为 $O(J)$。取绝对常数 $A$ 充分大，第 5 节的双向判定及误差界表明，此后恰有 $D(K J)$ 条序列入选。由 $n_j ≍ sqrt(M') lambda^j$ 及各范数 $M'<=8J+1$，每条在 $[A J,X]$ 中贡献 $(ln(X/J))/(ln lambda)+O(1)$ 项。若 $X<A J$ 该式仍成立。由 (13) 求和即得 (12)。],[The second estimate follows by bounding $D(K J)$ between $2S(J-1)$ and $2S(J)$. Discard $n<A J$ at cost $O(J)$. Choose an absolute $A$ sufficiently large. Section 5 in both directions then selects exactly the $D(K J)$ sequences. Since $n_j ≍ sqrt(M') lambda^j$ with each norm magnitude $M'<=8J+1$, each contributes $(ln(X/J))/(ln lambda)+O(1)$ terms in $[A J,X]$, also valid if $X<A J$. Summation using (13) proves (12).])

    #b([最后以 $floor(c/K)$ 与 $ceil(c/K)$ 夹逼。当 $c->infinity$ 且 $X/c->infinity$ 时，得到],[Finally squeeze between $floor(c/K)$ and $ceil(c/K)$. As $c->infinity$ and $X/c->infinity$, this yields])
    $ N_c(X) ∼ c/(10+7r) ln(X/c). quad (14) $
  ]
  pagebreak()
  [
    #top(b([当阈值本身趋近端点],[When the threshold approaches a level]))
    #sec(b([8　移动阈值下的过渡公式],[8   Transition formulas for moving thresholds]))
    #b([固定正整数 $h$。低于 $h$ 的序列总数记为 $B_h$。在 $h$ 处，从下方逼近的序列数为 $L_h$，从上方逼近的为 $U_h$。由第 6 节],[Fix a positive integer $h$. Let $B_h$ count sequences at lower levels, and let $L_h,U_h$ count sequences approaching level $h$ from below and above. Section 6 gives])
    $ B_h=2 sum_(1<=j<h)(R_-(j)+R_+(j)), quad L_h=R_-(h), quad U_h=R_-(h)+2R_+(h). $
    #b([令 $ell(X)=(ln X)/(ln lambda)$，$ell_+(x)=max(0,ell(x))$。当 $X>=1$ 和 $0<epsilon<=1$ 时，定义],[Write $ell(X)=(ln X)/(ln lambda)$ and $ell_+(x)=max(0,ell(x))$. For $X>=1$ and $0<epsilon<=1$ put])
    $ F=ell_+(X epsilon), quad G=ell(min(X,1/epsilon))=ell(X)-F. $
    #boxnote[
      #tag(b([定理 C],[Theorem C])) #b([下列余项对 $X,epsilon$ 一致。],[The error terms below are uniform in $X,epsilon$.])
      $ N_(K h-epsilon)(X)=B_h ell(X)+L_h G+O_h(1), $
      $ N_(K h+epsilon)(X)=(B_h+L_h)ell(X)+U_h F+O_h(1). quad (15) $
    ]
    #b([证明。由第 5 节，除去依赖 $h$ 的有限个规模，低档全部计入，更高档全部排除。这里使用了 $epsilon<=1<K/3$。在第 $h$ 档的每条序列上，由 (8) 可取仅依赖 $h$ 的常数 $c_1,c_2>0$，使],[Proof. Outside a finite prefix depending only on $h$, Section 5 admits all sequences at lower levels and excludes all higher ones because $epsilon<=1<K/3$. On every sequence at level $h$, (8) gives constants $c_1,c_2>0$ depending only on $h$ such that])
    $ c_1/n <= |W_n-K h| <= c_2/n. $
    #b([若阈值为 $K h-epsilon$，只有 D 类可能入选。它在 $n<=c_1/epsilon$ 时一定入选，在 $n>c_2/epsilon$ 时必定落选。由 (9)，中间区间只含 $O_h(1)$ 个规模，因此计数可在 $1/epsilon$ 处截断，得到 $G+O_h(1)$。],[At threshold $K h-epsilon$ only type D can enter. It certainly enters for $n<=c_1/epsilon$ and is excluded for $n>c_2/epsilon$. By (9) the intervening interval contains only $O_h(1)$ sizes. We can therefore truncate at $1/epsilon$, obtaining $G+O_h(1)$.])

    #b([若阈值为 $K h+epsilon$，D 类全部计入。其余三类在 $n>=c_2/epsilon$ 时一定入选，在 $n<c_1/epsilon$ 时必定落选。每条贡献 $F+O_h(1)$。对有限条序列求和便得到 (15)。],[At $K h+epsilon$ all type D terms enter. The other three types enter for $n>=c_2/epsilon$ and are excluded for $n<c_1/epsilon$. Each contributes $F+O_h(1)$. Summing over the finitely many sequences proves (15).])

    #b([还可用纯整数检验方向。令 $V=8(H+h)$，则 $W_n-K h$ 的符号等于],[There is also a purely integral sign test. Put $V=8(H+h)$. The sign of $W_n-K h$ is that of])
    $ 4n^4-28n^2 V-V^2. quad (16) $
    #b([因为 $K$ 为 $t^2-56t-16=0$ 的唯一正根，取 $t=n^2/(H+h)$ 即可。在第 5 节各行中，只要 $w>=4|N|+4$ 且 $w<=z<=2w$，Lean 就能从相应范数等式推出 (16) 的严格符号。由 (7)，这些条件最终成立。],[Indeed $K$ is the only positive root of $t^2-56t-16=0$. Substitute $t=n^2/(H+h)$. For each row of Section 5, Lean proves the strict sign of (16) from the corresponding norm identity when $w>=4|N|+4$ and $w<=z<=2w$. These conditions eventually hold by (7).])
    #sec(b([第一档的例子],[Example at the first level]))
    #b([若 $epsilon=X^(-theta)$，$0<=theta<=1$，则 $G=theta ell(X)$，$F=(1-theta)ell(X)$。第一档有 $B_1=0,L_1=2,U_1=4$。取 $theta=1/2$ 可看到四种不同的增长系数。],[Taking $epsilon=X^(-theta)$ with $0<=theta<=1$ gives $G=theta ell(X)$ and $F=(1-theta)ell(X)$. At the first level $B_1=0,L_1=2,U_1=4$. The choice $theta=1/2$ exhibits four distinct growth coefficients.])
    #tab((1.75fr,1.4fr,0.8fr,1.4fr,1fr),b([计数阈值],[Threshold]),[$K-X^(-1/2)$],[$K$],[$K+X^(-1/2)$],[$K+1$],
      b([$ell(X)$ 的系数],[Coefficient of $ell(X)$]),[1],[2],[4],[6])
    #small(b([表中均允许有界误差。即使两个阈值都趋于 $K$，它们也可能在对数主项上相差四倍。若 $h$ 缺失，则 $L_h=U_h=0$，此过渡消失。],[All four counts allow bounded errors. Two thresholds with the same limit $K$ can therefore give a fourfold difference in the leading term. At a missing level $L_h=U_h=0$ and this transition disappears.]))
  ]
  pagebreak()
  [
    #top(b([有限证书与形式化范围],[Finite certificates and formal scope]))
    #sec(b([9　第一档的六条序列各取一例],[9   One example from each first-level sequence]))
    #b([下表的 $h$ 均为 1。按 $b=n-1-a$ 恢复四条边。每例在临界点之前全局最优的布局和首次追平的对手见第 4 节。最后一列是排除所有包含外部边的布局时的严格余量。],[Here $h=1$ and $b=n-1-a$ recovers all four edges. Section 4 specifies the globally optimal initial layout and first rival for each example. The last column gives the strict margin against all layouts containing an outside edge.])
    #tab((0.65fr,0.85fr,0.7fr,1fr,1.25fr,1fr,1.55fr),b([类],[Type]),[$n$],[$a$],[$H$],[$p_n$],[$W_n-K$],b([余量],[Margin]),
      [C],[507],[104],[4514],[$1\/4515$],[$>0$],[446976],
      [D],[649],[133],[7504],[$1\/7505$],[$<0$],[628260],
      [B],[746],[153],[9855],[$1\/9856$],[$>0$],[797007],
      [A],[1226],[253],[26670],[$1\/26671$],[$>0$],[8201457],
      [B],[1562],[322],[43281],[$1\/43282$],[$>0$],[13850061],
      [D],[1803],[372],[57815],[$1\/57816$],[$<0$],[24364907])

    #b([程序对四条边内的六个布局按反射归类，用广度优先搜索直接计算联合收益，并在起点与交点核对最优性。对任意边 $e=(i,j)$，记 $D_e=|i-a|+|j-b|$，$V_e=H g(e)+h binom(n,2)D_e$。仿照第 2 节，以 $O$ 替换两条边得],[Within the four edges, the code groups the six layouts by reflection, uses breadth-first search for joint savings and compares profiles at the start and crossing. For any edge $e=(i,j)$ put $D_e=|i-a|+|j-b|$ and $V_e=H g(e)+h binom(n,2)D_e$. Replacing both edges by $O$ as in Section 2 gives])
    $ T_({e,f})<=g(O)+binom(n,2)(D_e+D_f). $
    #b([令 $cal(E)$ 为四条候选边的集合。枚举单边，检验 $max_e g(e)+max_(e in.not cal(E)) g(e)<S_0$，并计算],[Let $cal(E)$ consist of the four edges. Enumerate single edges, test $max_e g(e)+max_(e in.not cal(E)) g(e)<S_0$ and compute])
    $ H S_0+h T_0-h g(O)-max_e V_e-max_(e in.not cal(E)) V_e>0. $
    #b([因此外部布局在起点和交点均严格落后。由线性，中间也不会胜出。另以最短路检验了 $5<=n<=44$ 的 420 组中心配置，并比较了前 1000 档共 2000 个正范数的枚举数与 (10)。],[All outside layouts lose strictly at both ends and therefore throughout by linearity. Further checks compare shortest paths on 420 central configurations for $5<=n<=44$ and test (10) by enumeration on 2,000 positive norms from the first 1,000 levels.])
    #boxnote[
      #tag(b([Lean 4.19.0 核验范围],[Lean 4.19.0 verification scope])) #b([104 个模块通过，完成 141 项公理依赖检查。定理 A 至 F 已用 Lean 证明。计数系数按约化解定义。式 (8) 在 Lean 中用双侧界代替。式 (10)、(13)、(14) 仍为书面证明。第 10 至 12 节给出间距、比值与三条捷径的结果。],[The 104 modules pass 141 axiom checks. Lean proves Theorems A–F using reduced seeds and two-sided bounds in place of (8). Equations (10), (13) and (14) remain written proofs. Sections 10–12 cover gaps, ratios and three shortcuts.])
    ]
    #sec(b([参考资料与说明],[References and disclosure]))
    #small[
      \[1\] Z. Zhang. #link("https://www.alphaxiv.org/abs/2611.stochastic-shortcuts-path-layout")[#text(fill:teal)[The first change of optimal layout for two independently available shortcuts on a path]]. Preprint, 2026. \
      \[2\] Z. Zhang. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/5f58ef920025785e4fd9e7fd3667b4c77359cfca/spectrum")[#text(fill:teal)[The exponent spectrum for two stochastic shortcuts on a path]]. GitHub, 2026. \
      \[3\] A. Fröhlich and M. J. Taylor. #link("https://assets.cambridge.org/97805214/38346/excerpt/9780521438346_excerpt.pdf#page=3")[#text(fill:teal)[Algebraic Number Theory]]. Cambridge University Press, introduction, p. 3.
    ]
    #small(b([本研究由作者发起，ChatGPT 参与选题、数学推导、证明撰写、数值检验与 Lean 实现。本文为供审阅的工作稿，尚未完成独立的文献优先性核查。],[The author initiated the project. ChatGPT contributed to problem selection, derivations, proofs, numerical checks and Lean code. This draft is for review. Priority has not been independently established.]))
  ]
  pagebreak()
  [
    #set text(size:b(12.75pt,12.65pt))
    #set par(leading:b(10.2pt,8.75pt))
    #top(b([10　相邻两次命中隔多远？],[10   How far apart are successive visits?]))
    #b([设 $J>=1$ 为整数。若首次切换存在且 $W_n<=K J$，就称 $n$ 为一次命中。定理 B 给出累计次数。下面把观察范围缩到单个间隔。],[Fix an integer $J>=1$. Call $n$ a visit if the first switch exists and $W_n<=K J$. Theorem B counts visits cumulatively. We now bound each individual gap.])
    #boxnote[
      #tag(b([定理 D],[Theorem D])) #b([存在绝对常数 $C_0$。若 $n>C_0 J$ 是一次命中，则下一次命中 $m$ 存在，并满足],[There is an absolute constant $C_0$ such that every visit $n>C_0 J$ has a next visit $m$ satisfying])
      $ n/(252J) <= m-n <= (252n)/J. quad (17) $
      #b([上界的存在性部分对任何起点 $n>C_0 J$ 都成立。],[The upper bound gives a visit after every starting point $n>C_0 J$.])
    ]
    #sec(b([下界　两个不同整数点之间的距离],[Lower bound from two distinct lattice points]))
    #b([由第 5 节及 (8) 的一致误差界，选取充分大的 $C_0$，使每次命中都对应 $h<=J$。此时 $n=z+w+delta$，$delta in {0,2}$，且 $|z^2-2w^2|<=9J$。由 $z+r w>=n/2$ 得 $|z-r w|<=18J/n$。],[Choose $C_0$ large enough for Section 5 to associate every visit with $h<=J$. We have $n=z+w+delta$ with $delta in {0,2}$ and $|z^2-2w^2|<=9J$. Since $z+r w>=n/2$, we obtain $|z-r w|<=18J/n$.])
    
    #b([设两次命中的坐标差为 $(x,y)$，间隔为 $g=m-n$。范数的符号决定 $delta$，因此 $(x,y)$ 不会同时为零。由 $|x+y|<=g+2$ 和 $|x-r y|<=36J/n<=1$，利用下式得 $|x+r y|<=7g$。],[For visits $n<m$ let $(x,y)$ be their coordinate difference and $g=m-n$. The sign of the norm determines $delta$, so the difference is nonzero. We have $|x+y|<=g+2$ and $|x-r y|<=36J/n<=1$. Thus $|x+r y|<=7g$ by])
    $ x+r y=(2r)/(1+r)(x+y)+(1-r)/(1+r)(x-r y). $
    #b([故 $1<=|x^2-2y^2|<=252J g/n$。],[Consequently $1<=|x^2-2y^2|<=252J g/n$.])
    #sec(b([上界　构造下一个区间中的整数点],[Upper bound by an explicit construction]))
    #b([当 $J>=20$，取首个使 $J q>=4n$ 的 $u+r v=lambda^k$，其中 $q=u+v$，$q'=u+2v$。每步 $q$ 至多增至七倍，故 $J q<=28n$。令],[For $J>=20$, take the first $u+r v=lambda^k$ with $J q>=4n$, where $q=u+v$ and $q'=u+2v$. One step multiplies $q$ by at most seven, so $J q<=28n$. Put])
    $ L=2r q+2q', quad i=floor(n/L), quad a=2floor(r i)+9. $
    #b([令 $z+r w=(u+r v)(a+2r i)$。由 $4q<=L<=7q$ 及 $7<a-2r i<=9$ 得],[Take $z+r w=(u+r v)(a+2r i)$. Since $4q<=L<=7q$ and $7<a-2r i<=9$,])
    $ n<z+w=i L+(a-2r i) q<=n+9q. $
    #b([因为 $a$ 是奇数，范数 $a^2-8i^2$ 可写成 $8h+1$。用 $a-2r i$ 的上下界直接估计，得到],[Since $a$ is odd, the norm $a^2-8i^2$ has the form $8h+1$. The bounds on $a-2r i$ give])
    $ 49<=8h+1<=(9)(6i+9)<=56i+81. $
    #b([由 $4q i<=n$ 和 $4n<=J q$ 得 $16i<=J$，故 $1<=h<=7i+10<J$。第 5 节 C 类的逆向判定给出一次命中。由 $9q<=252n/J$ 得上界。若 $J<20$，用下一页第一条 D 类序列。每步规模至多增至八倍，故距离至多 $7n$，也满足上界。],[From $4q i<=n$ and $4n<=J q$ we have $16i<=J$, so $1<=h<=7i+10<J$. The converse for row C gives a visit within $9q<=252n/J$. For $J<20$ use the first D sequence on the next page. Its successive sizes grow by a factor at most eight, giving a gap at most $7n$ as required.])
    #small(b([Lean 入口为 #raw("Ends.gap_law")。取 $C_0=100$ 乘以 #raw("Ends.bound")，未优化常数。],[Lean entry point #raw("Ends.gap_law"). Take $C_0=100$ times #raw("Ends.bound"). Constants are not optimized.]))
  ]
  pagebreak()
  [
    #set text(size:b(12.1pt,12.1pt))
    #set par(leading:b(8.8pt,7.2pt))
    #top(b([11　第一档的两种相邻比值],[11   Two ratios at the first level]))
    #b([当阈值恰为 $K$ 时，定理 B 的系数为 2。这两条序列还能给出所有充分大的命中规模的精确顺序。],[At the exact threshold $K$, the coefficient in Theorem B is two. The corresponding sequences also determine the precise order of all sufficiently large visits.])
    #boxnote[
      #tag(b([定理 E],[Theorem E])) #b([定义两列 $a_k,b_k$，初值分别为 $(11,55)$、$(21,113)$。两列均满足],[Define $a_k,b_k$ by initial pairs $(11,55)$ and $(21,113)$ respectively. Both obey])
      $ x_(k+2)=6x_(k+1)-x_k-8. quad (18) $
      #b([在所有充分大的规模中，$W_n<=K$ 当且仅当 $n$ 属于其中一列。它们按 $a_k<b_k<a_(k+1)$ 交替，且],[For all sufficiently large $n$, $W_n<=K$ holds exactly on their union. The order is $a_k<b_k<a_(k+1)$, with])
      $ b_k/a_k -> (9+4r)/7, quad a_(k+1)/b_k -> (11+6r)/7. quad (19) $
    ]
    #sec(b([证明　从两个范数为七的代表出发],[Proof from the two seeds of norm seven]))
    #b([由第 7 节，只有 D 类对阈值 $K$ 有贡献。将 $(3,1)$ 和 $(5,3)$ 分别乘以 $1+r$，得到初始坐标 $(5,4)$ 和 $(11,8)$。重复映射],[By Section 7 only row D contributes at $K$. Multiplication of $(3,1)$ and $(5,3)$ by $1+r$ gives starting coordinates $(5,4)$ and $(11,8)$. Iterate])
    $ (z,w) mapsto (3z+4w,2z+3w), quad n=z+w+2. $
    #b([两坐标均有 $(5,4)<(11,8)<(31,22)$，而映射保持逐坐标严格不等式。故交替顺序始终成立。矩阵的迹为 6、行列式为 1，对 $n-2$ 使用特征方程即得 (18)。],[Both coordinates satisfy $(5,4)<(11,8)<(31,22)$, and the map preserves strict coordinatewise order. This proves interlacing. The matrix has trace six and determinant one. Its characteristic equation applied to $n-2$ yields (18).])

    #b([两列的 $z+r w$ 每步都乘以 $lambda$，$z-r w$ 每步都乘以 $1/lambda$。因此 $b_k/a_k$ 的极限为 $(11+8r)/(5+4r)$，另一极限为 $lambda$ 除以该值。两者不同，乘积正好是 $lambda$。],[At each step $z+r w$ is multiplied by $lambda$ and $z-r w$ by $1/lambda$. Hence the limit of $b_k/a_k$ is $(11+8r)/(5+4r)$, and the other is $lambda$ divided by this value. They are distinct and their product is $lambda$.])
    #align(center,image("returns.svg",width:100%))
    #small(b([图 2　横轴为 $ln n$。两种颜色区分两列，倍数是相邻递推项的比值。],[Figure 2. Positions on the $ln n$ axis. Colors distinguish the two sequences. Labels give successive ratios.]))
    #tab((0.55fr,1fr,1fr,1fr,1.2fr,1.25fr),[$k$],[$a_k$],[$b_k$],[$a_(k+1)$],[$b_k/a_k$],[$a_(k+1)/b_k$],
      [0],[11],[21],[55],[1.909091],[2.619048],
      [2],[311],[649],[1803],[2.086817],[2.778120],
      [4],[10499],[21981],[61183],[2.093628],[2.783449])
    #small(b([表中是递推项。定理只保证充分大时与图上的命中等价，初值本身没有这项保证。第 9 节另行核验了 649 和 1803。],[The table lists recurrence terms. The graph equivalence is eventual. The initial values carry no such guarantee. Section 9 independently checks 649 and 1803.]))
    #small(b([Lean 中的 #raw("Ends.alternate") 排除中间的其他命中，#raw("Ends.two_ratios") 核验两个极限。],[In Lean, #raw("Ends.alternate") excludes intervening visits and #raw("Ends.two_ratios") proves both limits.]))
  ]
  pagebreak()
  [
    #set text(size:b(11.95pt,12.0pt))
    #set par(leading:b(8.4pt,7.1pt))
    #top(b([12　三条捷径的七点模型],[12   Three shortcuts on seven vertices]))
    #b([沿用第 2 节的距离约定，现预设三条不同的捷径。记 $S$ 为三种单边开通时的收益之和，$T$ 为三种恰有两条开通时的收益之和，$U$ 为三条全开时的收益。独立开通给出期望收益],[Keep the distance convention of Section 2 and install three distinct shortcuts. Let $S$ sum the savings of the three singleton states, $T$ sum those of the three two-edge states, and $U$ give the saving with all edges available. Independence yields the expected saving])
    $ G(p)=p(1-p)^2 S+p^2(1-p)T+p^3 U. quad (20) $
    #boxnote[
      #tag(b([定理 F],[Theorem F])) #b([在 $P_7$ 上，下表的 A、B、C 依次给出全局最优布局，切换点为],[On $P_7$ the layouts A, B and C in the table are globally optimal in succession. The switches occur at])
      $ p_1=1-sqrt(2)/2 approx 0.292893, quad p_2=(5-sqrt(13))/2 approx 0.697224. $
      #b([A 在 $(0,p_1]$ 最优，B 在 $[p_1,p_2]$ 最优，C 在 $[p_2,1]$ 最优。],[A is optimal on $(0,p_1]$, B on $[p_1,p_2]$, and C on $[p_2,1]$.])
    ]
    #align(center,image("layouts.svg",width:89%))
    #tab((0.6fr,2.8fr,0.65fr,0.65fr,0.65fr),b([布局],[Label]),b([三条捷径，顶点从 0 编号],[Three shortcuts, vertices numbered from 0]),[$S$],[$T$],[$U$],
      [A],[$(0,5), (1,5), (1,6)$],[44],[56],[21],
      [B],[$(0,4), (1,5), (1,6)$],[43],[58],[22],
      [C],[$(0,4), (0,5), (2,6)$],[40],[57],[23])
    #b([证明。按端点字典序排列，15 条合法捷径给出 $binom(15,3)=455$ 个布局。依次加入边 $(a,b)$，将每对顶点的距离更新为],[Proof. In lexicographic order the 15 eligible chords give $binom(15,3)=455$ layouts. Upon adding an edge $(a,b)$ update each distance to])
    $ min (d_(x y), d_(x a)+1+d_(b y), d_(x b)+1+d_(a y)). $
    #b([最短路至多使用新边一次，所以更新精确。逐一计算可知，对每个布局，表中都存在一行，其三个坐标均不小于该布局的对应坐标。系数非负，故只需比较三行。除以 $p>0$ 后，相邻两行的收益差为],[A shortest path needs the new edge at most once, so the update is exact. Exhaustive evaluation bounds every triple componentwise by one row. All weights are nonnegative. For $p>0$, the consecutive differences are])
    $ (G_A-G_B)/p=1-4p+2p^2, quad (G_B-G_C)/p=3-5p+p^2. $
    #b([考察两式在 $(0,1]$ 内的根和符号即得结论。],[Their roots and signs on $(0,1]$ prove the claim.])
    #sec(b([同一对布局能否两次交换领先位置？],[A pair can exchange the lead twice]))
    #b([取 $X={(0,3),(0,6),(1,4)}$ 和 $Y={(0,2),(1,5),(2,5)}$。两者的收益三元组分别为 $(34,50,21)$ 和 $(33,53,20)$，所以],[Take $X={(0,3),(0,6),(1,4)}$ and $Y={(0,2),(1,5),(2,5)}$. Their profiles are $(34,50,21)$ and $(33,53,20)$, so])
    $ G_X-G_Y=p(1-5p+5p^2). $
    #b([在 $(5-sqrt(5))/10$ 与 $(5+sqrt(5))/10$ 之间，Y 领先。其余开区间由 X 领先。两者在 $0<p<=1$ 内都未取得全局最优。更长路径上的全局最优布局能否失去领先后再次最优，仍需研究。],[Y leads between $(5-sqrt(5))/10$ and $(5+sqrt(5))/10$. X leads on either side. Neither is globally optimal for $0<p<=1$. Whether a global optimizer can lose and regain the lead on a longer path remains a question for further study.])
    #small(b([Lean 入口为 #raw("Triple.frontier")、#raw("Triple.optimum") 和 #raw("Triple.reentry")。],[Lean entry points include #raw("Triple.frontier"), #raw("Triple.optimum") and #raw("Triple.reentry").]))
  ]
}
