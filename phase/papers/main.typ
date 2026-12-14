#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([路径图上三条随机捷径的最优布局相变与回归现象],[Phase transitions and re-entry of optimal layouts for three stochastic shortcuts on a path])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第四篇],[STOCHASTIC SHORTCUTS ON A PATH  /  IV])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.14]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(13.5pt,13.6pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(12pt,10.4pt),justify:true,spacing:0.72em)
  show math.equation.where(block:true): set block(above:0.57em,below:0.57em)
  let sec(t)=block(above:15pt,below:10pt,text(font:sans,weight:"bold",size:13.2pt,fill:teal,t))
  let top(t)=block(above:0pt,below:13pt,text(font:sans,weight:"bold",size:19.5pt,fill:navy,hyphenate:false,t))
  let tag(t)=text(font:sans,weight:"bold",fill:teal,t)
  let boxnote(t)=block(width:100%,inset:(x:11pt,y:8pt),fill:rgb("#eef7f6"),stroke:(left:2.3pt+teal),t)
  let small(t)=block(text(size:b(11.1pt,11.3pt),fill:muted,t))
  let tab(cols,..args)=block(width:100%,
    text(size:b(11.2pt,11.7pt),table(columns:cols,align:center+horizon,inset:6pt,stroke:none,
    fill:(x,y)=>if y==0 {rgb("#d9eae9")} else if calc.odd(y) {rgb("#f2f6f8")} else {white},..args)))
  [
    #top(title)
    #text(font:sans,size:11.5pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,fill:muted,size:9.2pt)[#b([组合优化 · 随机网络 · 形式化证明],[Combinatorial optimization · Random networks · Formal proof])]
    #v(6pt)
    #b([在路径图上预设三条捷径，每条捷径以相同概率 $p$ 独立开通。随着可靠性提高，一个已被其他布局击败的布局能否重新成为全局最优？本文在最小化期望总距离的模型下给出肯定答案，并确定这一现象首次发生的路径规模。],[Choose three shortcuts on a path. Each is available independently with the same probability $p$. As reliability increases, can a layout lose global optimality and later regain it? For the expected sum of pairwise distances, we answer this question and determine the smallest path on which this happens.])
    #boxnote[
      #tag(b([定理 1　最小规模],[Theorem 1. Minimum order.])) #b([对 $0<p<1$，三条捷径发生全局最优回归所需的最少顶点数为 *18*。在 $P_(18)$ 上，下图中的 A 在 $p=3/5$ 时最优，在 $p=3/4$ 时严格输给 B，在 $p=7/8$ 时再次最优。],[For $0<p<1$, the minimum number of vertices permitting global re-entry with three shortcuts is *18*. On $P_(18)$ layout A below is optimal at $p=3/5$, loses strictly to B at $p=3/4$, and is optimal again at $p=7/8$.])
    ]
    #align(center,image("layouts.svg",width:95%))
    #small(b([图 1　两种布局保留共同的捷径 $(2,10)$ 和 $(2,15)$。第三条捷径在 A 中为 $(6,15)$，在 B 中为 $(7,15)$。弧线的交点不产生新顶点。],[Figure 1. Both layouts use $(2,10)$ and $(2,15)$. The third edge is $(6,15)$ in A and $(7,15)$ in B. Crossings of arcs introduce no vertices.]))
    #sec(b([为什么一次两两比较还不够],[Why the two curves alone do not settle the question]))
    #b([用 $G$ 表示期望节省的总距离。两者的收益差为],[Writing $G$ for the expected distance saved, the difference is])
    $ G_A(p)-G_B(p)=2p(3p-2)(7p-6). $
    #b([这个式子能解释两次反超，却允许第三个布局全程领先。为解决全局问题，我们对 $P_(18)$ 的 410,040 种布局给出覆盖证明，再用二次多项式的符号排除其余竞争者。对所有更小路径，割线斜率给出了可逐一核验的排除条件。],[The two reversals follow immediately, but a third layout could still beat both. We certify coverage of all 410,040 layouts on $P_(18)$ and use signs of quadratics to eliminate the remaining rivals. For smaller paths, a condition on secant slopes rules out re-entry.])
    #sec(b([与七点模型的联系],[Connection to the seven-vertex case]))
    #b([前作第 12 节给出了七个顶点上三条捷径的两个切换点，三个不同的收益组合依次获胜。这里追问的是同一组合能否重复出现。第 2 节给出精确相图，第 3、4 节证明其全局性与规模下界。],[Section 12 of the preceding paper gives two switches among three different winning profiles on seven vertices. Here we ask whether the same profile can appear twice. Section 2 states the exact diagram. Sections 3 and 4 certify global optimality and the lower bound on the order.])
  ]
  pagebreak()
  [
    #top(b([1　模型与回归的必要条件],[1   The model and a necessary condition]))
    #b([路径 $P_n$ 的顶点编号为 $0,…,n-1$。一个布局由三条互不相同的无向非路径边组成。允许共享端点。所有边的长度为 1，路径边总是可用。先确定布局，再观察三条捷径的开通情况。对开通集合 $J$，定义],[Label the vertices of $P_n$ by $0,…,n-1$. A layout consists of three distinct undirected nonedges of the path. Shared endpoints are allowed. All edges have unit length and the path edges are always available. The layout is fixed before the available subset $J$ is observed. Define])
    $ D(J)=sum_(0<=i<j<n) d_(P_n+J)(i,j), quad g(J)=D(emptyset)-D(J). $
    #b([对布局 $L$，令 $S,T,U$ 分别为只开通一条、只开通两条和全部开通时各状态收益之和。把三元组称为收益组合。],[For a layout $L$, its profile $(S,T,U)$ sums the savings over states with one, two and three available edges, respectively.])
    $ S=sum_(J subset.eq L, abs(J)=1) g(J), quad T=sum_(J subset.eq L, abs(J)=2) g(J), quad U=g(L). $
    #b([由独立性，最小化期望总距离等价于最大化],[By independence, minimizing expected total distance is equivalent to maximizing])
    $ G_L(p)=p(1-p)^2 S+p^2(1-p)T+p^3 U. $
    #b([令 $x=p/(1-p)$。除去公共正因子 $p(1-p)^2$ 后，目标为 $F_L(x)=S+T x+U x^2$。变换严格递增，逆变换为 $p=x/(1+x)$。若存在 $0<p<q<r<1$，使同一布局在 $p,r$ 时全局最优，在 $q$ 时不最优，就称发生回归。此定义允许两端并列。],[Put $x=p/(1-p)$. Dividing by $p(1-p)^2>0$ gives $F_L(x)=S+T x+U x^2$. The change of variable is strictly increasing with inverse $p=x/(1+x)$. Re-entry means that the same layout is globally optimal at $p$ and $r$, but fails to be optimal at $q$, for some $0<p<q<r<1$. Ties are allowed at the two outer probabilities.])
    #sec(b([从两条到三条捷径],[From two shortcuts to three]))
    #b([两条捷径的收益除以 $p(1-p)$ 后是 $S+U x$。任意两布局的差是仿射函数，若在区间两端非负，则在整个区间非负。因此两条捷径无法产生回归。三条捷径的差为二次式，下面的限制对任意规模都成立。],[With two shortcuts, division by $p(1-p)$ gives $S+U x$. Every pairwise difference is affine, so nonnegativity at both ends implies nonnegativity throughout. Re-entry is impossible. With three shortcuts the difference is quadratic, giving the following restriction at every order.])
    #boxnote[
      #tag(b([引理 1],[Lemma 1.])) #b([设回归者与中间击败它的对手之差为 $f(t)=c+d t+e t^2$。则],[For the returning profile minus any rival beating it in the middle, write $f(t)=c+d t+e t^2$. Then])
      $ c>0, quad d<0, quad e>0, quad d^2>4c e. $
    ]
    #b([证明。取 $0<x<y<z$，使 $f(x),f(z)>=0>f(y)$。相邻两段的割线斜率满足 $d+e(x+y)<0<d+e(y+z)$，故 $e>0$，且 $d+e x<0$。于是 $d<0$ 且 $c=f(x)-x(d+e x)>0$。最后 $4e f(y)=(2e y+d)^2+4c e-d^2<0$。],[Proof. Take $0<x<y<z$ with $f(x),f(z)>=0>f(y)$. The secant slopes satisfy $d+e(x+y)<0<d+e(y+z)$. Thus $e>0$ and $d+e x<0$, so $d<0$ and $c=f(x)-x(d+e x)>0$. Finally, $4e f(y)=(2e y+d)^2+4c e-d^2<0$.])
    #b([这里 $c,e$ 分别比较单条开通的收益和全部开通的收益。回归者在这两项都占优，只有两条开通时反而落后。判别式不等式进一步要求中间的劣势足够大。],[Here $c$ and $e$ compare the one-edge sum and the all-available saving. The returning layout leads on both counts and trails in the two-edge sum. The discriminant inequality specifies how large this deficit must be.])
  ]
  pagebreak()
  [
    #top(b([2　十八个顶点的完整相图],[2   The full phase diagram on 18 vertices]))
    #b([每行给出一种收益组合及一个实现它的布局。最后一列为达到全局最优的全部正赔率 $x$。同一组合的不同布局具有完全相同的期望收益。],[Each row gives a profile and one layout realizing it. The last column lists all positive odds $x$ at which it is globally optimal. Distinct layouts with the same profile have identical expected gains.])
    #tab((0.55fr,2.45fr,1.9fr,2.15fr),
      [#b([编号],[ID])],[#b([捷径端点],[Edges])],[$(S,T,U)$],[$x$],
      [0],[$(3,13),(3,14),(4,14)$],[$1016,1114,390$],[$(0,r_0]$],
      [1],[$(2,14),(3,14),(4,14)$],[$1015,1126,397$],[$[r_0,r_1]$],
      [2],[$(2,12),(2,15),(5,15)$],[$968,1242,475$],[$[r_1,r_2]$],
      [3],[$(2,11),(2,15),(5,15)$],[$944,1261,490$],[$[r_2,r_3]$],
      [4],[$(2,10),(2,15),(5,15)$],[$920,1280,498$],[$[r_3,r_4]$],
      [#tag[A]],[$(2,10),(2,15),(6,15)$],[$896,1287,505$],[$[r_4,2] union [6,infinity)$],
      [#text(fill:rust,weight:"bold")[B]],[$(2,10),(2,15),(7,15)$],[$872,1303,503$],[$[2,6]$])
    #align(center,image("phases.svg",width:98%))
    #small(b([图 2　横轴为概率 $p$。前五个分界值四舍五入至小数点后三位。每个内部分界点恰有左右两个相邻组合并列。],[Figure 2. Horizontal scale in $p$. The first five breaks are rounded to three decimals. Exactly the adjacent profiles tie at each interior break.]))
    #sec(b([定理 2　全部切换点],[Theorem 2. All transitions]))
    #b([上表完整刻画了 $0<p<1$ 的全局最优收益组合。对 $i=0,…,4$，$r_i$ 是对应二次式 $a x^2+b x-c$ 的唯一正根，系数依次为],[The table describes all globally optimal profiles for $0<p<1$. For $i=0,…,4$, let $r_i$ be the unique positive root of $a x^2+b x-c$ with successive coefficients])
    $ (a,b,c)=(7,12,1), (78,116,47), (15,19,24), (8,19,24), (7,7,24). $
    #b([证明。第 3 至 4 节证明表外组合严格劣于某个表内组合。把 A、B 记为 5、6。前五个相邻差 $F_(i+1)-F_i$ 正是上述五个二次式。分别代入以下相邻两数，值均由负变正。],[Proof. Sections 3–4 show that each unlisted profile loses strictly to a listed one. Number A and B as 5 and 6. The first five differences $F_(i+1)-F_i$ are the quadratics above. Each changes sign from negative to positive between the corresponding consecutive numbers below.])
    $ 1/20, quad 1/5, quad 1/2, quad 17/20, quad 1, quad 3/2. $
    #b([因此 $0<r_0<dots.h<r_4<2$。对固定的 $x$，前六行收益先增后减，最大值由所在区间确定。最后 $F_A-F_B=2(x-2)(x-6)$。B 只能在 $[2,6]$ 赶上或超过 A，此时 A 已是前六行中严格最大的。由此得到表中全部区间和并列情形。],[Hence $0<r_0<dots.h<r_4<2$. At fixed $x$ the first six values increase then decrease, allowing a tie at the peak. Finally $F_A-F_B=2(x-2)(x-6)$. B can match or beat A only on $[2,6]$, where A already strictly leads the first six rows. This proves all intervals and ties.])
    #b([换回概率后，A 的两个最优区间和 B 的最优区间分别为],[In probabilities the two winning intervals of A and the winning interval of B are])
    $ A: [r_4/(1+r_4),2/3] union [6/7,1), quad B: [2/3,6/7]. $
  ]
  pagebreak()
  [
    #top(b([3　从所有布局到少数候选],[3   From all layouts to a short list]))
    #b([路径上可选的捷径共有 $m=(n-1)(n-2)/2$ 条。按较小端点、较大端点的顺序排序，取三个严格递增的下标。每种无序布局恰出现一次。设 $D_(i j)$ 为当前距离矩阵，加入边 $(a,b)$ 后令],[There are $m=(n-1)(n-2)/2$ possible shortcuts. Sort them by their smaller and then their larger endpoint. Taking three increasing indices visits each unordered layout once. If $D_(i j)$ is the current distance matrix, adding edge $(a,b)$ gives])
    $ D'_(i j)=min{D_(i j),D_(i a)+1+D_(b j),D_(i b)+1+D_(a j)}. $
    #b([各项都由实际的走法实现。反过来，最短路可取简单路径，至多经过新边一次。按经过方向或未经过新边分类，就得到下界。从 $D_(i j)=abs(i-j)$ 开始，对每个开通子集应用此递推，计算第 1 节的三元组。],[Every term is attained by a walk. Conversely a shortest path may be chosen simple and uses the new edge at most once. The two possible orientations and the case of avoiding the edge give the lower bound. Starting from $D_(i j)=abs(i-j)$, apply the update to each available subset to compute its profile.])
    #sec(b([第一轮排除　逐坐标比较],[First reduction by coordinatewise comparison]))
    #b([对每个 $n$ 给出列表 $L_n$。逐个核验每个可行组合都被表中某个三元组逐坐标弱支配。由于 $1,x,x^2$ 都为正，只要一个坐标严格更大，收益就严格更大。第 4 节将列表进一步缩为 $H_n$，并为其中每个组合给出可行布局。],[For each order we supply a list $L_n$. Check that every feasible profile is weakly dominated in every coordinate by some row of this list. Since $1,x,x^2$ are positive, one strict inequality suffices for a strict gain. Section 4 reduces the list to $H_n$, with a feasible witness for each retained profile.])
    #tab((0.75fr,1.5fr,0.8fr,0.8fr,0.75fr,1.5fr,0.8fr,0.8fr),
      [$n$],[#b([布局数],[Layouts])],[$abs(L_n)$],[$abs(H_n)$],[$n$],[#b([布局数],[Layouts])],[$abs(L_n)$],[$abs(H_n)$],
      [4],[1],[1],[1],[12],[26,235],[13],[5],
      [5],[20],[1],[1],[13],[45,760],[21],[5],
      [6],[120],[1],[1],[14],[76,076],[28],[7],
      [7],[455],[3],[3],[15],[121,485],[27],[9],
      [8],[1,330],[6],[3],[16],[187,460],[32],[7],
      [9],[3,276],[7],[6],[17],[280,840],[28],[9],
      [10],[7,140],[9],[3],[18],[410,040],[29],[7],
      [11],[14,190],[12],[6],[],[],[],[])
    #small(b([表 2　第三列是第一轮覆盖列表的长度，第四列是保留列表的长度。证明只用到覆盖性和保留组合的可行性，允许保留仅在孤立点并列的组合。],[Table 2. The two list sizes count the covering rows and the retained rows. Only coverage and feasibility of the retained rows are needed. Profiles tied only at isolated points can be retained.]))
    #b([为便于复核，固定第一条边后，将它之后的第二条边候选按 16 条一组划分。每组包含每个候选之后的全部第三条边。任一合法三元组的第二条边偏移量除以 16，即唯一确定其所属组。],[For checking, fix the first edge and group the subsequent candidates for the second in blocks of 16. Each candidate is paired with every later third edge. Integer division of its zero-based offset by 16 locates the block uniquely.])
    #b([两种独立的距离计算可交叉检查上述数据。随文程序另用广度优先搜索对 1,174,428 种布局复算，核对每个覆盖列表及其代表布局。],[An independent breadth-first search recomputes the distances for all 1,174,428 layouts and checks each covering list and its representative layouts.])
  ]
  pagebreak()
  [
    #top(b([4　全概率区间上的严格排除],[4   Strict exclusion over all positive odds]))
    #b([从 $L_n$ 剔除一个组合 $w$ 时，可用两个不同的对手覆盖低赔率和高赔率。取 $u,v in H_n$ 及正整数 $m,k$，把正半轴在 $m/k$ 处分开。下文的 $Delta$ 表示对手减去 $w$，并记],[To discard a row $w$ of $L_n$, we may use different rivals at low and high odds. Choose $u,v in H_n$ and positive integers $m,k$. Split the positive axis at $m/k$. Write $Delta$ for the rival minus $w$ and put])
    $ Z=k^2 S+k m T+m^2 U. $
    #b([在 $0<x<=m/k$ 上用对手 $u$。直接展开得],[For $0<x<=m/k$ use rival $u$. Direct expansion gives])
    $ m^2 Delta F(x) &=(m-k x)^2 Delta S+x^2 Delta Z \
      &quad +(m-k x)x(2k Delta S + m Delta T). $
    #b([只需核验 $Delta S>=0$、$2k Delta S+m Delta T>=0$ 及 $Delta Z>0$，便有 $Delta F(x)>0$。在 $x>=m/k$ 上改用对手 $v$，重新计算差值。此时],[Checking $Delta S>=0$, $2k Delta S+m Delta T>=0$ and $Delta Z>0$ gives $Delta F(x)>0$. For $x>=m/k$ recompute the differences with rival $v$. Now])
    $ k^2 Delta F(x) &=(k x-m)^2 Delta U+Delta Z \
      &quad +(k x-m)(k Delta T+2m Delta U). $
    #b([故 $Delta U>=0$、$k Delta T+2m Delta U>=0$ 及 $Delta Z>0$ 足够。两式在分界处仍给出严格不等式。所有检验都只涉及整数。],[Thus $Delta U>=0$, $k Delta T+2m Delta U>=0$ and $Delta Z>0$ suffice. Strictness holds at the cut itself. All tests use only integers.])
    #boxnote[
    #tag(b([例],[Example.])) #b([在 $P_(18)$ 上，取 $w=(924,1254,491)$，在 $x=1$ 分段。低端用第 2 行，得到三项 $44,76,16$。高端用第 4 行，得到 $7,40,29$。两者均可严格排除对应区间内的 $w$。],[On $P_(18)$ take $w=(924,1254,491)$ and split at $x=1$. Row 2 gives the three left tests $44,76,16$. Row 4 gives the right tests $7,40,29$. Each strictly excludes $w$ on its side.])]
    #b([附表 #raw("checks/cuts.tsv") 逐行列出 145 项排除计算，包括两个对手、分点和六个整数检验值。因此任意可行组合若不在 $H_n$ 中，先用第 3 节找到一个支配它的表项，再按需选用上述严格比较，就能在每个正赔率下找到更优的可行组合。],[The file #raw("checks/cuts.tsv") lists all 145 exclusions, including both rivals, the cut and six integer tests. For any feasible profile outside $H_n$, first take a dominating row from Section 3. If it is retained, domination is strict in some coordinate. Otherwise the two tests find a strictly better retained profile for every positive odds value.])
    #sec(b([完成定理 1 的证明],[Proof of Theorem 1]))
    #b([对所有 $4<=n<=17$，逐对检查 $H_n$ 可知，任意 $a,b in H_n$ 都有 $S_a<=S_b$ 或 $U_a<=U_b$。若 $a$ 回归，它必在 $H_n$ 中，中间时刻的最优组合 $b$ 也在其中。引理 1 要求两项都严格大于，矛盾。小于四个顶点时没有合法布局。],[For every $4<=n<=17$, a pairwise check on $H_n$ gives $S_a<=S_b$ or $U_a<=U_b$ for all $a,b in H_n$. A returning profile and an intervening winner would both belong to this list. Lemma 1 requires both inequalities to be reversed strictly. Orders below four admit no layout.])
    #b([当 $n=18$ 时，A 对 B 的差为 $(24,-16,2)$。由定理 2，赔率 $3/2,3,7$ 时分别由 A、B、A 获胜。换回概率即得定理 1。],[At order 18 the difference A minus B is $(24,-16,2)$. Theorem 2 gives A, B, A at odds $3/2,3,7$. Converting back to probabilities proves Theorem 1.])
  ]
  pagebreak()
  [
    #top(b([5　复核范围与研究边界],[5   Verification and scope]))
    #b([主定理的证明由随文 Lean 4.19.0 项目给出。项目逐项连接图上的最短路、七个非空开通状态、有限枚举和实数不等式。独立的 C++ 枚举器用于发现候选，Lean 直接验证候选的充分性。],[The accompanying Lean 4.19.0 project proves the main theorems. It connects graph distances, the seven nonempty availability states, exhaustive comparisons and real inequalities. A separate C++ enumerator provides candidates. Lean checks their sufficiency directly.])
    #sec(b([批量计算的正确性],[Correctness of batched evaluation]))
    #b([用 $2048$ 进制整数存储 $18 times 18$ 个矩阵元，超出实际图的部分补零。旧距离至多 17，绕新边的候选值至多 35。对两个候选值 $a,b$，$a+1024-b$ 的第 10 位（从 0 开始计）表明 $a>=b$ 是否成立。若成立，从 $a$ 减去低 10 位的数值即得 $b$，否则保留 $a$。这些操作不会跨位借位或进位。],[Store the $18 times 18$ matrix as digits in base 2048, padding unused entries with zeros. Old distances are at most 17 and a route through a new edge costs at most 35. Bit 10 of $a+1024-b$ (counting from zero) detects $a>=b$. If set, subtracting the low ten bits from $a$ gives $b$. Otherwise keep $a$. There is no carry or borrow between digits.])
    #b([由于 $2048 equiv 1 mod 2047$，整数模 2047 等于数字和模 2047。有序距离和至多为 $P_(18)$ 的 $1938$，所以余数就是精确和。利用对称性除以二，得到无序距离和。],[As $2048 equiv 1 mod 2047$, reduction modulo 2047 sums the digits modulo 2047. The ordered distance sum is at most 1938, attained on the unaugmented $P_(18)$. The remainder thus equals the exact sum. Symmetry permits division by two.])
    #tab((1fr,1.65fr),
       [#b([证明内容],[Result])],[#b([Lean 声明],[Lean declarations])],
       [#b([最短路与收益],[Distances and gains])],[#raw("graph_exact, packed_score, by_states")],
       [#b([覆盖与缩减],[Coverage and reduction])],[#raw("cover, of_data, Hull.iff_top")],
       [#b([回归判据],[Obstruction])],[#raw("return_test, no_return")],
       [#b([全部切换点],[Transitions])],[#raw("thresholds, phase_diagram")],
       [#b([回归与最小规模],[Re-entry and minimum])],[#raw("reentry_window, first_return")])
    #b([在 $p=0$ 所有布局并列，在 $p=1$ 恰由 $U=505$ 的布局获胜（均指 $P_(18)$）。本文只在开区间内定义回归。对更大规模，哪些 $n$ 允许回归仍有待研究。],[On $P_(18)$ all layouts tie at $p=0$, and precisely those with $U=505$ win at $p=1$. Re-entry is defined in the open interval. Which larger orders permit it remains a question for further study.])
    #b([证明入口为 #raw("PhaseMain.lean")。164 个模块全部编译通过，18 项公理依赖报告只列出 Lean 的标准公理。开通概率按独立模型直接赋给七个非空状态。实数比较和有限覆盖都在 Lean 中完成。],[Start with #raw("PhaseMain.lean"). All 164 modules compiled, with only standard Lean axioms in 18 dependency reports. State probabilities are supplied directly by the independent model. Both the real comparisons and finite coverage are checked in Lean.])
    #sec(b([前作与说明],[Prior work and disclosure]))
    #small[
    Z. Zhang, #emph[The endpoint spectrum and logarithmic counts for two stochastic shortcuts], §12 (2026). #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/4e316e46a1da36ee3f3e522c3de28e3c4ee269c7/endpoint")[#tag[GitHub]].

    #b([本文承接该文的七点模型。作者提出研究目标并选择后续方向。ChatGPT 协助推导、计算、形式化证明、制图与双语写作。本文为未经同行评审的工作稿，不主张文献优先权。],[This paper continues the seven-vertex case in that work. The author set the research goal and selected this direction. ChatGPT assisted with derivations, computation, formal proofs, figures and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.])]
  ]

}
