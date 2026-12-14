#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([路径上三条随机捷径的两次反超与全局最优性障碍],[Pairwise reversals and global obstructions in an infinite family of three-shortcut paths])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第八篇],[STOCHASTIC SHORTCUTS ON A PATH  /  VIII])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.14]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(14.1pt,14.1pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(16.9pt,14.6pt),justify:true,spacing:0.72em)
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
    #text(font:sans,size:11.5pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,fill:muted,size:9.2pt)[#b([组合优化 · 随机图 · 形式化证明],[Combinatorial optimization · Random graphs · Formal proof])]
    #v(6pt)
    #b([在 18 点和 26 点路径上，某个布局会先成为全局最优，随后被仅移动一个端点的对手超过，又重新成为最优。把这两个例子按同一规则放大，能否得到无穷多个全局回归实例？],[On paths of orders 18 and 26 a globally optimal layout loses to a rival that moves just one endpoint, then wins again. Does scaling these two examples yield infinitely many instances of global re-entry?])
    #align(center,image("layout.svg",width:97%))
    #small[#b([图 1　以 26 点为例，两条上弧为共有捷径。A 和 B 分别选下方的实线和虚线。顶点从 0 开始编号，所有边长度均为 1。],[Fig. 1. At order 26 the two upper arcs are shared. A uses the solid lower arc and B the dashed one. Vertices start at zero and every edge has unit length.])]
    #sec(b([主要结论],[Main results]))
    #b([对每个整数 $k≥2$，取 $n=8k+2$。当三条捷径的共同开通概率从 0 增至 1 时，A、B 在开区间内恰好交换两次次序。但从 $k=4$ 起，一旦 A 严格输给 B，A 此后就不可能再全局最优。],[For each integer $k≥2$ put $n=8k+2$. As the common availability of the three shortcuts rises from 0 to 1, A and B exchange rank exactly twice in the open interval. Yet for $k≥4$, once A loses strictly to B it can never again be globally optimal.])
    #boxnote[#b([A 在 $k≥6$ 时处处落败，B 在 $k≥21$ 时也处处落败。这些界是充分条件。更一般地，对所有充分大的路径，六个端点各自在极限比例附近小幅移动也无法恢复全局最优性。],[A never wins globally for $k≥6$, and B never wins globally for $k≥21$. These cutoffs suffice. More generally, for all sufficiently large orders, independently perturbing the six endpoints within a fixed neighborhood of their limiting proportions cannot restore global optimality.])]
    #b([证明使用可核验的分块求和法，给出随路径规模变化的精确距离多项式。是否存在无穷多个具有全局回归的路径规模仍待解决。],[The proof uses certified partitions to obtain exact distance polynomials in the order parameter. Whether infinitely many path orders exhibit global re-entry remains open.])
  ]
  pagebreak()
  [
    #top(b([1　路径模型与放大规则],[1   Model and scaling rule]))
    #b([取无向路径 $0,1,…,n-1$。布局是在原路径上预设三条互异的无向非边，允许共有端点。每条捷径以概率 $p in (0,1)$ 独立开通。所有原路径边始终可用。开通集合为 $H$ 时，记 $D(H)$ 为所有无序点对的最短距离之和。],[Take the undirected path $0,1,…,n-1$. Install three distinct nonedges, allowing shared endpoints. Each shortcut is independently available with probability $p in (0,1)$. All path edges remain available. Write $D(H)$ for the sum of shortest distances over unordered vertex pairs when precisely the shortcuts in $H$ are available.])
    #b([将 $D(H)$ 按 $|H|=1,2,3$ 分别相加，得到布局 $V$ 的三个距离总量 $S_V,T_V,U_V$。设 $x=p/(1-p)$，则期望总距离为],[For layout $V$, sum $D(H)$ over the subsets of sizes one, two and three to obtain $S_V,T_V,U_V$. Put $x=p/(1-p)$. The expected total distance is])
    $ E_V (p)=(1-p)^3 D(emptyset)+p(1-p)^2 F_V (x), $
    $ F_V (x)=S_V+T_V x+U_V x^2. $
    #b([目标是最小化 $F$。本文比较距离成本，故 $F_A-F_V>0$ 表示 V 胜过 A。若同一布局在两个概率上全局最优，而在中间某处严格落败，称为全局回归。前后两个最优点允许并列。],[Minimize $F$. We use distance costs, so $F_A-F_V>0$ means V beats A. Global re-entry requires global optimality at two probabilities and strict loss at some intermediate probability. Ties count as wins at the two observations.])
    #sec(b([五个布局],[Five layouts]))
    #b([对 $n=8k+2$，定义],[For $n=8k+2$ define])
    $ L_k (a,d)={(k+a,5k),(k+a,7k+1),(3k+d,7k+1)}. $
    #tab((0.65fr,0.8fr,2.4fr),
      [#b([布局],[Layout])],[$(a,d)$],[#b([相对 A 的变化],[Change from A])],
      [A],[$(0,0)$],[#b([参照布局],[Reference])],
      [B],[$(0,1)$],[#b([第三条边左端点右移一步],[Third left endpoint moves right by one])],
      [C],[$(-1,0)$],[#b([共用左端点左移一步],[Shared left endpoint moves left by one])],
      [E],[$(1,0)$],[#b([共用左端点右移一步],[Shared left endpoint moves right by one])],
      [J],[$(0,2)$],[#b([第三条边左端点右移两步],[Third left endpoint moves right by two])])
    #small[#b([前作 IV 和 VI 分别处理 $k=2,3$。第 VII 篇的 40 点实例不在这个等差数列内。下文的字母均为本篇局部记号。],[Papers IV and VI treated $k=2,3$. The order-40 example of Paper VII falls outside this progression. Layout letters are local to this paper.])]
  ]
  pagebreak()
  [
    #top(b([2　用有限分块证明无穷族公式],[2   Finite proofs for a growing path]))
    #sec(b([从最短路到仿射函数],[From shortest paths to affine functions]))
    #b([设规模参数为整数 $t≥t_0$，顶点总数和各捷径端点都是 $t$ 的整数仿射函数。初始距离为 $max(i-j,j-i)$。在距离矩阵 $D$ 上加入单位边 $(u,v)$，有],[Let the vertex count and the shortcut endpoints be integer affine functions of an integer parameter $t≥t_0$. The initial distance is $max(i-j,j-i)$. When inserting a unit edge $(u,v)$ into the metric $D$, use])
    $ D'_(i j)=min{D_(i j),D_(i u)+1+D_(v j),D_(i v)+1+D_(u j)}. $
    #b([每个候选项都有一条走法实现。一条最短路可取为简单路径，新边至多使用一次。按其使用方向分解路径，反向不等式随即成立。由归纳法，整张表给出图的最短距离。],[Each candidate is attained by a walk. A shortest path can be taken simple and therefore uses the inserted edge at most once. Splitting by its direction proves the reverse bound. Induction gives the graph distances.])
    #sec(b([如何证明一个分块有效],[How a cell is certified]))
    #b([对 $0≤i≤j<n$ 求和，对角线贡献为零。用整数半开区间分割三角形，每块写成],[Sum over $0≤i≤j<n$ with zero diagonal. Partition this triangle into half-open integer cells of the form])
    $ a(t)≤i<b(t), quad c(t,i)≤j<d(t,i), $
    #b([边界均为整数仿射函数。要验证线性不等式 $H(t,i,j)≥0$，若 $j$ 的系数为负，则代入 $d-1$，否则代入 $c$。随后按同一规则消去 $i$。若所得函数在 $t_0$ 处非负且斜率非负，就在全域成立。],[All boundaries are integer affine functions. To certify $H(t,i,j)≥0$ for affine $H$, substitute $d-1$ for a negative coefficient of $j$, and $c$ otherwise. Eliminate $i$ in the same way. A nonnegative value at $t_0$ and a nonnegative final slope suffice on the whole domain.])
    #b([对初始绝对值及每次加边的三项最小值，逐块验证选定项确实取得极值。不能决定时可进一步切分。最终每块得到一个仿射距离 $z=z_0+z_1 t+z_2 i+z_3 j$。],[For the initial absolute value and each three-way minimum, check that the chosen branch attains the extremum. Inconclusive cells may be subdivided. The result on each accepted cell is an affine distance $z=z_0+z_1 t+z_2 i+z_3 j$.])
    #sec(b([一个最小例子],[A first cell]))
    #b([仅开通 $(k,5k)$，并取 $0≤i<k$。当 $i≤j<3k+1$ 时，直走的距离为 $j-i$，走捷径的距离至少为 $6k+1-i-j$。后者从 $j=3k+1$ 起严格更短，直到 $j=5k$。这解释了第一份证书中的切分位置。],[With only $(k,5k)$ available and $0≤i<k$, direct distance is $j-i$. Up to $j=5k$ a route using the shortcut has minimum length $6k+1-i-j$. It wins strictly starting at $j=3k+1$. This accounts for the first certificate's column boundary.])
    #boxnote[#b([每个横带的列区间从 $i$ 连续接到 $n$，横带从 0 连续接到 $n$。核验器检查所有边界次序和终点，从而排除漏算与重算。],[Column intervals run consecutively from $i$ to $n$ in every strip. Strips run from zero to $n$. Checking the boundary orders and terminal values proves coverage without double counting.])]
  ]
  pagebreak()
  [
    #top(b([3　为什么四次代数求值足够],[3   Why four evaluations suffice]))
    #b([固定一个已经核验的分块。在固定 $t,i$ 时，将距离写成 $A+B j$。列求和给出],[Fix a certified cell. With $t,i$ held fixed write the distance as $A+B j$. Summation over its columns gives])
    $ 2 sum_(j=c)^(d-1)(A+B j)=(d-c)(2A+B(c+d-1)). $
    #b([右侧两项都是 $t,i$ 的仿射函数，写成 $(a+b i)(c+d i)$，这里重新使用字母。$a,c$ 至多为 $t$ 的一次式，$b,d$ 为常数。定义],[Both factors are affine in $t,i$. Relabel the product as $(a+b i)(c+d i)$ where $a,c$ are affine in $t$ and $b,d$ are constants. Define])
    $ R(z) = 6a c z+3(b c+a d) z(z-1)+b d z(z-1)(2z-1). $
    #b([直接相减可得 $R(z+1)-R(z)=6(a+b z)(c+d z)$。若行区间为 $[l,h)$，该块距离和的 12 倍就等于 $R(h)-R(l)$。代入仿射边界后次数至多为三。分块有限，整个距离和也具有这个性质。],[Direct subtraction gives $R(z+1)-R(z)=6(a+b z)(c+d z)$. On rows $[l,h)$, twelve times the cell sum is $R(h)-R(l)$. Substitution of affine endpoints yields degree at most three. This persists under finite summation.])
    #sec(b([从分块恢复多项式],[Recovering the polynomial]))
    #b([设 $M(t)=12D(H)$。在证明次数上界后，用 $t=3,4,5,6$ 的四个值作拉格朗日插值。对每一个已认证的参数都有],[Let $M(t)=12D(H)$. With the degree bound proved, interpolate at $3,4,5,6$. At every parameter in the certified domain,])
    $ M(t)=sum_(i=3)^6 M(i) product_(3≤j≤6, j≠i) (t-j)/(i-j). $
    #b([例如仅开通 $(k,5k)$ 时，四个输入依次为 24432、53676、100032、167436。文件 #raw("Chart00.lean") 给出全部 12 个分块。核验程序还对所有求和恒等式和插值公式进行了代数证明。],[For the single shortcut $(k,5k)$ the inputs are 24432, 53676, 100032 and 167436. The file #raw("Chart00.lean") lists all 12 cells. The summation identities and interpolation step are proved algebraically in Lean.])
    #boxnote[#b([前 27 份证书含 1008 块，服务于第 2 页的布局。另 23 份含 870 块，服务于第 7 页的比例扰动。四次求值只确定系数，通项的有效性来自分块覆盖和次数上界。],[The first 27 certificates use 1008 cells for the layouts on page 2. Another 23 use 870 for the proportional moves on page 7. The evaluations fix coefficients. Coverage and the degree proof establish validity beyond the sampled orders.])]
  ]
  pagebreak()
  [
    #top(b([4　任意大规模下的两次反超],[4   Reversals at arbitrarily large orders]))
    #b([记 $Q_V=2(F_A-F_V)$。逐个开通集合求和并相减，可得下表。前三行对每个 $k≥2$ 成立，J 行适用于 $k≥3$。],[Put $Q_V=2(F_A-F_V)$. Summing over available subsets and subtracting yields the table. The first three rows hold for all $k≥2$ and the J row for $k≥3$.])
    #tab((0.46fr,1.3fr,1.42fr,1.19fr),
      [$V$],[$1$],[$x$],[$x^2$],
      [B],[$-10k^2-4k$],[$7k^2+k+2$],[$-2k$],
      [C],[$-13k^2-5k$],[$-5k^2-7k$],[$k^2-k-2$],
      [E],[$13k^2-21k-4$],[$5k^2-39k-2$],[$-k^2-9k-4$],
      [J],[$-20k^2-20k$],[$16k^2-20k+6$],[$-14k-2$])
    #sec(b([定理 1　恰好两次反超],[Theorem 1   Exactly two crossings]))
    #b([对所有 $k≥2$，A 在 $p=1/2$ 和 $p=(4k)/(1+4k)$ 严格胜过 B，而 B 在 $p=3/4$ 严格胜过 A。],[For every $k≥2$, A beats B strictly at $p=1/2$ and $p=(4k)/(1+4k)$, while B beats A strictly at $p=3/4$.])

    #tag(b([证明　],[Proof. ]))
    #b([这三处的赔率为 $1,3,4k$。代入第一行得到],[The odds are $1,3,4k$. Substitution into the first row gives])
    $ Q_B (1)&=-3k^2-5k+2<0, \
      Q_B (3)&=11k^2-19k+6>0, \
      Q_B (4k)&=-4k^3-6k^2+4k<0. $
    #b([连续性保证前后各有一根，二次式至多有两根。因此在两根之间 B 胜，在两侧 A 胜。],[Continuity gives a root in each successive interval. A quadratic has at most two. Thus B wins between the roots and A wins outside them.])
    #b([令 $b=7k^2+k+2$。两个交点的赔率及概率分别为],[Set $b=7k^2+k+2$. The crossing odds and probabilities are])
    $ x_±=(b±sqrt(b^2-8k(10k^2+4k)))/(4k), quad p_±=x_±/(1+x_±). $
    #align(center,image("reversal.svg",width:85%))
    #small[#b([图 2　每条竖线标出 B 胜过 A 的开区间，圆点处并列。这里只比较 A 和 B。],[Fig. 2. Vertical spans mark the open intervals where B beats A. Dots mark ties. Only A and B are compared.])]
  ]
  pagebreak()
  [
    #top(b([5　从相互反超到全局排除],[5   Ruling out global optimality]))
    #sec(b([定理 2　三个不同的排除结论],[Theorem 2   Three obstructions]))
    #b([若 $k≥4$，A 在 $2/3≤p<1$ 内不可能最优，且一旦 A 严格输给 B，任何更大的开通概率也不能使 A 再次全局最优。若 $k≥6$，A 在所有概率下都无法最优。若 $k≥21$，B 亦如此。],[For $k≥4$, A cannot win on $2/3≤p<1$. Once B strictly beats A, A cannot regain global optimality at any larger probability. For $k≥6$, A never wins in the open unit interval. For $k≥21$, the same holds for B.])

    #tag(b([证明　],[Proof. ]))
    #b([表中每个对手在对应闭区间都严格胜过目标。所有区间都用赔率表示。],[Each rival below beats the target strictly throughout its listed odds interval, including its finite boundaries.])
    #tab((0.82fr,0.75fr,1fr,1fr,1fr),
      [#b([目标],[Target])],[#b([条件],[Order])],[#b([低段],[Low])],[#b([中段],[Middle])],[#b([高段],[High])],
      [A],[$k≥4$],[—],[B $[2,13]$],[C $[13,infinity)$],
      [A],[$k≥6$],[E $[0,8/5]$],[B $[8/5,13]$],[C $[13,infinity)$],
      [B],[$k≥21$],[E $[0,2]$],[J $[2,49/4]$],[C $[49/4,infinity)$])
    #b([目标为 A 时检验 $Q_V>0$，目标为 B 时检验 $Q_V-Q_B>0$。对任意待检二次式 $q$ 及有限区间 $[l,h]$，令 $y=h-x,z=x-l$。使用恒等式],[Use $Q_V>0$ for target A and $Q_V-Q_B>0$ for target B. For a quadratic $q$ on $[l,h]$ put $y=h-x,z=x-l$. Use the identity])
    $ (h-l)^2 q(x)=q(l)y^2+b y z+q(h)z^2, $
    $ b=4q((l+h)/2)-q(l)-q(h). $
    #b([把 $k$ 写成表中下界加 $u≥0$，三项系数展开后各项都非负，常数项为正。例如第二行中段的 $q(l)=6u^2/5+172u/25+32/25$。无界段直接代入 $x=l+z$ 展开。各项可逐一查阅 #raw("Signs.lean")。],[Substitute the row's lower bound plus $u≥0$ for $k$. Each control expands with nonnegative coefficients and positive constant term. In the second middle cell, for instance, $q(l)=6u^2/5+172u/25+32/25$. For a ray expand at $x=l+z$. All expansions appear in #raw("Signs.lean").])
    #boxnote[#b([例如 $k=6,x=8/5$ 时，$Q_B=32/25$ 且 $Q_E=194/25$，两个对手都严格胜过 A。覆盖区间的交接处没有遗漏并列最优的可能。],[At $k=6,x=8/5$ we get $Q_B=32/25$ and $Q_E=194/25$. Both rivals strictly beat A. Strict bounds at the joins rule out isolated ties there.])]
    #b([最后，$Q_B$ 在 $[0,2]$ 严格递增，因为 $7k^2+k+2-8k>0$。所以若 B 在赔率 2 之前已胜，直到 2 都不会失去优势。再接第一行即得结论。],[Finally $Q_B$ increases strictly on $[0,2]$ since $7k^2+k+2-8k>0$. Any earlier strict win by B persists up to 2. The first row then rules out recovery.])
  ]
  pagebreak()
  [
    #top(b([6　建立足以抵消误差的优势],[6   A margin that survives rounding]))
    #b([仅排除两个精确布局仍允许附近的布局胜出。下面将移动量放大到路径长度的固定比例，构造三个对手。取整数 $t≥100$、$m=320t+2$，定义],[Excluding two exact layouts still allows nearby winners. We now move endpoints by a fixed fraction of the order to build three rivals. For integers $t≥100$ set $m=320t+2$ and define])
    $ W=L_(40t)(0,0), quad V_1=L_(40t)(2t,0), $
    $ V_2=L_(40t)(0,2t), quad V_3=L_(40t)(-2t,0). $
    #sec(b([引理 1　统一的距离优势],[Lemma 1   A uniform cost margin]))
    #b([对每个 $x≥0$，在区间 $[0,2]$、$[2,16]$、$[16,infinity)$ 分别选取 $V_1,V_2,V_3$。选定对手 V 满足],[For $x≥0$ select $V_1,V_2,V_3$ on $[0,2]$, $[2,16]$, $[16,infinity)$ respectively. Each indicated rival V satisfies])
    #boxnote[$ F_W (x)-F_V (x)>300t^3(1+x)^2. $]

    #tag(b([证明　],[Proof. ]))
    #b([用第 3、4 页的方法，记 $6(F_W-F_V)=a+b x+c x^2$。各行按 $t^3,t^2,t$ 顺序列出三个整数系数，常数项均为零。],[Use the method on pages 3–4 and write $6(F_W-F_V)=a+b x+c x^2$. The entries below give coefficients of $t^3,t^2,t$ in that order. All constant terms vanish.])
    #tab((0.42fr,0.6fr,1fr,1fr,1fr),
      [$V$],[#b([项],[Term])],[$t^3$],[$t^2$],[$t$],
      [$V_1$],[$a$],[118820],[−1941],[−17],
      [],[$b$],[38688],[−4341],[231],
      [],[$c$],[−13670],[−966],[−10],
      [$V_2$],[$a$],[−97430],[−966],[−4],
      [],[$b$],[84258],[−9594],[−246],
      [],[$c$],[−2400],[717],[−3],
      [$V_3$],[$a$],[−130820],[1899],[17],
      [],[$b$],[−39630],[−4836],[−216],
      [],[$c$],[5510],[954],[10])
    #b([减去 $1800t^3(1+x)^2$ 后令 $t=100+u$，照第 6 页检验。每个控制量展开后系数非负，常数项为正。对应证明为 #raw("wfirst")、#raw("wmiddle") 和 #raw("wlast")。],[Subtract $1800t^3(1+x)^2$, put $t=100+u$ and apply the test on page 6. Every control has nonnegative coefficients and positive constant term. See #raw("wfirst"), #raw("wmiddle") and #raw("wlast").])
  ]
  pagebreak()
  [
    #top(b([7　端点移动和路径延长的误差],[7   Perturbations and extra vertices]))
    #sec(b([引理 2　端点变化的代价],[Lemma 2   Cost of moving endpoints]))
    #b([在两个布局中将捷径逐一配对，要求六个对应端点的位置差各不超过整数 $e≥0$。对每个开通集合及任一点对，最短距离之差的绝对值至多为 $16e$。],[Match the three shortcuts in two layouts. Suppose each of the six corresponding endpoint coordinates differs by at most an integer $e≥0$. For every availability state and vertex pair, the two shortest distances differ by at most $16e$.])

    #tag(b([证明　],[Proof. ]))
    #b([允许查询的起点、终点也各移动至多 $e$。没有捷径时，误差至多为 $2e$。若现有误差至多为 $h$，加边公式中的两条新路线各由两段旧距离和相同的单位长度组成，误差至多为 $2h$。取最小值不扩大这个界。至多三次加边即得 $16e$。],[Allow the two query points to move by at most $e$ as well. With no shortcuts the error is at most $2e$. Given a bound $h$, each new route in the insertion formula uses two old distances and the same unit length, giving error at most $2h$. Taking a minimum preserves that bound. Three insertions give $16e$.])
    #sec(b([引理 3　尾部延长的代价],[Lemma 3   Cost of extending the tail]))
    #b([若 $n=m+r$ 且 $r≥0$，原捷径保持不变，则每个开通集合的总距离增量介于 0 和 $r n^2$ 之间。旧点间距离不变，每个新增点至多贡献 $n$ 个新点对，每对距离至多 $n$。],[If $n=m+r$ with $r≥0$ and shortcuts stay fixed, each state cost increases by between zero and $r n^2$. Old distances are unchanged. Each new vertex accounts for at most $n$ new pairs at distances at most $n$.])
    #b([现在取 n 点候选布局 U，在 m 点前缀上与 W 比较。即使 U 的个别端点越过前缀，仍可直接在 n 点上应用引理 2，再用引理 3 比较两种规模的 W。对每个状态，U 的总距离至少是 W 在 m 点的总距离减去 $16e n^2$。],[Now compare a candidate U at order $n$ with W at order $m$. Even if some endpoints of U lie beyond the prefix, apply Lemma 2 at order $n$ and compare W at the two orders by Lemma 3. Each state cost of U is at least that of W at order $m$ minus $16e n^2$.])
    #sec(b([如何合并两项误差],[Combining both errors]))
    #b([取 W 的对手 V。对同一个开通状态，用下标表示布局、上标表示路径规模。V 的所有端点都在前缀内，故],[Take a rival V of W. For the same availability state, index costs by layout and order. Every endpoint of V lies in the prefix, so])
    $ D_U^n - D_V^n ≥ D_W^m-16e n^2-(D_V^m+r n^2). $
    #b([这一步允许 U 的两个原本相同的端点移到不同的顶点上。],[The comparison allows endpoints that initially coincide to move to different vertices.])
    #boxnote[#b([由于三种状态大小的个数分别为 3、3、1，总误差最多乘以 $3+3x+x^2≤3(1+x)^2$。这解释了引理 1 中统一选取的因子。],[The state counts by size are 3, 3 and 1. Thus the error multiplier is $3+3x+x^2≤3(1+x)^2$, explaining the common factor in Lemma 1.])]
  ]
  pagebreak()
  [
    #top(b([8　排除一个固定比例邻域],[8   Excluding a fixed neighborhood]))
    #sec(b([定理 3　有限尺度的排除条件],[Theorem 3   A finite-scale exclusion test]))
    #b([取 $t≥100$，$m=320t+2≤n≤321t$，$r=n-m$。若一个合法布局 U 的六个端点与 W 的对应坐标相差各不超过 $e$，且],[Let $t≥100$, $m=320t+2≤n≤321t$, and $r=n-m$. Suppose a legal layout U has all six coordinates within $e$ of their counterparts in W and])
    #boxnote[$ 1100(16e+r)≤t. $]
    #b([则 U 在每个 $0<p<1$ 都输给某个合法布局。],[Then U loses to a legal competitor at every $0<p<1$.])

    #tag(b([证明　],[Proof. ]))
    #b([取引理 1 中的对手 V，并保持其端点不变地延长路径。用上标标明规模。由两项误差界，],[Choose V from Lemma 1 and extend the path without moving its endpoints. Superscripts below denote the order. The two error bounds imply])
    $ F_U^n - F_V^n ≥ F_W^m-F_V^m - 3(16e+r)n^2(1+x)^2. $
    #b([因 $3(16e+r)n^2≤(3 dot 321^2)/1100 t^3<300t^3$，右侧严格为正。形式化证明对 U 使用更紧的 $16e m^2$，只比较前缀内的点对。],[Since $3(16e+r)n^2≤(3 dot 321^2)/1100 t^3<300t^3$, the right side is positive. The formal proof uses the tighter $16e m^2$ for U by comparing only pairs internal to the prefix.])
    #sec(b([推论　不限制路径规模的余数],[Corollary   Every sufficiently large order]))
    #b([当 $n≥4 dot 10^9$ 时，把每个端点编号除以 $n$。若按某种边顺序排列后的六个坐标，与下列向量各分量相差都不超过 $1/16000000$，则该布局不可能全局最优。],[For $n≥4 dot 10^9$, divide each endpoint coordinate by $n$. If some ordering of the edges places all six normalized coordinates within $1/16000000$ of the corresponding entries below, global optimality is impossible.])
    $ (1/8,5/8,1/8,7/8,3/8,7/8). $
    #b([取 $t=floor((n-2)/320)$，$e=floor(t/20000)$。这时 $t≥12499999$，$0≤r≤319$。W 与理想位置之间的误差至多为 281，且 $n/16000000+281≤e$，此外 $1100(16e+r)≤0.88t+350900≤t$，故可用定理 3。这些常数只为给出明确的充分条件。],[Take $t=floor((n-2)/320)$ and $e=floor(t/20000)$. Then $t≥12499999$, $0≤r≤319$. W differs from the ideal coordinates by at most 281, and $n/16000000+281≤e$. Also $1100(16e+r)≤0.88t+350900≤t$. Theorem 3 applies. These conservative constants provide an explicit sufficient condition.])
  ]
  pagebreak()
  [
    #top(b([9　研究范围与复现],[9   Scope and reproducibility]))
    #b([若一列布局的规模趋于无穷，且归一化端点趋向第 9 页给出的向量，则从某项起，任何开通概率都不能使它全局最优。即使每条捷径的两端分别作次线性扰动，结论仍适用。这里没有排除其他极限形状。],[If the orders tend to infinity and the normalized endpoints converge to the vector on page 9, eventually no availability probability can make those layouts globally optimal. Independent sublinear perturbations preserve the conclusion. Other limiting shapes remain possible.])
    #sec(b([核验与边界],[Verification and scope]))
    #tab((1.08fr,2.12fr),
      [#b([内容],[Claim])],[#b([Lean 文件与声明],[Lean file and declaration])],
      [#b([图最短路],[Graph distances])],[#raw("Model · graph, factor")],
      [#b([仿射核验],[Affine checks])],[#raw("Sound · run_sound, Sum · certified")],
      [#b([插值和代数],[Interpolation])],[#raw("Cubic · evaluate, Costs · cost00–cost49")],
      [#b([两个交点],[Crossings])],[#raw("Crossing · roots, crossings")],
      [#b([反超与排除],[Reversals and exclusion])],[#raw("Ladder · pairwise, no_recovery, base_never, slide_never")],
      [#b([统一误差],[Uniform bounds])],[#raw("Stability · compare, Transfer · tube")],
      [#b([无界规模],[Unbounded orders])],[#raw("LadderMain · exclude_corridor, arbitrarily_large")])
    #b([Lean 4.19.0 复核了 67 个模块。25 项公理报告仅涉及标准公理。两个交点与完整胜负区间也在核验范围内。Python 重建全部证书。独立的 C++ 广度优先搜索在抽样规模上核对了 297 个整数，不参与形式化证明。],[Lean 4.19.0 checked 67 modules. The 25 axiom reports list only standard axioms. The proof includes both crossings and the full pairwise ordering. Python reconstructs all certificates. An independent C++ breadth-first search verifies 297 integers at selected orders and is external to the formal proof.])
    #sec(b([系列前作与说明],[Earlier manuscripts and disclosure]))
    #small[
      Z. Zhang, 2026. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/14c718964e8d8ac30b0add26bd5b573e45b25eec")[#tag[Stochastic shortcuts on a path]]. #b([以下均为研究工作稿。],[Working manuscripts.])

      #tag[IV]   Phase transitions and re-entry of optimal layouts for three stochastic shortcuts on a path. #tag[V]   Switch bounds and obstructions to re-entry for three stochastic shortcuts on a path.

      #tag[VI]   Optimal re-entry on the 26-vertex path and an exact sampling test for three stochastic shortcuts. #tag[VII]   Global re-entry on the 40-vertex path and the critical odds ratio for moving one endpoint.

      #b([作者发起并指导本项目。ChatGPT 协助推导、证明、形式化、计算、制图和双语写作。本文未经同行评审，不主张优先权。],[The author initiated and directed the project. ChatGPT assisted with derivations, proofs, formalization, computation, figures and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.])
    ]
  ]

}
