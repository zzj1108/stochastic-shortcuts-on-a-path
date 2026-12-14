#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([26 点路径上的最优布局回归与精确采样判据],[Optimal re-entry on the 26-vertex path and an exact sampling test for three stochastic shortcuts])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第六篇],[STOCHASTIC SHORTCUTS ON A PATH  /  VI])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.14]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(13.5pt,13.5pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(13.9pt,12.6pt),justify:true,spacing:0.72em)
  show math.equation.where(block:true): set block(above:0.57em,below:0.57em)
  let sec(t)=block(above:15pt,below:10pt,text(font:sans,weight:"bold",size:14pt,fill:teal,t))
  let top(t)=block(above:0pt,below:13pt,text(font:sans,weight:"bold",size:19.5pt,fill:navy,hyphenate:false,t))
  let tag(t)=text(font:sans,weight:"bold",fill:teal,t)
  let boxnote(t)=block(width:100%,inset:(x:11pt,y:8pt),fill:rgb("#eef7f6"),stroke:(left:2.3pt+teal),t)
  let small(t)=block(text(size:b(11.1pt,11.3pt),fill:muted,t))
  let tab(cols,..args)=block(width:100%,
    text(size:b(11.2pt,11.7pt),table(columns:cols,align:center+horizon,inset:5.7pt,stroke:none,
    fill:(x,y)=>if y==0 {rgb("#d9eae9")} else if calc.odd(y) {rgb("#f2f6f8")} else {white},..args)))
  [
    #top(title)
    #text(font:sans,size:11.5pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,fill:muted,size:9.2pt)[#b([组合优化 · 概率图模型 · 形式化证明],[Combinatorial optimization · Random networks · Formal proof])]
    #v(6pt)
    #b([在路径上预设三条单位捷径，各以相同概率独立开通。最小化期望总距离的布局可能一度落败，又重新成为全局最优。回归以后，它会一直保持最优吗？],[Choose three unit shortcuts on a path, each independently available with the same probability. A layout minimizing expected total distance may lose global optimality and later regain it. Must it then remain optimal?])

    #boxnote[#tag(b([主要结论],[Main result.])) #b([26 点路径给出否定答案。完整相图有 14 个严格领先的开区间、13 个不同的最优收益组合。只有一个组合出现回归，回归后它再次落败，且此后不再胜出。],[The 26-vertex path gives a negative answer. The full diagram has 14 open phases and 13 distinct winning profiles. Exactly one profile returns. It subsequently loses again and never returns a second time.])]
    #sec(b([四个概率点看清一次回归],[Four probabilities that witness the pattern]))
    #b([顶点编号为 $0,…,25$。布局 A 和 B 都有 $(3,15),(3,22)$ 两条边，第三条边分别为 $(9,22)$ 和 $(10,22)$。比较全部 4,455,100 种布局后得到下图。],[Number the vertices $0,…,25$. Layouts A and B share $(3,15),(3,22)$. Their third edges are $(9,22)$ and $(10,22)$ respectively. Comparing all 4,455,100 layouts gives the following detail of the diagram.])
    #align(center,image("intervals.svg",width:100%))
    #small(b([图 1　横轴为开通概率 $p$，截取 $[0.55,0.96]$。色块标示全局最优收益组合。7 和 10 是第 2 节中的编号，四个希腊字母对应第 1 节的精确阈值。],[Figure 1. Globally leading profiles on $0.55≤p≤0.96$. Labels 7 and 10 refer to the table in Section 2. Section 1 gives exact values for the four marked boundaries.]))
    #sec(b([从单个例子到一般判据],[From one example to a general test]))
    #b([如果同一布局在两个概率点都最优，要怎样排除中间曾短暂落败？令 $H=binom(n,3)$。我们证明，只需检查两点之间分母为 $3H-2$ 的等距网格。该保证在更一般的单调整数收益模型中达到精确界限。],[Suppose a layout is optimal at two known probabilities. How can one exclude a brief loss between them? Put $H=binom(n,3)$. It suffices to check the intervening grid points of denominator $3H-2$. This guarantee is sharp for an unbounded sequence of payoff caps in a larger class of monotone integer games.])
  ]
  pagebreak()
  [
    #top(b([1　模型与回归区间],[1   The model and the return windows]))
    #b([在无向路径 $P_n$ 上选三条互异的非路径边，允许共享端点。所有边长度均为 1，路径边始终可用。捷径独立地以概率 $0<p<1$ 开通。在每个开通状态，收益是相对于原路径节省的无序点对距离总和。恰有一、二、三条捷径开通的各状态收益分别求和，得到组合 $v=(S,T,U)$。],[On an undirected path $P_n$, choose three distinct nonedges, possibly with shared endpoints. All edges have unit length. Path edges are permanent and each shortcut is independently present with probability $0<p<1$. In each state the payoff is the saving in total distance over unordered vertex pairs. Sum these payoffs over states of sizes one, two and three to get the profile $v=(S,T,U)$.])
    $ G_v (p)=p (1-p)^2 S+p^2 (1-p) T+p^3 U. $
    #b([最大化期望收益等价于最小化期望总距离。令 $x=p/(1-p)$，$P(x)=x/(1+x)$。除去公因子 $p(1-p)^2>0$ 后只需比较 $F_v (x)=S+T x+U x^2$。共享组合的布局始终并列。],[Maximizing expected saving minimizes expected total distance. Set $x=p/(1-p)$ and $P(x)=x/(1+x)$. Dividing by $p(1-p)^2>0$ reduces comparison to $F_v (x)=S+T x+U x^2$. Layouts sharing a profile always tie.])
    #boxnote[
      #tag(b([定理 1],[Theorem 1.])) #b([A 的全局最优集合恰为 $[α,β]union[γ,δ]$，B 的恰为 $[β,γ]$。四个端点为],[The global optimality sets of A and B are exactly $[α,β]union[γ,δ]$ and $[β,γ]$, respectively, where])
      $ α &= P((sqrt(2568)-18)/22), quad & β &= P((17-sqrt(136))/3), \
         γ &= P((17+sqrt(136))/3), quad & δ &= P((33+sqrt(1617))/4). $
      #b([它们依次约为 0.597626、0.640206、0.905249、0.948195。],[Their respective values are approximately 0.597626, 0.640206, 0.905249 and 0.948195.])]
    #sec(b([证明的关键],[The key comparison]))
    #b([由第 2 节的表，A 和 B 的差为],[The table in Section 2 gives])
    $ F_A (x)-F_B (x)=51-34x+3x^2. $
    #b([两根给出 $β,γ$。先暂时去掉 B，A 在 $[α,δ]$ 上胜出，左端与 7 号并列，右端与 10 号并列。再放回 B，它只在 $(β,γ)$ 严格超过 A，恰好挖去一个开区间。第 2 至 4 节证明没有遗漏其他竞争者。],[The two roots give $β,γ$. Temporarily remove B. Then A wins on $[α,δ]$, tying profile 7 on the left and 10 on the right. Restoring B removes exactly the open interval $(β,γ)$ from A's winning set. Sections 2–4 justify the reduction to these competitors.])
    #b([第四篇的 18 点实例在回归后保持最优直至 $p$ 趋近 1。这里 $δ<1$，因此回归也能发生在相图内部。],[In the 18-vertex example of Paper IV, the returning profile remains optimal as $p$ approaches one. Here $δ<1$, placing the entire return inside the diagram.])
    
    #boxnote[#b([本文称某组合“回归”，是指存在三个递增的概率点，该组合在首尾均全局最优（可并列），而在中间严格落败。相对于单个对手的两次反超不能单独证明回归。],[A return requires three increasing probabilities. The profile must be globally optimal at the first and last, allowing ties, and strictly beaten at the middle one. Two reversals against a single opponent alone do not certify a return.])]
  ]
  pagebreak()
  [
    #top(b([2　完整相图与唯一性],[2   The full diagram and uniqueness]))
    #b([下表按编号列出所有曾经全局最优的收益组合，每行给出一个实现。末列是暂时移除 B 后，该行与下一保留行的交点赔率所在的开区间。],[Each row gives a winning profile and one realization. The last column brackets the crossing in odds with the next retained row when B is omitted.])
    #tab((0.55fr,1.55fr,2.45fr,1fr),
      [ID],[$(S,T,U)$],[#b([三条捷径],[Three shortcuts])],[$x$],
      [0],[3238,3441,1183],[(4,20),(5,20),(5,21)],[(1/10,1/5)],
      [1],[3195,3650,1306],[(4,18),(4,21),(5,21)],[(1/5,3/10)],
      [2],[3158,3797,1415],[(4,18),(4,21),(7,21)],[(3/10,9/20)],
      [3],[3090,3916,1506],[(3,17),(3,21),(7,21)],[(9/20,1/2)],
      [4],[3047,3984,1546],[(3,17),(3,21),(8,21)],[(1/2,3/5)],
      [5],[3014,4029,1585],[(3,17),(3,22),(8,22)],[(3/5,9/10)],
      [6],[2963,4068,1609],[(3,16),(3,22),(8,22)],[(9/10,6/5)],
      [7],[2912,4107,1621],[(3,15),(3,22),(8,22)],[(6/5,3/2)],
      [8 / A],[2861,4125,1632],[(3,15),(3,22),(9,22)],[(12,20)],
      [9 / B],[2810,4159,1629],[(3,15),(3,22),(10,22)],[—],
      [10],[2795,4092,1634],[(2,15),(2,22),(9,22)],[(20,30)],
      [11],[2617,4024,1637],[(2,22),(7,22),(14,22)],[(30,40)],
      [12],[2364,3886,1641],[(2,22),(9,22),(16,22)],[—])
    #b([对每对相邻保留行，将后一行减去前一行，得 $a x^2+b x-c$，其中 $a,c>0$。唯一正根为 $(sqrt(b^2+4a c)-b)/(2a)$。逐行代入末列端点，符号均为先负后正。因此各交点严格递增。],[For adjacent retained rows subtract the earlier polynomial from the later one. The result is $a x^2+b x-c$ with $a,c>0$, so its unique positive root is $(sqrt(b^2+4a c)-b)/(2a)$. Substitution at the tabulated endpoints gives opposite signs, negative then positive. These brackets order all the crossings strictly.])

    #b([任意两个相邻交点之间，连续比较可知数值先严格上升后严格下降。交点处只有相邻两行并列。两个特殊交点的赔率依次落在 $(3/2,3)$ 和 $(3,12)$，全部位于 A 的原区间中。放回 B 即得完整顺序],[Between successive crossings the scores increase strictly along the retained rows up to one maximum and then decrease strictly. At a crossing only the adjacent rows tie. The exceptional roots are in $(3/2,3)$ and $(3,12)$, both inside A's original interval. Reinsert B to obtain])
    #boxnote[#align(center)[0 → 1 → 2 → 3 → 4 → 5 → 6 → 7 → #tag[A] → #text(fill:rust,weight:"bold")[B] → #tag[A] → 10 → 11 → 12]]
    #b([因此只有 A 的组合能回归，且至多回归一次。阶段数只计开区间，孤立的并列不另计。],[Only A's profile can return, and it can do so just once. Isolated ties are not counted as open phases.])
  ]
  pagebreak()
  [
    #top(b([3　覆盖全部布局的距离证书],[3   A distance certificate for every layout]))
    #b([26 个顶点上有 $binom(26,2)-25=300$ 条可选新边，共 $binom(300,3)=4,455,100$ 种布局。以下算法用同一上界同时检查一组布局。],[There are $binom(26,2)-25=300$ possible shortcuts and $binom(300,3)=4,455,100$ layouts. A single bound can certify many layouts at once.])
    #sec(b([距离下界给出收益上界],[From lower distances to upper savings]))
    #b([初始距离为 $d(i,j)=abs(i-j)$。给定端点候选集 $L,R$，令 $d(i,L)=min_(a in L)d(i,a)$，作如下更新。],[Start with $d(i,j)=abs(i-j)$. For sets of possible endpoints $L,R$, put $d(i,L)=min_(a in L)d(i,a)$ and update by])
    $ d'(i,j)=min{d(i,j),d(i,L)+1+d(j,R),d(i,R)+1+d(j,L)}. $
    #b([若两集合均为单点，这是精确的最短路更新。简单最短路可不用新边，或沿任一方向用它一次。对较大的集合，取最小值只会使结果变小。更新对输入距离单调，故对一个状态的各条开通边逐次更新后，每个单元仍给出真实距离下界。由原路径总距离减去所得距离总和即得收益上界。],[For singletons the update is exact. A shortest simple path avoids the new edge or uses it once in one direction. For larger sets the extra minima only decrease the result. The update is monotone in the input distances. Induction over available edges therefore gives a lower bound on every true distance and an upper bound on saving.])
    #sec(b([分组与细分],[Grouping and refinement]))
    #b([把顶点分成 13 对 ${2i,2i+1}$。一条合法捷径必连接不同的顶点对。先按两端所在的组排序，再按端点编号打破并列。三条边的组号允许重复。按七个非空开通状态计算上界并分别相加，得到 $(overline(S),overline(T),overline(U))$。],[Partition the vertices into 13 pairs ${2i,2i+1}$. A legal shortcut always joins different pairs. Sort shortcuts first by their pair indices and then by their exact endpoints. Repeated pair indices are allowed. Apply the update to all seven nonempty states and sum by state size to get $(overline(S),overline(T),overline(U))$.])
    #boxnote[#b([若证书清单中有一行逐坐标不小于该上界，就停止细分。否则先固定三条边各自的左端点，重试后再固定右端点。最后一级只检查合法且严格有序的边。每个合法布局都落在一条分支上。],[Stop if one certificate row dominates the bound coordinate by coordinate. Otherwise fix all three left endpoints, test again, then fix the right endpoints if needed. At the last level test only legal triples in strict order. Each legal layout lies on a branch.])]

    #b([Lean 将 $26×26$ 个单元打包为以 $2^13$ 为基的整数。原路径有序距离和为 5850，小于 8191。下界矩阵非负且逐项不超过原距离，因此模 8191 的余数就是各单元之和。],[Lean packs the $26×26$ cells in base $2^13$. The initial ordered distance sum is 5850, below 8191. Every entry stays between zero and its initial value, so reduction modulo 8191 recovers the exact sum of all cells.])

    #b([例如边 $(3,15)$ 的第一层候选端点集是 $L={2,3}$ 与 $R={14,15}$。若未排除，则细分到左端点 3，随后再取右端点 15。],[For instance, edge $(3,15)$ starts in the box $L={2,3}$ and $R={14,15}$. If needed, the next step fixes 3, then the last fixes 15.])
  ]
  pagebreak()
  [
    #top(b([4　从 58 行证书缩减到 13 行],[4   Reducing 58 certificate rows to 13]))
    #b([第 3 节给出 58 行的覆盖清单 $L$。对每个可行组合 $w$，至少有一行在三项上都不小于它。若组合不同，则因 $1,x,x^2$ 均为正，这一行处处严格胜过 $w$。第 2 节的 13 行组成集合 $K$，每行都经合法布局核验。只需排除其余 45 行。],[Section 3 certifies a 58-row cover $L$. Every feasible profile $w$ is coordinatewise bounded by some row. If they differ, that row strictly beats $w$ because $1,x,x^2$ are positive. The 13 rows of Section 2 form a set $K$ with verified feasible witnesses. It remains to exclude 45 rows.])
    #sec(b([用有理数分割正半轴],[Splitting the positive axis at a rational point]))
    #b([对待排除的行 $w$，取 $u,v in K$ 及正整数 $m,k$。令 $D=F_u - F_w = a+b x+c x^2$。若下列条件成立，则在 $0<x<=m/k$ 上有 $D>0$。],[For an excluded row $w$, choose $u,v in K$ and positive integers $m,k$. For $D=F_u - F_w = a+b x+c x^2$, the following conditions imply $D>0$ for $0<x<=m/k$.])
    $ a>=0, quad 2k a+m b>=0, quad Z=k^2 a+k m b+m^2 c>0. $
    #b([这是因为],[Indeed,])
    $ m^2 D=(m-k x)^2 a+(m-k x)x(2k a+m b)+x^2 Z. $
    #b([对 $F_v - F_w$ 重新取系数 $a,b,c$ 和 $Z$。若 $c>=0$、$k b+2m c>=0$、$Z>0$，则在 $x>=m/k$ 上有],[Reset $a,b,c,Z$ for $F_v - F_w$. If $c>=0$, $k b+2m c>=0$ and $Z>0$, then for $x>=m/k$ we have])
    $ k^2 (F_v - F_w)=(k x-m)^2 c+(k x-m)(k b+2m c)+Z>0. $
    #boxnote[#b([例如取 $w=(3229,3478,1204)$，用 0 号和 1 号在 $x=1/5$ 分割。两侧的三项检查值依次为 $(9,53,19)$ 和 $(102,1064,112)$。],[For example, take $w=(3229,3478,1204)$ and use rows 0 and 1 with split $x=1/5$. The three checks on each side give $(9,53,19)$ and $(102,1064,112)$, respectively.])]
    #b([全部证书见 #raw("checks/certificates.txt")。因此未列入 $K$ 的可行组合在每个正赔率处都被 $K$ 中某一行严格击败。结合第 2 节的比较，定理 1 得证。],[All certificates appear in #raw("checks/certificates.txt"). Thus every feasible profile outside $K$ is strictly beaten at each positive odds value by some member of $K$. Together with Section 2 this proves Theorem 1.])
    #sec(b([允许并列的回归],[Returns allowing ties]))
    #b([只要求两端最优且中间严格落败。第四篇的二次式判据要求回归者的 $S,U$ 都严格大于在中间击败它的对手。表中唯一满足这两项的有序对是 A 与 B。],[Require optimality at the ends and a strict loss inside. The quadratic test in Paper IV requires both $S$ and $U$ of the returning profile to exceed those of a rival beating it in between. The table has only one such ordered pair, A and B.])
  ]
  pagebreak()
  [
    #top(b([5　怎样保证不漏掉中途落败],[5   Detecting a loss between two wins]))
    #b([现在允许任意一族非负整数收益组合，满足 $S<=T<=3U$ 且 $U<=H$，其中 $H>=1$ 是整数。在路径图上取 $H=binom(n,3)$ 即可。因为每对不同顶点的距离至少为 1，总收益不超过 $sum_(i<j)(j-i-1)$。将三个单边状态分别配给包含它们的不同双边状态，即得其余不等式。],[Consider any family of nonnegative integer profiles with $S<=T<=3U$ and $U<=H$, for an integer $H>=1$. A path admits $H=binom(n,3)$ since distinct vertices stay at distance at least one and savings are at most $sum_(i<j)(j-i-1)$. Match singletons to distinct containing pairs and use monotonicity for the other inequalities.])
    #boxnote[#tag(b([定理 2],[Theorem 2.])) #b([设 $0<x<z<1$，布局 V 在 $x$ 和 $z$ 处均最优。此节 $x,y,z$ 均指概率。对任意整数 $D>=3H-2$，V 在 $(x,z)$ 内曾严格落败，当且仅当它在该区间内某个 $i/D$ 处严格落败。],[Let V be optimal at both $x$ and $z$, with $0<x<z<1$. Here $x,y,z$ denote probabilities. For any integer $D>=3H-2$, V loses strictly somewhere in $(x,z)$ if and only if it loses strictly at some $i/D$ in that interval.])]
    #sec(b([证明　严格宽度界],[Proof. A strict width bound]))
    #b([设 W 在 $x<y<z$ 的内点 $y$ 处击败 V，记 $f(p)=(G_W (p)-G_V (p))/p=a p^2+b p+c$。有 $f(x),f(z)<=0<f(y)$。两段割线斜率异号，故 $a<0$、$f'(x)>0>f'(z)$，并有 $f(1)<0$。因此 $U_W <= U_V -1$。],[Let W beat V at an interior point $x<y<z$ and put $f(p)=(G_W (p)-G_V (p))/p=a p^2+b p+c$. Then $f(x),f(z)<=0<f(y)$. Opposite secant signs give $a<0$, $f'(x)>0>f'(z)$ and $f(1)<0$. Hence $U_W <= U_V -1$.])
    $ -a=(S_V - T_V + U_V)-(S_W - T_W + U_W)<=U_V+2 U_W<=3H-2. $
    #b([用 $Δ=b^2-4a c=f'(p)^2-4a f(p)$。在 $y$ 处知整数 $Δ>=1$。在两端得 $f'(x)>=1$ 和 $f'(z)<=-1$，故 $1<=-a(z-x)<=(3H-2)(z-x)$。若首尾相等，两端导数必须为 $1,-1$，故 $Δ=1$。系数上界也须取等，得 $a=2-3H$、$U_V=H$、$U_W=H-1$，故 $f(1)=-1$。于是],[Use $Δ=b^2-4a c=f'(p)^2-4a f(p)$. At $y$ this gives the integer bound $Δ>=1$. At the ends, $f'(x)>=1$ and $f'(z)<=-1$, so $1<=-a(z-x)<=(3H-2)(z-x)$. Equality forces the endpoint slopes to be $1,-1$, hence $Δ=1$. Equality in the coefficient bound gives $a=2-3H$, $U_V=H$, $U_W=H-1$ and $f(1)=-1$. It follows that])
    $ (2a+b)^2=Δ+4a f(1)=12H-7 equiv 2 quad ("mod" 3), $
    #b([但平方数模 3 只能为 0 或 1。因此 $(3H-2)(z-x)>1$。],[which is impossible for a square. Thus $(3H-2)(z-x)>1$.])

    #b([若所有内部网格点均最优，而 $y$ 处落败，将包含 $y$ 的网格单元裁到 $[x,z]$。新两端仍最优，长度却不超过 $1/D$，矛盾。反向显然。],[If all interior grid points are optimal, clip the grid cell containing a loss to $[x,z]$. Both new endpoints are optimal, yet their distance is at most $1/D$, a contradiction. The converse is immediate.])
    #boxnote[#b([对 26 点路径，$H=2600$，分母 7798 足以检测两个已知最优点之间的严格失利。该判据本身不负责确定两端是否最优。],[For 26 vertices, $H=2600$. Denominator 7798 suffices between two known wins. The endpoint wins must be established separately.])]
  ]
  pagebreak()
  [
    #top(b([6　分母少一就可能漏检],[6   When one fewer division misses a loss]))
    #b([本节允许为七个非空状态指定任意非负整数收益，只要求开通集合扩大时收益不下降，且收益不超过 $H$。空集收益为零。],[Here the seven nonempty states may carry arbitrary nonnegative integer payoffs bounded by $H$, monotone under inclusion. The empty state pays zero.])
    #boxnote[#tag(b([定理 3],[Theorem 3.])) #b([存在任意大的 $H$，使得在上述模型中，分母 $3H-3$ 的网格漏掉某次完整的失利区间。],[For arbitrarily large $H$, a grid of denominator $3H-3$ misses an entire loss interval in this model.])]
    #sec(b([一族显式反例],[An explicit family]))
    #b([对整数 $n>=0$ 定义以下参数。此处 $n$ 只是构造的编号。],[For integers $n>=0$ define the following parameters. Here $n$ only indexes examples.])
    $ k &=3n+2, quad R=(n+1)(3n+4), quad H=R+1, \
       M &=3R=(k+1)(k+2), quad I=k(k+2), quad C=k(n+1). $
    #b([只提供两种方案 A、B。A 在单边和双边状态都支付 $C$，三边全开支付 $H$。B 的三个单边状态均为零，双边状态依次为 $R,R,R-1$，全开为 $R$。因 $C<=H$，两表均合法。相应组合为],[Offer two choices A and B. A pays $C$ on every singleton and pair, and $H$ on the triple. B pays zero on singletons, $R,R,R-1$ on pairs and $R$ on the triple. As $C<=H$, both are valid. Their profiles are])
    $ A=(3C,3C,H), quad B=(0,3R-1,R). $
    #b([直接展开得],[Direct expansion yields])
    $ M (G_A (p)-G_B (p))=p (M p-I)(M p-I-1). $
    #b([故 B 恰在 $(I/M,(I+1)/M)$ 胜出。两端并列，任何 $i/M$ 都看不到 A 严格落败。取 $(I-1)/M$ 和 $(I+2)/M$ 为外侧两个严格胜点。由于 $M=3H-3$ 且 $H$ 无界，结论成立。],[B wins exactly on $(I/M,(I+1)/M)$. Both endpoints are ties and no $i/M$ records a loss for A. The two points $(I-1)/M$ and $(I+2)/M$ are strict wins. Now $M=3H-3$ and $H$ is unbounded.])
    #align(center,image("mesh.svg",width:93%))
    #small(b([图 2　$n=0$、$H=5$。分母 12 漏掉整个开区间，分母 13 在 $9/13$ 检出失利。本构造未证明这些收益表可由真实路径实现。],[Figure 2. At $n=0$ and $H=5$, denominator 12 misses the open interval. Denominator 13 detects a loss at $9/13$. No path realization of these payoffs is claimed.]))
  ]
  pagebreak()
  [
    #top(b([7　验证范围与后续问题],[7   Verification and further questions]))
    #sec(b([从 26 点到 40 点],[From 26 to 40 vertices]))
    #b([40 点路径上，取公共边 $(5,23),(5,34)$，第三条边选 $(14,34)$ 或 $(15,34)$。这两种布局分别记为 C、D。其收益组合为 $(10881,15805,6289)$ 与 $(10746,15862,6283)$，于是],[On the 40-vertex path take common edges $(5,23),(5,34)$ and choose $(14,34)$ or $(15,34)$ as the third edge. Denote these layouts by C and D. The respective profiles are $(10881,15805,6289)$ and $(10746,15862,6283)$, giving])
    $ G_C (p)-G_D (p)=3p(11p-9)(6p-5). $
    #b([因此相对次序在 $9/11$ 和 $5/6$ 反转。像第五篇的延长反例所示，两两反超不能保证全局回归。40 点的全局判定以及发生回归的路径规模是否有无穷多个，仍待证明。],[The relative order reverses at $9/11$ and $5/6$. The extension counterexample in Paper V shows why this comparison alone cannot establish global re-entry. We leave the global question at order 40 and the infinitude of orders exhibiting re-entry unresolved.])
    #sec(b([形式化证明索引],[Formal proof index]))
    #tab((0.87fr,1.67fr),
      [#b([内容],[Result])],[#b([Lean 文件与声明],[Lean files and declarations])],
      [#b([分组上界],[Box bound])],[#raw("BoxProof.lean · encloses")],
      [#b([全覆盖与排除],[Coverage and cuts])],[#raw("Join26 · census26, Hull26 · hull26")],
      [#b([相图与唯一回归],[Diagram and return])],[#raw("Global26 · phase_diagram, unique_return")],
      [#b([通用采样判据],[Sampling])],[#raw("Sampling · strict_width, Mesh · path_mesh")],
      [#b([抽象反例],[Sharpness])],[#raw("Sharp · sharp, GlobalMain · uniform_and_sharp")],
      [#b([40 点两两比较],[Order 40 pair])],[#raw("Order40 · difference")])
    #b([全部 131 个本地模块通过 Lean 4.19.0 核验，45 份公理报告仅列标准公理。独立开通的概率权重直接写入定义。有限枚举由内核检查，另用广度优先搜索独立复算 26 点全部布局。],[Lean 4.19.0 checked 131 local modules. The 45 dependency reports list only standard axioms. Independent state weights enter by definition. The kernel checks the finite certificate. A separate breadth-first search recomputes all 26-vertex layouts.])
    #sec(b([前作与说明],[Prior manuscripts and disclosure]))
    #small[
      Z. Zhang. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/d45a9ff39c50a06d62e44919c86780c0141d0d7d/phase")[#tag[Paper IV]]. #emph[Phase transitions and re-entry of optimal layouts for three stochastic shortcuts on a path]. Working manuscript, 2026.

      Z. Zhang. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/5ceb2d9c87c9c0b084f581a59abdc7dd9447ddde/returns")[#tag[Paper V]]. #emph[Switch bounds and obstructions to re-entry for three stochastic shortcuts on a path]. Working manuscript, 2026.

      #b([作者确定研究方向。ChatGPT 协助推导、形式化证明、计算、制图和双语写作。本文未经过同行评审，不主张优先权。],[The author selected the research direction. ChatGPT assisted with derivations, proofs, computations, figures and bilingual drafting. This working manuscript has not been peer reviewed and makes no claim of priority.])]
  ]

}
