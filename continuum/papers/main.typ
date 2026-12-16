#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([路径上随机捷径的连续极限与最优布局回归],[Continuum limits and re-entry of optimal shortcut layouts on paths])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第九篇],[STOCHASTIC SHORTCUTS ON A PATH  /  IX])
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
    #text(font:sans,size:11.5pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,fill:muted,size:9.2pt)[#b([组合优化 · 随机图 · 形式化证明],[Combinatorial optimization · Random graphs · Formal proof])]
    #v(6pt)
    #b([在一条长路径上安装 $k$ 条可能失效的捷径。随着开通概率增加，同一个布局可能先达到全局最优，中途落败，再重新取得最优。若让路径越来越长，中间那次落败还有多大？],[Place $k$ independently available shortcuts on a long path. As the availability increases, a layout may first minimize expected distance, lose to a rival and then minimize again. How much of the intervening loss can survive as the path grows?])
    #align(center,image("gaps.svg",width:92%))
    #small[#b([图 1　取第八篇的 A、B 布局与 $p=1/2$。纵轴为两者的归一化成本差绝对值乘 $10^4$。绿色取有限图，橙色取相同端点的连续模型。各点独立计算，布局见第 9 页。],[Fig. 1. Absolute cost differences times $10^4$ for A and B of Paper VIII at $p=1/2$. Teal shows the finite path and orange the continuum at the same endpoints. Each point is computed separately. See p. 9 for the layouts.])]
    #sec(b([摘要],[Abstract]))
    #b([我们把有限路径上的顶点放在单位区间上，并将极限中的捷径视作零长度连接。对固定的任意 $k$，归一化全局最优值以 $O(1/n)$ 的误差逼近连续最优值，且误差界对所有概率同时成立。即使连续布局出现重合的捷径，也能构造互异的有限边。],[Map the vertices to the unit interval and give available shortcuts zero length in the limit. For every fixed $k$, normalized global minima converge at rate $O(1/n)$ uniformly over availability probabilities. The construction produces distinct finite edges even when several limiting shortcuts coincide.])
    #boxnote[#b([连续模型中固定幅度的全局回归，等价于一列越来越长的路径上允许误差趋零的回归。两条捷径无法产生这种现象。三条捷径的存在性仍待解决。],[A fixed positive re-entry gap in the continuum is equivalent to re-entry with vanishing tolerance along growing paths. We rule this out for two shortcuts. Existence for three remains open in this work.])]
  ]
  pagebreak()
  [
    #top(b([1　两个模型与最优值],[1  Two models and their minima]))
    #b([路径顶点为 $0,…,n-1$。布局 $v$ 指定 $k$ 对带标签的端点 $(i,j)$，其中 $i+1<j$。不同标签的端点对互异，允许共用单个端点。路径边始终存在，每条捷径独立地以概率 $p in [0,1]$ 开通。所有边长度为 1。记开通标签集为 $S$，图距离为 $D_S$。定义],[A layout $v$ on vertices $0,…,n-1$ consists of $k$ labelled pairs $(i,j)$ with $i+1<j$. Pairs are distinct but may share endpoints. All path edges are present. Each shortcut opens independently with probability $p in [0,1]$. Every edge has unit length. For open labels $S$ let $D_S$ denote graph distance. Define])
    $ F_n (v,p)=1/n^3 bb(E)_p sum_(i,j=0)^(n-1) D_S (i,j), quad M_n (p)=min_v F_n (v,p). $
    #b([这里取有序点对。与前文无序点对之和相比，乘数为 $2/n^3$，不改变最优布局。记 $overline(v)$ 为两个端点都除以 $n$ 后的布局。],[Pairs are ordered. This multiplies the earlier unordered objective by $2/n^3$ without changing its optimizers. Write $overline(v)$ for the layout obtained by dividing each endpoint by $n$.])
    #sec(b([连续模型],[Continuous model]))
    #b([取 $u in K_k = {(x,y): 0≤x≤y≤1}^k$。允许零长度、重合与共用端点。各标签仍独立。沿区间按通常长度行走，经过开通捷径免费。以 $d_S^u$ 表示最短路伪度量。],[Take $u in K_k = {(x,y): 0≤x≤y≤1}^k$. Degenerate, coincident and incident pairs are allowed. Labels remain independent. Travel along the interval at ordinary length and cross an open shortcut for free. Denote the resulting pseudometric by $d_S^u$.])
    $ E(u,p)=bb(E)_p integral_0^1 integral_0^1 d_S^u (x,y) dif y dif x, quad M(p)=min_(u in K_k) E(u,p). $
    #boxnote[
      #tag(b([定理 1],[Theorem 1])) #b([取整数 $r≥0$，满足 $k≤r^2$ 和 $n≥2r+1$。两个最小值均能取到，对全部 $p in [0,1]$ 有],[For integer $r≥0$ with $k≤r^2$ and $n≥2r+1$, both minima are attained. For every $p in [0,1]$,])
      $ -1/n ≤ M_n (p)-M(p) ≤ (1+k p(4r+5))/n. $
    ]
    #b([例如，取 $k=3,r=2$，上界为 $(1+39p)/n$。该界偏重通用性，在小图上可能很宽。],[For $k=3,r=2$ the upper bound is $(1+39p)/n$. The bound can be loose on short paths.])
  ]
  pagebreak()
  [
    #top(b([2　每条捷径的误差只计一次],[2  Charging each shortcut once]))
    #b([固定开通状态。由 $d(x,y)=|x-y|$ 出发，为一条长度 $w≥0$ 的捷径 $(a,b)$ 作如下更新，记结果为 $T d$。],[Fix a state. Start with $d(x,y)=|x-y|$. For a shortcut $(a,b)$ of length $w≥0$ update the current distance to $T d$ by taking the minimum of])
    $ d(x,y), quad d(x,a)+w+d(b,y), quad d(x,b)+w+d(a,y). $
    #b([任何重复经过新边的路线都可以删去闭合段，费用不会上升。故只需考虑不经过或沿两个方向之一经过一次，三项都能实现。这也证明了更新保留伪度量性质。重复更新得到最短路。将有限图放在 $i/n$ 上并取 $w=1/n$ 时，网格点上的结果恰为 $D_S/n$。],[A closed segment between repeated visits can be deleted at no extra cost. It suffices to avoid the new edge or traverse it once in either direction. Each term is attainable. This gives the shortest path update and preserves the pseudometric laws. For vertices at $i/n$ and $w=1/n$ the result on grid points is exactly $D_S/n$.])
    #sec(b([引理 2　带误差的约束],[Lemma 2. Approximate constraints]))
    #b([所得距离是满足 $f≤|x-y|$ 和所有开通边约束 $f(a_i,b_i)≤w$ 的最大伪度量。事实上，由三角不等式，任何这样的 $f$ 若在更新前不超过 $d$，更新后也不超过上述三项中的任何一项。],[The result is the greatest pseudometric bounded by the line distance with $f(a_i,b_i)≤w$ on all open pairs. Indeed, if such an $f$ lies below $d$, its triangle inequalities bound it by each of the three displayed terms. Induct over the updates.])
    #b([现在仅假设 $f(a_i,b_i)≤w+e_i$，其中 $e_i≥0$，并保留直线距离上界。对 $f$ 逐条执行更新。每次更新只会减小距离，所以此前的约束仍成立。本次每项至多下降 $e_i$，因为经 $(a_i,b_i)$ 的原有路线满足三角不等式。最后应用最大性即得],[Allow violations $f(a_i,b_i)≤w+e_i$, with $e_i≥0$, retaining the line bound. Update $f$ once per edge. Decreasing distances preserves earlier constraints. By the triangle inequality each candidate is at least the old distance minus $e_i$. Apply maximality to the repaired pseudometric to obtain])
    $ f(x,y) ≤ d_S (x,y) + sum_(i in S) e_i. $
    #boxnote[#b([从长度 $1/n$ 改为零时，费用下降介于 $0$ 与 $|S|/n$ 之间。每个标签以概率 $p$ 开通，因此平均下降至多 $k p/n$。],[Changing tolls from $1/n$ to zero decreases cost by at most $|S|/n$. Averaging over states gives at most $k p/n$.])]
  ]
  pagebreak()
  [
    #top(b([3　端点移动与积分误差],[3  Motion and integration error]))
    #b([对同标签的两个布局 $u,z$，记端点总位移与单个坐标最大位移为],[For layouts $u,z$ with matched labels let total motion and maximum coordinate motion be])
    $ L(u,z)=sum_(i=1)^k (|x_i-x_i'| + |y_i-y_i'|), quad rho(u,z)=norm(u-z)_infinity. $
    #b([在 $u$ 的距离中，$z$ 的第 $i$ 条开通边至多花费原长度加上两个端点的位移。应用引理 2，交换两布局再取平均。每条边的位移仅在开通时计入，便得],[In the distance of $u$, each open edge of $z$ costs at most its toll plus both endpoint displacements. Apply Lemma 2 in both directions and average. Each displacement is charged only when its label is open. Thus])
    $ |E(u,p)-E(z,p)| ≤ p L(u,z) ≤ 2k p rho(u,z), $
    $ |F_n (v,p)-F_n (w,p)| ≤ p L(overline(v),overline(w)). $
    #b([每一状态下的面积也随端点连续。期望为这些面积与状态概率的有限加权和，故 $E$ 关于布局和概率联合连续。],[State areas are continuous in the endpoints by the same argument. Their finite weighted sum, with polynomial weights in $p$, makes $E$ jointly continuous.])
    #sec(b([引理 3　左端点求积],[Lemma 3. Left endpoint quadrature]))
    #b([每个伪度量都不超过直线距离。固定一个变量，另一变量上的距离函数 $f$ 由三角不等式得 $|f(x)-f(y)|≤|x-y|$。记 $h=1/n$，则],[Every pseudometric used here is bounded by line distance. Holding one variable fixed, the triangle inequality gives $|f(x)-f(y)|≤|x-y|$. For $h=1/n$,])
    $ abs(integral_a^(a+h) f(x) dif x - h f(a)) ≤ integral_a^(a+h) (x-a) dif x = h^2/2. $
    #b([相加后，一维误差至多 $1/(2n)$。先对一个变量积分仍保持另一个变量的同一界，故两次求积误差之和至多 $1/n$。再计入捷径长度的单向误差，得到],[Sum the cells to get $1/(2n)$ in one dimension. Integrating out one variable preserves the Lipschitz bound in the other. The two errors sum to at most $1/n$. Including the one-sided toll correction gives])
    #boxnote[$ -1/n ≤ F_n (v,p)-E(overline(v),p) ≤ (1+k p)/n. $]
  ]
  pagebreak()
  [
    #top(b([4　重合的捷径怎样分开],[4  Separating coincident shortcuts]))
    #tag(b([引理 4],[Lemma 4])) #b([在定理 1 的条件下，对任意 $u in K_k$，都存在合法的有限布局 $v$，满足],[Under the hypotheses of Theorem 1, every $u in K_k$ admits a legal finite layout $v$ with])
    $ rho(overline(v),u) ≤ (2r+2)/n. $
    #b([令 $m=n-2r-1$。对每对端点 $x≤y$，令 $A=floor(m x)$，$B=floor(m y)$。在下列整数区间中分别选一个坐标，组成候选边 $(i,j)$。],[Set $m=n-2r-1$. For each pair $x≤y$ put $A=floor(m x)$ and $B=floor(m y)$. Choose one integer from each interval to obtain a candidate $(i,j)$.])
    $ A ≤ i < A+r, quad B+r+1 ≤ j < B+2r+1. $
    #align(center,image("grid.svg",width:88%))
    #small[#b([图 2　$k=3,r=2,n=10$。三个重合标签都取 $(0.4,0.6)$。区域给出四对候选边，可选 $(2,6),(3,6),(2,7)$ 分给三个标签。],[Fig. 2. With $k=3,r=2,n=10$, three labels coincide at $(0.4,0.6)$. The rectangle offers four pairs. Assign $(2,6),(3,6),(2,7)$ to the three labels.])]
    #b([由 $A≤B≤m$ 可知 $i+2≤j≤n-1$。每个标签有 $r^2≥k$ 个候选，对标签逐一选取时，至多 $k-1$ 对已用，因而总有新边可选。$k=0$ 时直接取空布局。],[Since $A≤B≤m$, every pair has $i+2≤j≤n-1$. Each label has $r^2≥k$ candidates. With at most $k-1$ used at any step, a fresh pair exists. For $k=0$ take the empty layout.])
    #b([任一坐标 $t$ 及其所选整数 $l$ 满足 $m t-1<l≤m t+2r$。将 $n t=m t+(2r+1)t$ 代入并用 $0≤t≤1$，得 $|l-n t|≤2r+2$。除以 $n$ 即证。],[Each coordinate $t$ and selected integer $l$ satisfy $m t-1<l≤m t+2r$. Substitute $n t=m t+(2r+1)t$ and use $0≤t≤1$ to get $|l-n t|≤2r+2$. Division by $n$ proves the claim.])
  ]
  pagebreak()
  [
    #top(b([5　从单个布局到全局最优],[5  From a layout to a global minimum]))
    #tag(b([定理 1 的证明],[Proof of Theorem 1.])) #b([闭有界集合 $K_k$ 紧致且非空。由连续性，$E$ 取得最小值。引理 4 保证有限可行集非空，故有限最小值也存在。],[The nonempty closed bounded set $K_k$ is compact. Continuity gives a minimizer of $E$. Lemma 4 makes the finite feasible set nonempty, so a finite minimizer exists as well.])
    #b([引理 3 对每个有限布局给出 $F_n (v,p)≥M(p)-1/n$。反过来，对任意连续布局 $u$ 用引理 4 选择 $v$。同一个 $v$ 对所有概率都满足],[Lemma 3 gives $F_n (v,p)≥M(p)-1/n$ for each finite layout. Conversely, use Lemma 4 for any continuum layout $u$. The same choice of $v$ works simultaneously for all probabilities, with])
    $ F_n (v,p) ≤ E(u,p)+2k p (2r+2)/n+(1+k p)/n $
    $ = E(u,p)+(1+k p(4r+5))/n. $
    #b([取 $u$ 为连续最优布局即得上界。固定 $k$，可取 $r=ceil(sqrt(k))$，故关于 $p$ 一致收敛。],[Minimize over $u$ for the upper bound. Taking $r=ceil(sqrt(k))$ at fixed $k$ gives uniform convergence in $p$.])
    #sec(b([定理 5　近似最优布局的极限],[Theorem 5. Limits of near minimizers]))
    #b([若 $F_n (v,p)≤M_n (p)+epsilon$，则对每个 $u in K_k$，由引理 3 与上式得],[If $F_n (v,p)≤M_n (p)+epsilon$, Lemma 3 and the preceding construction give, for every $u in K_k$,])
    $ E(overline(v),p)≤E(u,p)+(2+k p(4r+5))/n+epsilon. $
    #b([固定 $k$，令 $n_j→infinity$，$p_j→p$，$epsilon_j→0$。任取满足上述条件的一列布局，由紧致性其归一化布局有收敛子列。沿任一收敛子列对上式取极限。由联合连续性，极限布局的成本不高于任意 $u$，因而全局最优。],[Fix $k$ and take $n_j→infinity$, $p_j→p$, $epsilon_j→0$. For a sequence of such layouts, compactness gives a convergent subsequence of the normalized layouts. Pass to the limit along any convergent subsequence. By joint continuity the limit costs no more than any competitor $u$, so it is globally optimal.])
    #boxnote[#b([应用　若右端严格小于候选 $z$ 的成本再减去 $2k p rho(z,overline(v))$，则 $v$ 不可能满足假设的最优性误差。],[Exclusion test. If the right side is below $E(z,p)-2k p rho(z,overline(v))$, the proposed $v$ cannot be within the given tolerance.])]
  ]
  pagebreak()
  [
    #top(b([6　怎样定义能保留的回归],[6  Which kind of re-entry persists?]))
    #b([固定 $k$ 和三个概率 $0<a<b<c≤1$，给定归一化损失 $d>0$。前后两处都允许并列最优。下面的两个条件都要求前后使用同一布局。],[Fix $k$, three probabilities $0<a<b<c≤1$ and a normalized loss $d>0$. Ties are allowed at the two outer probabilities. In both conditions below the same layout must win or nearly win at both.])
    #sec(b([条件 C　连续模型中的回归],[Condition C. Continuum re-entry]))
    #b([存在 $u,w in K_k$ 使得],[There exist $u,w in K_k$ satisfying])
    $ E(u,a)=M(a), quad E(u,c)=M(c), $
    $ E(w,b)+d ≤ E(u,b). $
    #b([中间只需找到一个胜过 $u$ 的对手。],[One rival beating $u$ in the middle suffices.])
    #sec(b([条件 F　有限图上的近似回归],[Condition F. Approximate finite re-entry]))
    #b([存在 $n_j→infinity$，$epsilon_j≥0$ 且 $epsilon_j→0$。对每个 $j$，令 $n=n_j$，$epsilon=epsilon_j$。存在两个合法布局 $v,z$ 满足],[There are $n_j→infinity$ and $epsilon_j≥0$ with $epsilon_j→0$. For each $j$, write $n=n_j$ and $epsilon=epsilon_j$. Two legal layouts $v,z$ exist such that])
    $ F_n (v,t) ≤ M_n (t)+epsilon quad (t=a,c), $
    $ F_n (z,b)+d ≤ F_n (v,b)+epsilon. $
    #boxnote[
      #tag(b([定理 6],[Theorem 6])) #b([条件 C 与条件 F 等价。若 C 成立，对满足定理 1 假设的每个 $n$ 都可取],[Conditions C and F are equivalent. Given C, for every $n$ as in Theorem 1 one may take])
      $ epsilon = 2 B_n, quad B_n = (2+k(4r+5))/n. $
    ]
    #b([即使 $epsilon$ 下降得很快，也不能由此推出有限图在 $a,c$ 处恰好最优。如果一系列严格反超的损失本身趋于零，条件 F 也未必成立。],[A small positive tolerance does not imply exact optimality on finite graphs. Conversely, strict reversals with a shrinking loss need not meet condition F.])
  ]
  pagebreak()
  [
    #top(b([7　回归等价定理的证明],[7  Proof of the re-entry equivalence]))
    #sec(b([从连续模型到有限图],[From the continuum to finite paths]))
    #b([按引理 4 把 $u,w$ 分别放回网格，得到 $v,z$，不随概率改变选择。由第 5 节的估计，任取有限对手 $y$ 和概率 $t$，有],[Apply Lemma 4 to $u,w$ to obtain $v,z$ independently of probability. Section 5 and Lemma 3 give, for any finite rival $y$ and any probability $t$,])
    $ F_n (v,t)-F_n (y,t) ≤ E(u,t)-E(overline(y),t)+B_n. $
    #b([在 $a,c$ 处，右侧的两项连续成本之差不超过零，因此 $v$ 的最优性误差至多 $B_n$。在 $b$ 处将上述比较改用于 $w,z$，以 $v$ 为对手。由端点移动界，],[At $a,c$ the continuum difference is nonpositive. Therefore $v$ is within $B_n$ of the minimum. At $b$ use the comparison for $w,z$ against $v$. The motion estimate gives])
    $ F_n (z,b)-F_n (v,b) ≤ E(w,b)-E(overline(v),b)+B_n $
    $ ≤ -d+2k b(2r+2)/n+B_n ≤ -d+2B_n. $
    #b([取固定的 $r$，则 $2B_n→0$，故条件 F 成立。],[Fix $r$. Since $2B_n→0$, this proves F.])
    #sec(b([从有限图到连续模型],[From finite paths to the continuum]))
    #b([假设 F 成立。先从归一化的 $v_j$ 中抽取收敛子列，再沿该子列从归一化的 $z_j$ 中抽取收敛子列，极限分别记作 $u,w$。定理 5 同时应用于 $a,c$，可知 $u$ 在两处均全局最优。],[Suppose F holds. Extract a converging subsequence of normalized $v_j$, then a further subsequence along which normalized $z_j$ also converge. Call the limits $u,w$. Apply Theorem 5 at both $a$ and $c$. The same $u$ minimizes at both.])
    #b([引理 3 和联合连续性使中间两个成本分别收敛到对应的连续成本。将中间不等式取极限，得到 $E(w,b)+d≤E(u,b)$。这就证明了 C。],[Lemma 3 and joint continuity give convergence of both middle costs. Passing to the limit in their inequality yields $E(w,b)+d≤E(u,b)$, proving C.])
    #boxnote[#b([后一方向同样适用于三个概率分别收敛到 $a,b,c$ 的序列。保留固定的 $d>0$ 是得到严格损失的关键。],[The reverse implication also works for probability triples converging to $a,b,c$. The fixed $d>0$ preserves a strict loss.])]
  ]
  pagebreak()
  [
    #top(b([8　两条与三条捷径的区别],[8  Two shortcuts versus three]))
    #tag(b([推论 7],[Corollary 7.])) #b([当 $k=2$ 时，条件 C 和 F 都不成立。],[For $k=2$, neither condition C nor F can hold.])
    #b([比较任意 $u,w$。两条捷径都关闭时的成本相同。只开通一条的两个状态的成本差之和记为 $s$，全部开通的成本差记为 $t$。于是],[Compare any $u,w$. The all-closed state cancels. Let $s$ be the sum of the two singleton cost differences and $t$ the difference with both shortcuts open. Then])
    $ E(u,p)-E(w,p)=p G(p), quad G(p)=(1-p)s+p t. $
    #b([若 $u$ 在 $a,c$ 最优，因两者都为正，$G(a),G(c)≤0$。线性插值得 $G(b)≤0$，与损失至少 $d>0$ 矛盾。再用定理 6。三条捷径时，除以 $p$ 后差值可为二次式，上述插值推理不再适用。],[Optimality at positive $a,c$ gives $G(a),G(c)≤0$. Affine interpolation gives $G(b)≤0$, contradicting a loss of at least $d>0$. Apply Theorem 6. With three shortcuts the difference divided by $p$ can be quadratic, so the argument no longer applies.])
    #sec(b([推论 8　对手必须离开多远],[Corollary 8. Separation of rivals]))
    #b([由第 3 节的有限图位移界，条件 F 中的中间不等式要求],[By the finite motion bound, the middle inequality of F requires])
    $ d-epsilon ≤ b L(overline(v),overline(z)). $
    #b([考察第八篇的例子，取整数 $h≥2$，$n=8h+2$。],[In Paper VIII let $h≥2$ be integral and $n=8h+2$. Take])
    $ A={(h,5h),(h,7h+1),(3h,7h+1)}. $
    #b([B 只把第三条边的左端点从 $3h$ 改为 $3h+1$。故 $L=1/n$，对每个概率都有],[B moves just the last left endpoint from $3h$ to $3h+1$. Thus $L=1/n$ and for every probability])
    $ abs(F_n (A,p)-F_n (B,p)) ≤ p/n. $
    #boxnote[#b([这对布局可以交换名次，却无法单独见证固定的正损失。下一步要寻找端点总位移保持正下界、并能证明前后全局最优的布局。],[This pair can exchange rank but cannot by itself witness a fixed positive gap. A candidate pair must keep positive total separation. The outer wins still require a global comparison.])]
  ]
  pagebreak()
  [
    #top(b([9　核验与复算],[9  Verification and reproducibility]))
    #b([Lean 4.19.0 与 Mathlib v4.19.0 核验了下列结果。11 个模块给出 33 份公理依赖报告，只涉及标准公理。完整命令与依赖版本见项目说明。],[Lean 4.19.0 with Mathlib v4.19.0 checks the results below. Eleven modules produce 33 dependency reports using only standard axioms. The project README gives commands and pinned dependencies.])
    #tab((0.95fr,1.95fr),
      [#b([内容],[Claim])],[#b([Lean 声明],[Lean declarations])],
      [#b([最短路与缩放],[Distances and scale])],[graph, ordered_sum, defect],
      [#b([积分与位移],[Integral and motion])],[quadrature, finite_motion, continuum_motion],
      [#b([定理 1],[Theorem 1])],[distinct_grid, recovery, optimal_bounds],
      [#b([定理 5],[Theorem 5])],[near_bound, cluster, subsequence],
      [#b([定理 6],[Theorem 6])],[transfer, necessary, iff_limit],
      [#b([推论 7–8],[Corollaries 7–8])],[no_two_limit, separated, one_step, collapsing])
    #sec(b([独立整数复算],[Independent integer audit]))
    #b([另用 0–1 广度优先搜索与精确分数计算 55,485 组布局和概率。对单位网格的一个方格，经过两端的路线费用为四个斜率分量是 $±1$、截距为整数的仿射函数。若两点在同一段，还要比较直达距离。],[A separate 0–1 breadth-first search and rational audit checks 55,485 layout–probability pairs. On a pair of unit cells the four routes via endpoints are affine with slopes $±1$ and integer intercepts. On the same cell include direct travel.])
    #b([在局部坐标中，切换线形如 $x,y,x±y$ 等于半整数。方格四等分后沿每个小方格的两条对角线切分，得到 16 个三角形。每个三角形上按顶点均值积分。复算用于检查图 1 和误差界，不参与 Lean 证明。],[Switches occur where $x,y$ or $x±y$ is a multiple of $1/2$. Quarter the square and draw both diagonals of each part. Integrate on the 16 triangles by vertex means. This checks Fig. 1 and the error bounds independently of Lean.])
    #small[
      #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/de20b2c1e0e86a3ac065b4523b066a66ec692649/ladder")[Z. Zhang (2026). Pairwise reversals and global obstructions in an infinite family of three-shortcut paths. Paper VIII, working manuscript. ↗]

      #b([作者发起并指导本项目。ChatGPT 协助推导、证明、形式化、计算、制图及双语写作。本文未经过同行评审，不主张优先权。],[The author initiated and directed this project. ChatGPT assisted with derivations, proofs, formalization, computing, figures and bilingual drafting. This working paper has not been peer reviewed. No priority claim is made.])
    ]
  ]

}
