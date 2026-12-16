#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([三条随机捷径的最优布局何时无法回归？],[When can an optimal three-shortcut layout return?])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
  
    #b([路径图上的随机捷径  /  第二十篇],[STOCHASTIC SHORTCUTS ON A PATH  /  XX])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.17]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
  
    #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(14pt,14pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(18.5pt,14.9pt),justify:true,spacing:0.81em)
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

    #b([在路径上预设三条捷径，每条以相同概率独立开通。我们研究一个布局在中间概率落败后，能否重新达到全局最优。对连续模型，若它在 $I=[0.24,0.26]$ 内某处最优，则它在整个 $(0,1]$ 上的其他概率处都严格落败。本文还给出偏离最优值的二次下界。],[Three shortcuts are placed in advance on a path. Each opens independently with the same probability. Can a layout lose global optimality and recover it later? In the continuum, any optimizer at a point of $I=[0.24,0.26]$ loses strictly at every other probability in $(0,1]$. We give a quadratic lower bound on its excess cost.])
    #boxnote[#b([有限路径上，若两次最优中至少一次在 $I$ 内，则回归窗口宽度至多为 $O(n^(-1/2))$，归一化损失至多为 $O(n^(-3/2))$。中间严格落败时，窗口宽度还有 $Omega(n^(-5/2))$ 的下界。],[On finite paths with at least one of the two wins in $I$, the return window has width $O(n^(-1/2))$ and normalized loss $O(n^(-3/2))$. A genuine return also requires width $Omega(n^(-5/2))$.])]
    #v(8pt)
    #image("arch.svg",width:100%)
    #small[#b([图 1　18 点例子（第四篇）。曲线是两布局的成本差除以开通概率，再乘 $18^3$。正值区间中 B 胜出。两侧 A 回归的例子位于本文所限定的概率范围之外。],[Figure 1. In the 18-vertex example of Paper IV, the curve is the cost of A minus that of B, divided by probability and scaled by $18^3$. B wins above zero. This return of A lies outside our band condition.])]

    #b([是否有无穷多个规模发生精确回归，仍是待解问题。],[The existence of exact returns for infinitely many path sizes remains open.])

    #sec(b([为什么要区分两种回归？],[Why distinguish two kinds of return?]))

    #b([两条成本曲线可以相交两次，但仍有第三个布局始终更好。本文研究全局回归，两次最优都必须与所有合法布局比较，允许并列。],[Two cost curves may cross twice while a third layout beats both throughout. We study global returns. Both wins require comparison against every legal layout, with ties allowed.])

    #pagebreak()
    #top(b([1　两个模型与概率的作用],[1　Two models and the role of probability]))

    #b([在单位区间上，布局 $w$ 是三个带编号的端点对 $(u_i,v_i)$，其中 $0≤u_i≤v_i≤1$。允许退化、重复和端点重合。捷径双向，开通后的长度为零。记 $E_p (w)$ 为两个独立均匀点间的期望最短距离。],[On the unit interval a layout $w$ consists of three labelled pairs $(u_i,v_i)$ with $0≤u_i≤v_i≤1$. Coincidences, repeated chords and degeneracies are allowed. Open shortcuts are bidirectional and free. Write $E_p (w)$ for expected shortest distance between two independent uniform points.])

    #b([有限模型在 $n$ 个顶点的路径上放置三条不同的非路径边。所有边长为一。记归一化成本为],[The finite model places three distinct non-path edges on a path of $n$ vertices. All edges have unit length. Use the normalization])
    $ V_p (v)= n^(-3) sum_(i,j=0)^(n-1) bb(E)_p [d_v (i,j)]. $

    #b([两个模型中，布局都预先固定，各捷径独立地以概率 $p$ 开通。得知开通状态后选择最短路线。成本越小越好。],[In both models the layout is fixed before independent openings of probability $p$. Routes are chosen after the open set is revealed. Lower cost is better.])
    #sec(b([定理 1　跨概率的最优性损失],[Theorem 1. Loss at a different probability]))

    #b([设 $w$ 在 $p in I$ 最优，$u$ 在 $0<r≤1$ 最优。则],[Let $w$ minimize at $p in I$ and $u$ minimize at $0<r≤1$. Then])
    #boxnote[$ E_r (w)-E_r (u) ≥ r (r-p)^2 / 400. $]

    #b([如果 $r in I$，还有上界 $7r(r-p)^2$，因此二次阶是精确的。第十九篇证明了两个概率同属 $I$ 时不会共用最优解。这里的下界允许另一个概率在整个正概率范围内变化。],[If $r in I$ the excess is also at most $7r(r-p)^2$, so the quadratic order is sharp. Paper XIX excluded common optimizers when both probabilities belong to $I$. The lower bound here allows the second probability to range over the entire positive domain.])
    #small[#b([在 $r=0$ 时所有布局并列，所以必须排除这个端点。],[At $r=0$ all layouts tie, which explains the open endpoint.])]

    #sec(b([与相关工作的联系],[Relation to previous work]))

    #b([Nishikawa 等研究了小世界网络中以单个中心连接捷径的效率。Meyerson 与 Tagiku 研究了添加固定长度捷径以减小平均距离的近似算法。本文固定三条捷径，考察同一组端点在开通概率变化时能否再次最优。],[Nishikawa et al. studied the efficiency of a single center for shortcuts in small-world networks. Meyerson and Tagiku gave approximation algorithms for adding fixed-length shortcuts to reduce average distance. We fix the number of shortcuts at three and ask when the same endpoints can win again as availability changes.])

    #pagebreak()
    #top(b([2　有限路径上回归的必要条件],[2　Necessary conditions for finite returns]))

    #b([设 $n≥5$，$0<alpha<beta<gamma≤1$。布局 $v$ 在 $alpha$ 和 $gamma$ 都全局最优。令 $h=gamma-alpha$。只要求 $alpha,gamma$ 中至少一个在 $I$ 内。],[Take $n≥5$ and $0<alpha<beta<gamma≤1$. Suppose $v$ is globally optimal at $alpha$ and $gamma$. Put $h=gamma-alpha$. We require at least one of $alpha,gamma$ to belong to $I$.])
    #sec(b([定理 2　宽度和损失],[Theorem 2. Width and loss]))
    $ n h^2≤35000000, quad n≥60000000 ==> n h^2≤1942800. $

    #b([若某个合法布局 $w$ 在 $beta$ 严格胜出，记 $D=V_beta (v)-V_beta (w)>0$，$K=1.8 dot 10^9$。则],[If any legal layout $w$ strictly beats $v$ at $beta$, write $D=V_beta (v)-V_beta (w)>0$ and $K=1.8 dot 10^9$. Then])
    #boxnote[$ K n^(5/2) h ≥ 1, quad D sqrt(n) ≤ K beta (beta-alpha)(gamma-beta), $
      $ D n^(3/2) ≤ 1.575 dot 10^16. $]

    #b([这里可令 $w$ 是中间概率的最优解。常数很大，不能用来预测小路径上的切换位置。该定理约束无穷序列可能出现的尺度。],[One may choose an optimizer at the middle probability as $w$. The constants are large and give poor predictions of switches on small paths. The significance is the restriction on possible asymptotic scales.])
    #sec(b([定理 3　从区间外逼近],[Theorem 3. Approach from outside]))

    #b([令 $n_j$ 趋于无穷。若同一个 $n_j$ 点布局分别在 $q_j,r_j in (0,1]$ 最优，且 $q_j$ 趋于 $p in I$，则 $r_j$ 也趋于 $p$。每个 $j$ 可取不同布局，$q_j$ 也可始终在区间外。],[Suppose $n_j$ tends to infinity. For each $j$ let a single layout on that path minimize at $q_j,r_j in (0,1]$. If $q_j$ converges to $p in I$, then $r_j$ also converges to $p$. The layout may vary with $j$ and $q_j$ may stay outside the band.])
    #small[#b([仅中间落败的概率在 $I$ 内时，定理 2 的假设未必满足。],[The middle loss alone lying in $I$ does not suffice for Theorem 2.])]

    #sec(b([直接推论],[An immediate consequence]))

    #b([例如，取 $q=1/4$、$r=3/4$。若 $n≥60000000$，则 $n(r-q)^2≥15000000>1942800$，故这两个概率不可能有共同最优布局。这个排除不要求知道中间任何一个概率处的最优解。],[For example, choose $q=1/4$ and $r=3/4$. When $n≥60000000$, we have $n(r-q)^2≥15000000>1942800$, ruling out a shared optimizer. No information about any intermediate optimizer is needed.])

    #pagebreak()
    #top(b([3　从近似最优布局到四站布局],[3　From near-optimality to four sites]))

    #b([若 $E_p (w)≤E_p (v)+p epsilon$ 对每个合法 $v$ 成立，称 $w$ 在 $p$ 处的误差不超过 $epsilon$。比例因子 $p$ 消除了全关闭状态。在 $p>0$ 时这种误差非负。],[Say $w$ has error at most $epsilon$ at $p$ if $E_p (w)≤E_p (v)+p epsilon$ for every admissible $v$. Scaling by $p$ accounts for cancellation of the all-closed state. Such an error is nonnegative for $p>0$.])

    #b([令 $z=(a,b,c,d)$，$W(z)=((a,c),(a,d),(b,d))$。定义 $z_0=10^(-6)(174771,281289,681191,832689)$，以及区域],[Put $z=(a,b,c,d)$, $W(z)=((a,c),(a,d),(b,d))$ and $z_0=10^(-6)(174771,281289,681191,832689)$. Use the region])
    $ R={z : norm(z-z_0)_infinity ≤0.01525, quad b-a+0.014≤d-c}. $
    #sec(b([引理 4　定量合并],[Lemma 4. Quantitative merger]))

    #b([若 $p in I$ 且 $epsilon≤2 times 10^(-7)$，则可重新编号及反射，使 $w=((a,c),(x,y),(b,d))$，$z in R$，并且],[If $p in I$ and $epsilon≤2 times 10^(-7)$, a relabelling and possible reflection give $w=((a,c),(x,y),(b,d))$ with $z in R$ and])
    $ abs(x-a)+abs(y-d)≤200 epsilon. $

    #b([因此对每个 $0≤t≤1$，替换为 $W(z)$ 后成本改变至多 $200t epsilon$。这是第九篇移动估计的直接应用。],[For every $0≤t≤1$, replacing the original layout by $W(z)$ thus changes cost by at most $200t epsilon$, by the motion estimate of Paper IX.])
    #sec(b([证明第一步　端点次序],[Proof, step 1. Ordering]))

    #b([因为 $epsilon≤(1-p)^2/20000$，第十七篇的 `shared17` 保证三个左端点都严格位于三个右端点之前。将六个端点排序为 $q_1≤dots≤q_6$。按左端点依次命名 A、B、C，必要时反射，令 $q_3-q_1≤q_6-q_4$。允许任意打破平局。],[Since $epsilon≤(1-p)^2/20000$, `shared17` from Paper XVII places all three left ends strictly before all three right ends. Sort the six ends as $q_1≤dots≤q_6$, naming chords A, B, C by their left ends. Reflect if needed so $q_3-q_1≤q_6-q_4$. Break ties arbitrarily.])

    #sec(b([证明思路],[How the argument works]))

    #b([先证明几乎最优的布局只有两个端点可能稍微错开。再把它们合并，得到只需四个站点描述的布局。最后把第二个站点分别向两边推，证明两次试探带来的成本下降之和有正的二次下界。],[First we show that a nearly optimal layout can have only two small splits. Merging them leaves a layout described by four sites. Moving its second site in opposite directions then gives a positive quadratic lower bound on the total improvement from the two trials.])

    #pagebreak()
    #top(b([4　带误差的全局定位],[4　Global localization with an error budget]))

    #b([将恰有一条、两条和三条捷径开通时的连续成本分别按状态求和，得到 $S,T,U$。概率部分写成],[Sum the continuum costs of the states with exactly one, two and three shortcuts open to obtain $S,T,U$, respectively. Write])
    $ B(x,y)=(1-x)(1-y)S+((x+y)/2-x y)T+x y U. $
    $ E_p =(1-p)^3/3+p B(p,p). $

    #b([对于区间 $[l,r]$，令 $p=l+t(r-l)$。则 $B(p,p)$ 是 $B(l,l),B(l,r),B(r,r)$ 的加权平均，权重依次为 $(1-t)^2,2t(1-t),t^2$。],[On $[l,r]$ put $p=l+t(r-l)$. Then $B(p,p)$ averages the controls $B(l,l),B(l,r),B(r,r)$ with weights $(1-t)^2,2t(1-t),t^2$.])
    #sec(b([证明第二步　给证书留出误差],[Proof, step 2. Allowing for error]))

    #b([在 $0.25$ 处分段。沿用第十九篇第 3 至 5 节的 30 份整数恒等式与每半段的同一参照布局。设],[Split at $0.25$. Use the thirty integer identities and the common trial on each half from Sections 3–5 of Paper XIX. Set])
    $ K_0 &=10^(-6)(174771,174771,281289,681191,832689,832689), \
       H &= norm(q-K_0)_2^2, quad G=q_2-q_1+q_6-q_5. $

    #b([按 $192 times 10^12$ 放大后，三个控制值上高于参照的差都至少为 $m-1.35 times 10^9$。CAB、CBA 两种右端次序取 $m=10^10$。其余四种取 $m=10^12(6H+G/4)$。对误差条件应用加权平均得],[After scaling by $192 times 10^12$, the excess over the trial is at least $m-1.35 times 10^9$ at all three controls. For right orders CAB and CBA take $m=10^10$. For the other four take $m=10^12(6H+G/4)$. Averaging and using the error budget gives])
    $ m≤1.35 times 10^9+192 times 10^12 epsilon ≤ 1.395 times 10^9. $

    #b([由此排除前两种次序。余下次序均能写成引理 4 的形式，其中 $b=q_3,c=q_4$，$G=abs(x-a)+abs(y-d)$。故 $sqrt(H)≤0.01525$，$G≤0.0056$。由柯西不等式，左右跨度差偏离中心不超过 $2 sqrt(H)$，得 $z in R$。],[This excludes the first two orders. The rest have the form of Lemma 4 with $b=q_3,c=q_4$ and $G=abs(x-a)+abs(y-d)$. Thus $sqrt(H)≤0.01525$ and $G≤0.0056$. The difference of spans shifts by at most $2 sqrt(H)$ by Cauchy–Schwarz, giving $z in R$.])

    #pagebreak()
    #top(b([5　合并与反向移动],[5　Merging and opposite displacements]))

    #b([令 $s=abs(x-a)$，$t=abs(y-d)$。沿用第十九篇的调整向量。下表各行都除以 1000，以得到左向量 $v$ 和右向量 $w'$。],[Set $s=abs(x-a)$ and $t=abs(y-d)$. Use the adjustment vectors of Paper XIX. Divide each row by 1000 to obtain the left vector $v$ and the right vector $w'$.])
    #tab((1.5fr,1fr,1fr,1fr,1fr),[#b([条件],[Condition])],[$a$],[$b$],[$c$],[$d$],
     [$x≥a$],[517],[−256],[−33],[−21],
     [$x<a$],[−576],[159],[−96],[−22],
     [$y≤d$],[6],[23],[47],[−456],
     [$y>d$],[26],[136],[45],[518])

    #b([记 $z'=z+s v+t w'$。在放宽后的区域 $R$ 上重新检验第十九篇第 7、8 节中的八个多项式不等式。各因子关于概率至多二次，故只需检验 $I$ 上的三个控制值。],[Write $z'=z+s v+t w'$. Recheck the eight polynomial inequalities of Sections 7–8 of Paper XIX on the larger region $R$. Each factor has degree at most two in probability, so the three controls over $I$ suffice.])

    #b([在 $(z_0,0,0)$ 展开空间二次式，以 $0.01525$ 及 $0.0056$ 为半径。对一次项取有符号界，舍去非负平方，剩余乘积用半径乘积取界。八个因子都至少为 $1/200$。故],[Expand each spatial quadratic at $(z_0,0,0)$ with radii $0.01525$ and $0.0056$. Use signed linear bounds, drop nonnegative squares and bound remaining products by products of radii. All eight factors are at least $1/200$. Hence])
    $ E_p (w) ≥ E_p (W(z'))+p (s+t)/200. $

    #b([与近似最优性比较即得引理 4。接下来令 $h=r-p$，在同一四站布局上分别向两个方向移动第二个站点。],[Comparison with near-optimality proves Lemma 4. Next put $h=r-p$. At the same four-site layout, move the second site in opposite directions.])
    #image("move.svg",width:93%)
    #small[#b([图 2　示意图取 $h>0$，位移作了放大。灰点是原位置。],[Figure 2. Schematic for $h>0$ with displacements enlarged. Grey marks the initial location.])]

    #pagebreak()
    #top(b([6　同一布局在两处的误差],[6　Two errors for one layout]))

    #b([令 $Q_p (z)=(E_p (W(z))-1/3)/p$。具体地，在第 4 节的 $B(p,p)$ 中用 $S-1,T-1,U-1/3$ 代替 $S,T,U$。当 $b-a≤min(c-b,d-c)$ 时，第十九篇第 6 节给出相应的多项式。],[Let $Q_p (z)=(E_p (W(z))-1/3)/p$. Equivalently replace $S,T,U$ by $S-1,T-1,U-1/3$ in $B(p,p)$ of Section 4. For $b-a≤min(c-b,d-c)$ the polynomial is given in Section 6 of Paper XIX.])
    #small[#b([为方便复算，令 $l=y-x$，$u=b-a$，记],[For reproduction set $l=y-x$, $u=b-a$ and write])
    $ P(x,y)&=l(x+y-1)^2/2-l(1-l)/2-l^3/12, \
        12J &=12a(2-c-d)+3c^2+6c d-9d^2+(12+3u)(d-c)+9u^2-6u, \
        S-1 &=P(a,c)+P(a,d)+P(b,d), \
        T-1 &=2P(a,c)+2P(c,d)+u J+P(a,b)+P(b,d), \
        U-1/3 &=P(a,b)+P(b,c)+P(c,d). $]

    #b([仅将 $b$ 改为 $b±h/64$ 得 $z_±$。因 $z in R$ 且 $abs(h)≤0.76$，两组点仍有序，且满足上述条件。直接展开得],[Form $z_±$ by changing only $b$ to $b±h/64$. Since $z in R$ and $abs(h)≤0.76$, both trials remain ordered and satisfy the condition above. Expansion gives])
    $ Q_p (z)-Q_p (z_-)+Q_r (z)-Q_r (z_+) \
       = h^2 sum_(i=0)^3 binom(3,i) r^i (1-r)^(3-i) A_i (z,p). $

    #b([约去公因式 $h^2$ 后，若幂系数是 $c_j$，则 $A_i=sum_(j=0)^i binom(i,j)c_j /binom(3,j)$。恒等式在 $h=0$ 也成立。在 $(z_0,1/4)$ 展开各 $A_i$，从常数项减去其余各项的绝对值上界，坐标半径取 $0.01525$，概率半径取 $0.01$。向下舍入得],[If $c_j$ are the power coefficients in $r$ after cancelling the factor $h^2$, then $A_i=sum_(j=0)^i binom(i,j)c_j /binom(3,j)$. The identity also holds at $h=0$. Expand at $(z_0,1/4)$ and subtract bounds on the absolute nonconstant terms from each constant. With spatial radii $0.01525$ and probability radius $0.01$, the lower bounds rounded down are])
    #tab((1fr,1fr,1fr,1fr),[$A_0$],[$A_1$],[$A_2$],[$A_3$],[0.004330],[0.004053],[0.003663],[0.002954])

    #b([每项都超过 $1/400$。若原布局在 $p,r$ 的误差为 $epsilon,delta$，且引理 4 适用，合并后误差至多为 $201epsilon,delta+200epsilon$。分别与两个试探布局比较即得],[All exceed $1/400$. If the original errors at $p,r$ are $epsilon,delta$ and Lemma 4 applies, the merged errors are at most $201epsilon,delta+200epsilon$. Compare with the two trials to get])
    #boxnote[$ (r-p)^2/400 ≤ 401 epsilon+delta. $]

    #b([取 $epsilon=0$，令 $delta$ 为在 $r$ 处的成本损失除以 $r$，得定理 1 的下界。],[Set $epsilon=0$ and take $delta$ equal to excess cost at $r$ divided by $r$ for the lower bound in Theorem 1.])

    #pagebreak()
    #top(b([7　上界与极限],[7　The upper bound and limits]))

    #b([固定两布局 $w,u$。令 $X,Y,Z$ 依次为两者 $S,T,U$ 的差，$L$ 为对应六个端点的位移绝对值之和。对 $t>0$，令],[Fix layouts $w,u$. Write $X,Y,Z$ for their differences in $S,T,U$ and $L$ for the sum of the six absolute endpoint displacements. For $t>0$ put])
    $ F(t)=(E_t (w)-E_t (u))/t=(1-t)^2 X+t(1-t)Y+t^2 Z. $

    #b([在任意开通状态下，沿旧路径依次走到移动后的捷径，再回到旧路径。每个开通的端点最多贡献一次位移。交换两布局即知],[In each state follow an old route, detouring to each displaced shortcut and back. A shortest simple route uses any shortcut at most once. Interchanging the layouts gives])
    $ abs(X)≤L, quad abs(Y)≤2L, quad abs(Z)≤L. $

    #b([故 $F'(t)=(1-t)(Y-2X)+t(2Z-Y)$ 的绝对值至多为 $4L$。若两概率都在 $I$ 中，第十九篇定理 1、2 允许用标准布局代替两个最优解，且这种替换在所有概率处保留成本。计入重复端点后],[Thus $F'(t)=(1-t)(Y-2X)+t(2Z-Y)$ has magnitude at most $4L$. When both probabilities belong to $I$, Theorems 1–2 of Paper XIX allow canonical representatives for the two optimizers, preserving costs at every probability. Counting repeated sites gives])
    $ L≤(2 dot 0.20+0.47+0.49+2 dot 0.165)abs(r-p)≤7/4 abs(r-p). $

    #b([结合 $F(p)≤0≤F(r)$ 即得定理 1 的上界。],[Since $F(p)≤0≤F(r)$ this proves the upper bound of Theorem 1.])
    #sec(b([定理 3 的证明],[Proof of Theorem 3]))

    #b([任意两布局都有 $L≤6$。将有限路径的顶点 $i$ 放在 $i/n$。由第十篇的网格估计（舍入参数取 2），有限最优布局在连续模型的误差至多为 $45/n$。从 $q$ 移至 $p$ 后误差至多为 $e=45/n+24abs(q-p)$。],[Always $L≤6$. Place vertex $i$ at $i/n$. By the grid bound of Paper X (with rounding parameter 2), a finite optimizer has continuum error at most $45/n$. Moving from $q$ to $p$ increases this bound to $e=45/n+24abs(q-p)$.])
    #boxnote[#b([若 $e≤2 dot 10^(-7)$，第 6 节给出 $(r-p)^2≤400(401e+45/n)$。否则用 $abs(r-p)≤0.76$。两种情况均有 $(r-p)^2≤3000000e$。令 $n$ 趋于无穷、$q$ 趋于 $p$ 即可。],[For $e≤2 dot 10^(-7)$, Section 6 gives $(r-p)^2≤400(401e+45/n)$. Otherwise use $abs(r-p)≤0.76$. Both imply $(r-p)^2≤3000000e$. Now let $n$ tend to infinity and $q$ tend to $p$.])]

    #pagebreak()
    #top(b([8　从连续误差到有限窗口],[8　From continuum error to finite width]))

    #b([用 $hat(v)$ 表示有限布局的连续嵌入。对于恰有 $j$ 条捷径开通的固定状态，从网格平均改成区间积分引入的误差至多为 $1/n$。这是因为两端的平均移动各为 $1/(2n)$。将捷径长度由 $1/n$ 降至零最多再节省 $j/n$。于是连续成本减去有限成本属于],[Denote a finite layout embedded in the continuum by $hat(v)$. In a fixed state with $j$ open shortcuts, replacing the grid average by the integral costs at most $1/n$, since each of the two sampled points moves by $1/(2n)$ on average. Reducing the shortcut toll from $1/n$ to zero saves at most $j/n$ more. Thus continuum cost minus finite cost lies in])
    $ [-(j+1)/n, 1/n]. $

    #b([比较两个布局时，空状态抵消，其余状态的差值误差至多为 $(j+2)/n≤3j/n$。取期望得],[In a comparison the empty state cancels. Other states incur difference error at most $(j+2)/n≤3j/n$. Taking expectations gives])
    $ abs(E_p (hat(v))-E_p (hat(w))-(V_p (v)-V_p (w)))≤9p/n. $
    #sec(b([在区间内舍入最优解],[Rounding an optimizer in the band]))

    #b([若 $p in I$，标准最优布局中相邻站点相距至少 $1/20$，且最后一个站点不超过 $0.9$。当 $n≥100$ 时，将站点舍入至最近网格点可得到三条不同的非路径边。每个端点移动至多 $1/(2n)$，故成本增加至多 $3p/n$。],[For $p in I$, successive sites of the canonical optimizer are at least $1/20$ apart and the last is at most $0.9$. For $n≥100$, rounding to nearest grid points gives three distinct non-path edges. Each endpoint moves by at most $1/(2n)$, so cost rises by at most $3p/n$.])
    #boxnote[#b([因此，若 $v$ 的有限成本距最小值至多 $p epsilon$，则 $hat(v)$ 的连续误差至多为 $12/n+epsilon$。],[Consequently if $v$ is within $p epsilon$ of the finite minimum, $hat(v)$ has continuum error at most $12/n+epsilon$.])]

    #b([令 $p$ 为区间内的那次最优概率，$r$ 为另一次。当 $n≥60000000$，有 $12/n≤2 dot 10^(-7)$。在 $r$ 处使用一般估计 $45/n$，第 6 节给出],[Take $p$ to be the win inside the band and $r$ the other win. For $n≥60000000$, we have $12/n≤2 dot 10^(-7)$. Use the general estimate $45/n$ at $r$. Section 6 yields])
    $ n h^2 ≤ 400(401 dot 12+45)=1942800. $

    #b([较小时直接用 $h≤0.76$ 得 $n h^2≤35000000$。],[For smaller paths $h≤0.76$ gives $n h^2≤35000000$.])

    #pagebreak()
    #top(b([9　二次曲线与整数约束],[9　The quadratic and its integer constraint]))

    #b([现在用有限模型中的状态成本差定义 $X,Y,Z$，从布局 $v$ 的成本中减去 $w$ 的成本。令 $M=Y-X-Z$。空状态仍抵消，故],[Now use finite state costs to define $X,Y,Z$, subtracting the costs of $w$ from those of $v$. Put $M=Y-X-Z$. The empty state still cancels, giving])
    $ F(t)=(V_t (v)-V_t (w))/t=X+(Y-2X)t-M t^2. $

    #b([假设定理 2 的严格落败条件成立。令 $s=beta-alpha$，$u=gamma-beta$。由二次插值],[Assume a strict middle loss as in Theorem 2. Set $s=beta-alpha$ and $u=gamma-beta$. Quadratic interpolation gives])
    $ 0<D/beta=F(beta)=u/h F(alpha)+s/h F(gamma)+M s u. $

    #b([因两端函数值均非正，必有 $M>0$。先舍去两项，再分别舍去一项，得到],[Both endpoint values are nonpositive, so $M>0$. Dropping both weighted terms and then one at a time gives])
    #boxnote[$ D≤beta M s u, quad F(alpha)≥-M s h, quad F(gamma)≥-M u h. $]

    #b([这说明中间胜出的布局在两端都很接近最优。还需要控制两根之间的间隔。令 $Delta=Y^2-4X Z$，则],[Thus the middle winner must be close to optimal at both ends. To control the separation of the roots let $Delta=Y^2-4X Z$. Then])
    $ Delta = (F'(t))^2+4M F(t). $

    #b([代入 $beta$ 得 $Delta>0$。由严格落败和凹性，$F'(alpha)>0>F'(gamma)$。这两个斜率绝对值之和为 $2M h$。取绝对值较小的一端代入恒等式，得 $Delta≤M^2 h^2$。],[Evaluation at $beta$ gives $Delta>0$. The strict middle loss and concavity imply $F'(alpha)>0>F'(gamma)$. Their absolute values sum to $2M h$. Substitution at the end with smaller absolute slope gives $Delta≤M^2 h^2$.])
    #sec(b([离散性带来的下界],[What discreteness adds]))

    #b([每个固定状态的有序距离总和都是整数，所以 $n^3 X,n^3 Y,n^3 Z$ 也是整数。因而 $n^6 Delta$ 为正整数，给出],[Each fixed state has an integer sum of ordered distances. Thus $n^3 X,n^3 Y,n^3 Z$ are integers and $n^6 Delta$ is a positive integer. We obtain])
    $ 1 ≤ n^6 Delta ≤ n^6 M^2 h^2. $

    #pagebreak()
    #top(b([10　近似最优解的曲率控制],[10　Curvature near an optimizer]))

    #b([在连续模型中也用 $M_c (w,u)=Y-X-Z$ 表示同一系数组合。由第 7 节，$abs(M_c)≤4L≤24$。由第 8 节的分状态误差界，有限曲率满足],[Write $M_c (w,u)=Y-X-Z$ for the analogous continuum coefficient. Section 7 gives $abs(M_c)≤4L≤24$. By the statewise bounds of Section 8 the finite coefficient satisfies])
    $ M ≤ M_c (hat(v),hat(w)) + (3 dot 3+3 dot 4+5)/n ≤ 30. $
    #sec(b([引理 5　曲率随误差衰减],[Lemma 5. Decay with the error]))

    #b([取 $p in I$，令 $W(z_*)$ 为标准最优解。若 $w$ 在 $p$ 的误差至多为 $epsilon≤t^2$，$t≥0$，则],[Fix $p in I$ and its canonical optimizer $W(z_*)$. If $w$ has error at most $epsilon≤t^2$ at $p$ with $t≥0$, then])
    #boxnote[$ abs(M_c (w,W(z_*)))≤54000t. $]

    #b([当 $epsilon>2 dot 10^(-7)$ 时，右侧已超过 24。否则由引理 4 得误差至多 $201epsilon$ 的 $W(z)$。由第十九篇在 $1/4$ 处的坐标界及位移定理，$norm(z_*-z_0)_infinity≤0.006$。故中点 $m=(z+z_*)/2$ 位于该文半径为 $0.015$ 的原区域中。],[For $epsilon>2 dot 10^(-7)$ the right side already exceeds 24. Otherwise Lemma 4 gives $W(z)$ with error at most $201epsilon$. The enclosure at $1/4$ and the motion bounds in Paper XIX give $norm(z_*-z_0)_infinity≤0.006$. The midpoint $m=(z+z_*)/2$ therefore lies in that paper’s original region of radius $0.015$.])

    #b([在 $m$ 处应用第十九篇的中点不等式。由最优性，$Q_p (m)≥Q_p (z_*)$，所以],[Apply the midpoint inequality of Paper XIX at $m$. Since $Q_p (m)≥Q_p (z_*)$ by optimality,])
    $ norm(z-z_*)_2^2/16≤Q_p (z)+Q_p (z_*)-2Q_p (m)≤201epsilon. $

    #b([每个坐标相差至多 $60t$。故在任意正概率处，两标准布局的成本差除以概率后至多为 $360t$。加上合并误差 $200epsilon≤200t$，原布局与最优解的差满足 $abs(F)≤560t$。用下式即得结论。],[Each coordinate differs by at most $60t$. The absolute cost difference of the two four-site layouts divided by probability is at most $360t$. Add the merger cost $200epsilon≤200t$ to obtain $abs(F)≤560t$ for the original pair. Conclude using])
    $ M_c = 8(2F(1/2)-F(1/4)-F(3/4)). $

    #pagebreak()
    #top(b([11　窗口估计与已知例子],[11　Window bounds and examples]))

    #b([取 $p in {alpha,gamma} inter I$。由第 9 节，$w$ 在 $p$ 的成本至多比 $v$ 高 $p M h^2$。设 $n≥100$。由第 8 节及 $M≤30$，嵌入后两布局在 $p$ 的连续误差依次至多为],[Choose $p in {alpha,gamma} inter I$. By Section 9, the excess of $w$ over $v$ at $p$ is at most $p M h^2$. Suppose $n≥100$. By Section 8 and $M≤30$, the embedded layouts have respective continuum errors at $p$ bounded by])
    $ 12/n ≤ (4/sqrt(n))^2, quad 12/n+M h^2 ≤ (33000/sqrt(n))^2. $

    #b([分别对两布局与同一标准最优解使用引理 5。两式相减，标准解的贡献抵消。再由第 10 节的离散误差得],[Apply Lemma 5 to both layouts relative to the same canonical optimizer. Its contribution cancels on subtraction. Add the discretization error of Section 10 to get])
    $ M ≤ 54000 (4+33000)/sqrt(n)+26/n ≤ K/sqrt(n). $

    #b([当 $5≤n<100$ 时，$M≤30$ 已足够。代入第 9 节的两个不等式，得到 $K n^(5/2) h≥1$ 和 $D sqrt(n)≤K beta s u$。由 $s u≤h^2/4$ 及 $n h^2≤35000000$ 即得定理 2 的最后一个界。],[For $5≤n<100$ the bound $M≤30$ suffices. Substituting in Section 9 gives $K n^(5/2) h≥1$ and $D sqrt(n)≤K beta s u$. Use $s u≤h^2/4$ and $n h^2≤35000000$ for the last bound of Theorem 2.])
    #sec(b([检验整数约束],[Checking the integer constraint]))

    #b([取 $v=((a,c),(a,d),(b,d))$，把 $b$ 增加 1 得到 $w$。对所有开通状态运行广度优先搜索，得到下表。],[Take $v=((a,c),(a,d),(b,d))$ and increase $b$ by one to get $w$. Breadth-first search over the opening states gives the following values.])
    #tab((0.55fr,1.7fr,1.95fr,0.8fr,0.8fr),[$n$],[$(a,b,c,d)$],[$n^3 (X,Y,Z)$],[$n^3 M$],[$n^6 Delta$],
      [18],[(2, 6, 10, 15)],[(−48, 32, −4)],[84],[256],
      [26],[(3, 9, 15, 22)],[(−102, 68, −6)],[176],[2176],
      [40],[(5, 14, 23, 34)],[(−270, 114, −12)],[396],[36])
    #small[#b([这里只复核两个布局的差值。全局回归证明见第四、六、七篇。这些例子均在较高概率处发生，不能用来检验定理 2 的区间假设。],[This check compares only two layouts. Papers IV, VI and VII establish global returns. All three examples occur at higher probabilities, outside the band condition of Theorem 2.])]

    #pagebreak()
    #top(b([12　复现与文献],[12　Reproduction and references]))

    #b([Lean 4.19.0 与 Mathlib 4.19.0 核验了全部 311 个模块。其中新增 31 个，沿用第十九篇 280 个。443 条公理报告覆盖 403 个不同声明。],[Lean 4.19.0 and Mathlib 4.19.0 checked all 311 modules, including 31 new ones and 280 from Paper XIX. The 443 axiom reports cover 403 distinct declarations.])
    #tab((1.05fr,1.9fr),[#b([结论],[Result])],[Lean 4],
      [#b([合并与位移],[Merger and shift])],[`project20` · `robust20`],
      [#b([定理 1],[Theorem 1])],[`anchor_loss20` · `sharp_order20`],
      [#b([定理 2],[Theorem 2])],[`width20` · `window20`],
      [#b([定理 3],[Theorem 3])],[`off_band20` · `endpoint_limit20`])
    #small[#b([在仓库根目录或解压后的 PaperXX 目录中执行。首次安装需联网。],[Run from the repository root or the unpacked PaperXX directory. The first dependency installation needs network access.])]
    #block(width:100%,fill:rgb("#eef3f6"),inset:8pt)[#set text(size:10.7pt)
    ```sh
    cd stability
    lake exe cache get
    lake env python3 ../isolation/verify.py --jobs 4 --build-dir ../check
    python3 -B ../isolation/checks/audit20.py
    ```]
    #small[#b([最后一项独立复核第 6 节恒等式的 136 个非零单项式，并用有理多边形积分复查 54 种情况，另重算第 11 节数据。抽样检查只作交叉验证。],[The final command independently checks the 136 nonzero monomials in Section 6, tests 54 cases by rational polygon integration and recomputes Section 11. The samples serve as cross-checks.])]
    #sec(b([参考文献],[References]))
    #small[
    1. T. Nishikawa et al. #link("https://doi.org/10.1103/PhysRevE.66.046139")[Smallest small-world network. ↗] Physical Review E 66 (2002), 046139.
    2. A. Meyerson and B. Tagiku. #link("https://doi.org/10.1007/978-3-642-03685-9_21")[Minimizing average shortest path distances via shortcut edge addition. ↗] APPROX/RANDOM (2009), 272–285.
    3. Z. Zhang. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/cdc2ef46765f4509dbd9010234a7e46a5149bbba")[Stochastic shortcuts on a path, IV, VI–VII, IX–X, XV–XIX. ↗] Working manuscripts, proofs and program sources (2026).
    ]
    #v(4pt)
    #small[#b([Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、计算复核、制图和双语写作。本稿未经同行评审，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, computational checks, figures and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.])]
  ]
}
