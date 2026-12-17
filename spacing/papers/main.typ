#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三条随机捷径的间距代价修正与临界等号],[A fourth-order spacing law and its equality case for three stochastic shortcuts])
  set document(title:if zh {"三条随机捷径的间距代价修正与临界等号"} else {"A fourth-order spacing law and its equality case for three stochastic shortcuts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 17 日],[WORKING MANUSCRIPT   /   17 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(13.9pt,14pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(.92em,.67em),justify:true,spacing:.91em)
  show math.equation.where(block:true): set block(above:.88em,below:.88em)
  let sub(c,e)=block(above:13pt,below:6pt,inset:(top:6pt,bottom:4pt),sans(b(c,e),sz:13.5pt))
  let top(i,c,e) = block(above:0pt,below:14pt, [#sans(i,sz:17pt)#h(12pt)#sans(b(c,e),sz:17.4pt,color:deep)])
  let boxy(it)=block(width:100%,fill:rgb("#edf6f5"),stroke:(left:2.4pt+teal),inset:(x:12pt,y:10pt),above:12pt,below:12pt,it)
  let tab(n,..items) = block(width:100%,above:12pt,below:12pt,{
    set text(size:b(11.25pt,12pt))
    table(columns:n,inset:6pt,align:center+horizon,stroke:(x,y)=>(bottom:.45pt+linecol),fill:(x,y)=>if y==0 {rgb("#e1f0ee")},..items)
  })
  let note(body)=block(above:7pt,below:10pt,inset:(top:7pt),text(size:b(10.8pt,11.4pt),fill:teal,body))
  let ref(num,label)=link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-"+num+"-v1",text(fill:teal,label))
  [
  #sans(b([组合数学  /  随机图优化  ·  第 26 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION     ·     PAPER 26]),sz:10pt)
  #v(11pt)
  #block(width:100%,{set par(justify:false,leading:.36em); sans(title,sz:b(24pt,21.8pt),color:deep)})
  #v(4pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))

  #sub([摘要],[Abstract])
  #b([在单位区间放置三条捷径，每条独立地以概率 $p$ 开通，开通后通过它的代价为零。从六个端点中选四个，将最小相邻间距最大化，记结果为 $rho$。我们研究限制 $rho<=t V p$ 使最优平均距离增加了多少。],[Place three shortcuts on the unit interval, each independently open with probability $p$ and free to traverse when open. Among all choices of four of the six endpoints maximize the smallest adjacent gap, calling the result $rho$. How much does the cap $rho<=t V p$ increase the optimal mean distance?])
  #boxy([
    #b([对所有 $0<=t<=1$，代价增量一致满足],[Uniformly for $0<=t<=1$, the increase is])
    $ G(t)p^3-H(t)p^4+O(p^5), $
    $ G(t)= W/4 (1-t)^2, $
    $ H(t)=V^2 (1-t)(tau+(23-5tau)/28 (1+t)). $
  ])
  #b([其中 $tau=2-sqrt(2)$，$V=(11 sqrt(2)-12)/7$，$W=(148-103 sqrt(2))/7$。在 $t<1$ 时四次修正严格为负，解决了三次容差的等号问题。],[Here $tau=2-sqrt(2)$, $V=(11 sqrt(2)-12)/7$ and $W=(148-103 sqrt(2))/7$. The quartic correction is strictly negative for $t<1$, resolving equality in the cubic tolerance test.])
  #tab((.75fr,1.1fr,1.1fr,1.1fr),[$t$],[$G(t)$],[$-H(t)$],[$D(t)$],
    [0],[0.083429],[−0.336223],[0.285274],
    [0.25],[0.046929],[−0.286859],[0.242030],
    [0.50],[0.020857],[−0.214367],[0.180070],
    [0.75],[0.005214],[−0.118747],[0.099393],[1],[0],[0],[0])
  #note(b([表 1　$D$ 表示两条候选布局之间的四次系数差。所有结论均针对连续模型。],[Table 1. $D$ is the fourth-order difference between two trial layouts. The statements concern the continuum model.]))

  #pagebreak()
  #top([01],[问题与主结果],[Problem and main results])
  #b([沿区间步行的代价为长度。三条无向捷径有标号，允许重边及端点重合。给定布局 $u$，记两独立均匀点之间最短距离对点和开通状态的期望为 $E_(p)(u)$。记其全局最小值为 $m(p)$，加上约束 $rho<=r$ 后的最小值为 $M(p,r)$。两者均在紧集上达到。],[Walking costs length. The three undirected shortcuts are labelled, allowing parallel edges and coincident endpoints. For a layout $u$, let $E_(p)(u)$ be the shortest distance between two independent uniform points averaged over the points and open states. Write $m(p)$ for its minimum and $M(p,r)$ for its minimum under $rho<=r$. Both are attained on compact sets.])
  #boxy([
    #b([*定理 1*　若 $0<p<=10^(-16)$，$0<=t<=1$，则],[*Theorem 1*   If $0<p<=10^(-16)$ and $0<=t<=1$, then])
    $ |M(p,t V p)-m(p)-G(t)p^3+H(t)p^4| $
    $ <=501760064 p^5. $
  ])
  #b([这个概率范围是证明给出的充分条件。常数未作优化。写 $A=(1-tau)/2$，$B=(1+tau)/2$，$h=V p$，$r=t h$。考察公共左端点为 $A$ 的两种布局。右端点由 $B$ 加上下列位移得到。],[This probability range is sufficient for the proof. No optimization of constants is intended. Write $A=(1-tau)/2$, $B=(1+tau)/2$, $h=V p$ and $r=t h$. Consider two layouts with common left endpoint $A$ and right endpoints given by adding the following offsets to $B$.])
  $ S=(-(h+r)/2,-(h-r)/2,h), $
  $ L=(-h,(h-r)/2,(h+r)/2). $
  #b([*定理 2*　在定理 1 的范围内，若 $501760064p<V^2(1-t)$，则每个受限最优布局经可能的整体镜像及标号置换后，每条边的两端点相对 $L$ 的绝对偏差之和不超过 $358400p^2$。],[*Theorem 2*   Under Theorem 1, if $501760064p<V^2(1-t)$, every constrained optimizer can be reflected and relabelled so that for each edge the sum of the absolute endpoint errors from $L$ is at most $358400p^2$.])
  #b([当 $t=0$ 时，$L$ 重复较长边。当 $t=1$ 时，两组位移相同。],[At $t=0$, $L$ repeats the longer edge. At $t=1$ the two triples coincide.])

  #pagebreak()
  #top([02],[保留三次下界中的误差],[Slack in the cubic bound])
  #b([对第 $i$ 条边 $(l_i,r_i)$，置 $X_i=r_i-l_i-tau$，$Y_i=l_i+r_i-1$。令 $alpha=(2-tau)/4$，$beta=tau/2$，$m_1=tau-1/2$，$m_2=1-3tau/2$。对向量 $w$ 定义],[For edge $(l_i,r_i)$ put $X_i=r_i-l_i-tau$, $Y_i=l_i+r_i-1$. Set $alpha=(2-tau)/4$, $beta=tau/2$, $m_1=tau-1/2$, $m_2=1-3tau/2$. For a vector $w$ define])
  $ J(w)=sum_i w_i^2-h sum_(i<j) |w_i-w_j|+2h^2. $
  #b([每对边取 $x=|X_i-X_j|$，$y=|Y_i-Y_j|$，定义],[For each pair take $x=|X_i-X_j|$, $y=|Y_i-Y_j|$ and define])
  $ f_(i j)=(alpha V-m_1)x+(beta V-m_2)y-m_2 min(x,y), quad f=sum_(i<j) f_(i j). $
  #b([由第 XI、XXIV 篇，各 $f_(i j)>=0$。相对三条重合基准边 $(A,B)$ 的近似代价为 $-W p^3+G(t)p^3+R$，其中],[By Papers XI and XXIV each $f_(i j)>=0$. Relative to three copies of $(A,B)$ the approximate cost is $-W p^3+G(t)p^3+R$, where])
  $ R=p alpha J(X)+p beta J(Y)+p^2 f-G(t)p^3. $
  #b([受限最优布局满足 $0<=R<=8 dot 10^6 p^4$。由第 XXIV 篇的覆盖引理，有一对不同标号 $i,j$ 的左右端点间距均不超过 $r$，故 $x+y<=2r$。固定该对，置],[A constrained optimizer satisfies $0<=R<=8 dot 10^6 p^4$. The covering lemma of Paper XXIV supplies distinct labels $i,j$ whose left endpoints and right endpoints each differ by at most $r$, hence $x+y<=2r$. Fix that pair and set])
  $ J_0(w)=J(w)-(h-r)^2/2-(h-r)(r-|w_i-w_j|). $
  #boxy([
    #b([*加强的不等式*],[*Strengthened estimate*])
    $ R>=p/4 (J_0(X)+J_0(Y))+p^2/2 f. $
  ])
  #b([若 $x<=r$，由 $alpha>=beta$ 即得。若 $x>r$，则 $x-y>=2(x-r)$，且 $f_(i j)=(alpha V-m_1)(x-y)$。由 $(alpha-beta)V<=alpha V-m_1$，一半费用即可抵消负项。这里还用到 $alpha,beta>=1/4$ 及下一页证明的 $J_0>=0$。],[For $x<=r$ use $alpha>=beta$. For $x>r$, $x-y>=2(x-r)$ and $f_(i j)=(alpha V-m_1)(x-y)$. Since $(alpha-beta)V<=alpha V-m_1$, half the fee absorbs the negative term. We also use $alpha,beta>=1/4$ and $J_0>=0$, proved next.])
  #pagebreak()
  #top([03],[从配方到端点距离],[From squares to endpoints])
  #b([把 $w$ 排序为 $a<=b<=c$。此时 $J(w)=(a+h)^2+b^2+(c-h)^2$。至少有一个相邻间距不超过指定的 $|w_i-w_j|$。若 $b-a$ 满足这一条件，则],[Sort $w$ as $a<=b<=c$. Then $J(w)=(a+h)^2+b^2+(c-h)^2$. At least one adjacent gap is at most the specified $|w_i-w_j|$. If $b-a$ has that property,])
  $ J_0(w)>=(a+(h+r)/2)^2+(b+(h-r)/2)^2+(c-h)^2. $
  #b([若 $c-b$ 满足条件，则由反向取负得出到 $L$ 的平方距离下界。令 $d^2=4R/p$，$d>=0$。于是 $X$ 和 $Y$ 排序后都在某一组位移的逐坐标 $d$ 邻域内。两组位移的坐标和均为零，因此],[If $c-b$ qualifies, negating and reversing gives the squared distance to $L$ as a lower bound. Put $d^2=4R/p$ with $d>=0$. Each of the sorted vectors $X,Y$ lies within $d$ in each coordinate of one of the two triples. Both triples sum to zero, so])
  $ |sum_i X_i|<=3d, quad |sum_i Y_i|<=3d. $
  #b([上页的估计还给出 $d<=p/10000$ 和 $200f<=d$。由第 XII 篇，整体镜像后可使 $|l_i-l_0|<=50f$。镜像保持 $X$，并使 $Y$ 变号。由 $2(l_i-A)=Y_i-X_i$ 和上述求和界，],[The preceding estimates also give $d<=p/10000$ and $200f<=d$. By Paper XII, after a possible reflection $|l_i-l_0|<=50f$. Reflection preserves $X$ and negates $Y$. From $2(l_i-A)=Y_i-X_i$ and the sum bounds we obtain])
  $ |l_i-A|<=d+100f. $
  #b([以 $X$ 的排序选定候选布局 $v$。令其对应位移为 $w_i$。由于 $r_i-B=X_i+l_i-A$，每条边满足],[Choose the trial $v$ by sorting $X$ and denote the corresponding offset by $w_i$. Since $r_i-B=X_i+l_i-A$, each edge satisfies])
  $ |l_i-A|+|r_i-B-w_i|<=3d+200f<=4d. $
  #note(b([无约束情形取 $r=h$。此时 $J_0=J$，可任取不同的两个标号，前述证明完全适用。],[In the unrestricted case put $r=h$. Then $J_0=J$ and any two distinct labels work in the argument.]))

  #pagebreak()
  #top([04],[从距离估计到五次误差],[A fifth-order error bound])
  #b([设 $u$ 为受限最优布局，$v$ 为上页找到的候选布局。两种候选均可行，三条右端点中有一对相距 $r$。直接代入得 $R(v)=0$。两布局每条边到基准边的端点偏差之和都不超过 $4p$。],[Let $u$ be a constrained optimizer and $v$ the trial identified above. Both trials are feasible as two of the right endpoints are $r$ apart. Substitution gives $R(v)=0$. Each edge in either layout is within total endpoint error $4p$ of the reference edge.])
  #b([第 XII 篇的余项变化估计表明，如果每条边的两个端点总共移动至多 $eta$，那么真实代价差与近似代价差相差至多 $5600p^3 eta$。取 $eta=4d$，得],[The remainder estimate from Paper XII bounds the change of the approximation error by $5600p^3 eta$ when each edge moves by at most $eta$ in total endpoint distance. Taking $eta=4d$ gives])
  $ 0<=E_(p)(v)-E_(p)(u)<=22400p^3 d-p d^2/4. $
  #boxy([
    $ 22400p^3 d-p d^2/4=501760000p^5-p/4(d-44800p^2)^2. $
  ])
  #b([非负性立即给出 $d<=89600p^2$，故逐边距离至多 $358400p^2$。若 $P$ 为两候选代价的较小值，则],[Nonnegativity yields $d<=89600p^2$ and thus a per-edge distance bound of $358400p^2$. If $P$ denotes the smaller trial cost, then])
  $ 0<=P-M(p,r)<=501760000p^5. $
  #b([同理，当 $r=h$ 时，$P-m(p)$ 也满足这一估计。此时两种候选一致。这一步无需假设无约束最优布局满足间距约束。],[The same bound holds for $P-m(p)$ at $r=h$, where the two trials coincide. This step requires no assumption on the feasibility of the unconstrained optimum under the cap.])
  #sub([为何需要局部变化估计],[Why the local estimate matters])
  #b([分别使用三次近似的误差界只会给出四次量级。比较两个相近布局的余项，再用平方损失控制位移，才得到五次误差。],[Bounding the two approximation errors separately would leave fourth-order uncertainty. Comparing their change and retaining the squared deviation gives the extra power of $p$.])

  #pagebreak()
  #top([05],[候选代价的精确展开],[Expanding the trials])
  #b([对有序位移 $p x<=p y<=p z$，令 $q=1-p$，$C=alpha+beta$。记 $J_*$ 为单独开通 $(A,B)$ 时的平均距离。定义],[For ordered offsets $p x<=p y<=p z$ write $q=1-p$, $C=alpha+beta$. Let $J_*$ denote mean distance with just $(A,B)$ open. Define])
  $ U(x)=J_*-1/3+p^2 C x^2+5/12 p^3 x^3, $
  $ I(x,y)=(y-x)^2/2+tau(y^2-x^2), $
  $ J_3(x,y)=-(y-x)^3/4+2(y^3-x^3)/3, $
  $ Z(x,y)=-p C V (y-x)+p^2 I(x,y)+p^3 J_3(x,y). $
  #b([按开通端点的次序计算，首个开通端点贡献 $U$，每对相邻开通端点贡献 $Z$。重合时相邻贡献为零。故精确代价为],[The first open leaf contributes $U$ and each consecutive pair of open leaves contributes $Z$, zero at coincidence. Averaging over the first open leaf and consecutive pairs gives the exact cost])
  $ 1/3+p[U(x)+q U(y)+q^2 U(z)] $
  $ +p^2[Z(x,y)+q Z(x,z)+Z(y,z)]. $
  #b([记 $E_0^*$ 为三条基准边重复的代价。代入两种位移并收集各次幂，得],[Write $E_0^*$ for the cost of three coincident reference edges. Substitution and collection of powers give])
  $ E_(p)(L)=E_0^*+(G(t)-W)p^3+(3 V^2-H(t))p^4+p^5 R_L, $
  $ E_(p)(S)=E_0^*+(G(t)-W)p^3+(3 V^2-H(t)+D(t))p^4+p^5 R_S, $
  $ D(t)=V^2 (1-t)((2+23tau)/14+(18-3tau)/28 t). $
  #b([两式的余项均为下式在对应坐标的值，绝对值至多 32。可用 $|x|,|y|,|z|<=1$ 及 $|I|,|J_3|<=4$ 逐项估计。],[Each remainder equals the expression below at its own coordinates. Its absolute value is at most 32 by $|x|,|y|,|z|<=1$ and $|I|,|J_3|<=4$.])
  $ 5/12 ((p-2)z^3-y^3)+C z^2-I(x,z)+J_3(x,y)+q J_3(x,z)+J_3(y,z). $
  #pagebreak()
  #top([06],[临界等号与自然间距],[Equality and natural spacing])
  #b([因为 $H(t),D(t)>=V^2(1-t)$，取两个候选的最小值保留了 $L$ 的四次项及 32 的余项界。再减去 $t=1$ 时的无约束展开。两个区间 $[0,501760000p^5]$ 中的误差相减，绝对值至多为区间长度。由此得定理 1。定理 2 的假设使 $E_(p)(S)-E_(p)(L)>501760000p^5$，故前述距离证明选出的候选只能是 $L$。],[As $H(t),D(t)>=V^2(1-t)$, taking the better trial retains the fourth-order term of $L$ with remainder bound 32. Subtract the unrestricted expansion at $t=1$. Two errors in $[0,501760000p^5]$ differ by at most its length, proving Theorem 1. Under Theorem 2, $E_(p)(S)-E_(p)(L)>501760000p^5$, so the trial selected by the distance proof must be $L$.])
  #boxy([
    #b([*定理 3*　固定 $s>=0$ 和 $b>=0$。对充分小的 $p>0$，所有满足 $E_(p)(u)<=m(p)+b p^3$ 的布局都满足 $rho>s p$ 当且仅当],[*Theorem 3*   Fix $s>=0$ and $b>=0$. For sufficiently small $p>0$, every layout with $E_(p)(u)<=m(p)+b p^3$ has $rho>s p$ if and only if])
    $ b<W/4 max(0,1-s/V)^2. $
  ])
  #b([非等号情形见第 XXIV 篇。若 $s<V$，置 $t=s/V$。定理 1 给出严格负的四次修正，因此等号时受限最优解在容差内。若 $s>=V$，则以下二阶结果表明无约束最优解已可行。],[Paper XXIV covers strict comparisons. For $s<V$ put $t=s/V$. The negative fourth-order correction places a constrained optimizer within tolerance at equality. For $s>=V$, the second-order result below makes an unrestricted optimizer feasible.])
  #sub([二阶位置],[Second-order location])
  #b([由第 XII 篇，镜像并排序后最优布局的三个右端点有二阶系数 $c_x,c_y,c_z$，且 $c_z-c_y<c_y-c_x$。左侧间距远大于 $p$，故最小间距是最右间距。于是],[By Paper XII the three ordered leaves of an oriented optimizer have second-order coefficients $c_x,c_y,c_z$ with $c_z-c_y<c_y-c_x$. The hub gap dominates $p$, so the rightmost gap is the smallest. Hence])
  $ rho=V p+lambda p^2+o(p^2), quad lambda=c_z-c_y=(9852-9276 sqrt(2))/2058<0. $
  #b([因此对固定 $c!=lambda$，所有最优解都满足 $rho>V p+c p^2$ 当且仅当 $c<lambda$。],[For fixed $c!=lambda$, all optimizers have $rho>V p+c p^2$ precisely for $c<lambda$, eventually.])

  #pagebreak()
  #top([07],[证明索引与复算],[Proof index and audit])
  #b([完整依赖共 140 个模块，本篇新增 12 个。Lean 4.19.0 与 Mathlib v4.19.0 构建得到 278 份公理报告。复算脚本独立枚举八种开通状态，核对三次、四次系数。全局下界与极限由 Lean 核验。],[The dependency closure contains 140 modules, 12 new. The Lean 4.19.0 build with Mathlib v4.19.0 records 278 axiom reports. An independent eight-state enumeration checks cubic and quartic coefficients. Lean verifies the global estimates and limits.])
  #block(fill:rgb("#f2f6f7"),width:100%,inset:11pt,{
    set text(size:10.9pt)
    raw("Gap26, Fit26        strong26, fit26, left26\nWings26             feasible26, close26\nProximity26         scale26, near26\nSandwich26          compare26, free_bound26\nPolynomial26        poly26\nConstants26         c4a26, c4b26, signs26\nRemainder26         rest_bound26\nCorrection26        correction26\nBoundary26          gap26_limit, phase26\nResolution26        complete26, quartic_limit26\nSpacingMain         selected26\n\nlake exe cache get\nlake env python3 verify.py --jobs 4\npython3 checks/audit.py",block:true)
  })
  #sub([系列内引用],[Series references])
  #block({set text(size:12.3pt)
    [Z. Zhang (2026). _Stochastic Shortcuts on a Path_.

    #ref("11",[XI])  #b([低概率近似与分解。],[Low-probability approximation and decomposition.])

    #ref("12",[XII])  #b([余项变化与端点二阶极限。],[Remainder variation and endpoint limits.])

    #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/4a129dbe9ada3ba33a9f76450e2b7b9bef5d61bd/frontier",text(fill:teal)[XXIV])  #b([覆盖引理与间距代价。],[Covering and spacing costs.])

    #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/b77ec67a64e32779c3db725e3f2269edd75e3579/tiebreak",text(fill:teal)[XXV])  #b([三点限制下的选择定理。],[Three-site selection.])]
  })
  #note(b([Zijia Zhang 发起并指导本研究。ChatGPT 参与构思、推导、Lean 形式化、计算及双语写作。本文为研究工作稿，未经同行评审，不主张文献优先权。],[Zijia Zhang initiated and directed the work. ChatGPT assisted with formulation, proofs, formalization, computation and writing. Working manuscript without peer review or a priority claim.]))
  ]
}
