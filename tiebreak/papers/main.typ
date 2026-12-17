#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三点布局中为何应重复较长的捷径],[Why the longer shortcut is repeated in optimal three-site layouts])
  set document(title:if zh {"三点布局中为何应重复较长的捷径"} else {"Why the longer shortcut is repeated in optimal three-site layouts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  随机图优化  ·  第 25 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION     ·     PAPER 25]),sz:10pt)
  #v(11pt)
  #block(width:100%,{set par(justify:false,leading:.36em); sans(title,sz:b(24pt,21.8pt),color:deep)})
  #v(4pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))

  #sub([摘要],[Abstract])
  #b([把三条随机捷径的六个端点限制在至多三个位置上。开通概率很小时，最优布局会重复一条边。三次项无法区分该重复较短边还是较长边。我们计算四次项，并对所有允许布局证明选择定理。],[Constrain the six endpoints of three stochastic shortcuts to at most three sites. At low availability an optimal layout repeats one edge. The cubic term cannot tell which edge to repeat. We compute the fourth-order term and prove a selection theorem over all feasible layouts.])
  #boxy(b([*结论*　对充分小的正开通概率 $p$，每个最优布局都重复较长边。若相对于三点最优值允许 $b p^4$ 的误差，保证该性质的临界系数为],[*Result*   Every optimizer repeats the longer edge for sufficiently small $p>0$. With an additive tolerance $b p^4$ above the three-site minimum, the critical coefficient is]))
  $ Delta = (48-23 sqrt(2))/14 ((11 sqrt(2)-12)/7)^2 approx 0.2852736601. $
  #tab((1.5fr,1.15fr,1.15fr),b([重复边],[Repeated edge]),b([三次系数],[Cubic]),b([四次系数],[Quartic]),
    b([较长],[Longer]),[$-3W/4$],[$0.4381212…$],
    b([较短],[Shorter]),[$-3W/4$],[$0.7233949…$])
  #note(b([表 1　两条比较族相对于三条边完全重合时的代价系数。$W=(148-103 sqrt(2))/7$。],[Table 1. Costs of the two comparison families relative to coincident copies of the best single shortcut, with $W=(148-103 sqrt(2))/7$.]))
  #b([对每个固定的 $0<=b<Delta$，保证成立。对固定的 $b>Delta$，反向构造给出反例。Lean 4 核验了两侧的结论。],[For fixed $0<=b<Delta$ the guarantee holds. For fixed $b>Delta$ an explicit family violates it. Both statements are verified in Lean 4.])

  #pagebreak()
  #top([01],[模型与定理],[Model and theorem])
  #b([在单位区间上预先放置三条有标号的无向捷径，允许端点重合及重边。每条边独立地以概率 $p$ 开通，开通后通过该边无需代价。区间上的行走代价为长度。令 $E_(p)(u)$ 为两独立均匀点间最短距离对点和开通状态的期望。],[On the unit interval place three labelled undirected shortcuts, allowing coincident endpoints and parallel edges. Each opens independently with probability $p$ and is then free to traverse. Walking costs length. Write $E_(p)(u)$ for the expected shortest distance between two independent uniform points, averaging over the open states as well.])
  #b([令 $m_3(p)$ 为端点总共不超过三个位置的最小代价。可行集为有限个紧集的并，代价连续，故最小值存在。写],[Let $m_3(p)$ be the minimum with at most three distinct endpoint locations. The feasible set is a finite union of compact sets and cost is continuous, so the minimum exists. Put])
  $ tau=2-sqrt(2), quad A=(1-tau)/2, quad B=(1+tau)/2, quad V=(11 sqrt(2)-12)/7. $
  #b([记 $E_0^*(p)$ 为三条边均取 $(A,B)$ 的代价。记 $cal(L)$ 为经过整体镜像和标号置换后可写成 $(a,x),(a,x),(a,y)$，其中 $a<=y<x$ 的布局。],[Let $E_0^*(p)$ be the cost of three copies of $(A,B)$. Let $cal(L)$ consist of layouts that, after a possible reflection and relabelling, have edges $(a,x),(a,x),(a,y)$ with $a<=y<x$.])
  #boxy([
    #b([*定理 1*　当 $p$ 从右趋于零时，],[*Theorem 1*   As $p$ tends to zero from above,])
    $ m_3(p)=E_0^*(p)-3/4 W p^3+C_L p^4+o(p^4), $
    $ C_L=(15+23 sqrt(2))/28 V^2, quad C_S=(111-23 sqrt(2))/28 V^2. $
    #b([*定理 2*　固定 $b>=0$ 且 $b!=Delta=C_S-C_L$。对充分小的 $p>0$，所有代价不超过 $m_3(p)+b p^4$ 的可行布局都属于 $cal(L)$ 当且仅当 $b<Delta$。],[*Theorem 2*   Fix $b>=0$ with $b!=Delta=C_S-C_L$. For sufficiently small positive $p$, every feasible layout of cost at most $m_3(p)+b p^4$ belongs to $cal(L)$ if and only if $b<Delta$.])
  ])
  #b([特别取 $b=0$ 即得所有最优布局的结论。本文不判定等号，也不推断中高概率下的选择。],[Taking $b=0$ covers every optimizer. The equality case and the selection at moderate or high probabilities remain outside these statements.])

  #pagebreak()
  #top([02],[从任意布局到两条分支],[Reduction to two branches])
  #b([对 $p>0$ 作如下归一化。只要 $N_p(u)>10$，该布局的四次代价已经超过两条分支所需的下界。因此先考察 $N_p(u)<=10$。],[For $p>0$ use the normalization below. A layout with $N_p(u)>10$ already clears the lower bounds needed for both branches. We first work with $N_p(u)<=10$.])
  $ N_p(u)=(E_(p)(u)-E_0^*(p)+3 W p^3/4)/p^4. $
  #b([因为 $W>1/5$，对 $0<p<=10^(-3)$ 有 $E_(p)(u)<=E_0^*(p)$。第 XXIV 篇的定位引理给出，对于每一条按从左到右写的边 $(l_i,r_i)$，],[Since $W>1/5$, we have $E_(p)(u)<=E_0^*(p)$ when $0<p<=10^(-3)$. The localization lemma of Paper XXIV gives, for each edge $(l_i,r_i)$ written from left to right,])
  $ |l_i-A|+|r_i-B|<=60p. $
  #b([所有左端点都严格位于所有右端点的左侧。因此至多三个位置只能按一加二、二加一或一加一分配。必要时镜像，令左侧为公共端点。在三个右端点中至少两个相同。重新标号后布局必为],[Every left endpoint precedes every right endpoint. Three or fewer locations can split only as one plus two, two plus one, or one plus one. Reflect if necessary to put the common endpoint at the left. At least two right endpoints agree. After relabelling the layout is])
  $ (A+p a,B+p x), quad (A+p a,B+p x), quad (A+p a,B+p y). $
  #sub([比较族],[Comparison families])
  #b([令 $t=1$ 表示 $x<=y$，$t=-1$ 表示 $x>=y$，相等时两者均可。于是 $|x-y|=t(y-x)$。两条试验布局都取],[Let $t=1$ for $x<=y$ and $t=-1$ for $x>=y$, allowing either sign at equality. Thus $|x-y|=t(y-x)$. In both trial layouts set])
  $ (a,x,y)=(0,-t V/2,t V). $
  #b([试验布局对上述概率范围可行。下面的配方解释为何这两个点足以确定四次系数。],[These trials are feasible throughout the stated range. Completing the square will explain why these two points suffice to determine the fourth-order coefficients.])
  #pagebreak()
  #top([03],[开通状态的精确代价],[Exact costs by open state])
  #b([设公共端点 $c=A+p a$，其余两个位置 $f=B+p x$，$g=B+p y$。令 $J_x$ 为只有 $f$ 与 $c$ 接通时的平均距离，$J_y$ 同理，$H$ 为两处均接通时的平均距离，$J_0$ 为单独开通 $(A,B)$ 时的平均距离。记],[Let $c=A+p a$ be the hub and let $f=B+p x$, $g=B+p y$. Use $J_x$ when only $f$ is linked to $c$, $J_y$ analogously, $H$ when both leaves are linked, and $J_0$ when just $(A,B)$ is open. Write])
  $ T(d)=d^2-2d^3/3, quad G(d)=d^2/2-d^3/4, $
  $ J_x=T(c)+G(f-c)+T(1-f), $
  $ H=T(c)+G(min(f,g)-c)+G(|f-g|)+T(1-max(f,g)). $
  #b([这些公式来自把接通的端点合为一点后的距离积分。两条端尾各贡献 $T$，两相邻接通点之间的环贡献 $G$。例如，对长度 $d$ 的环，内部两点的未归一化积分为 $d^3/4$，与环外点的交叉积分为 $(1-d)d^2/2$，相加即为 $G(d)$。],[These formulas integrate distance after identifying the connected sites. Each outer tail contributes $T$ and each loop between consecutive sites contributes $G$. For a loop of length $d$, the integral for two points inside is $d^3/4$. Its contribution to cross distances with outside points is $(1-d)d^2/2$. Their sum is $G(d)$.])
  #sub([独立开通],[Independent activation])
  #b([写 $q=1-p$。重边至少一条开通的概率是 $p(2-p)$。两类边都关闭时，与基准代价的差为零。其余三类事件给出],[Write $q=1-p$. At least one copy of the repeated edge opens with probability $p(2-p)$. When both edge types are closed the reference has the same cost. The remaining events give])
  $ (E_(p)(u)-E_0^*(p))/p = q(2-p)(J_x-J_0)+q^2(J_y-J_0) $
  $ + p(2-p)(H-J_0). $
  #b([此处只合并了相同的开通结果，两条重边仍独立开通。],[The copies remain independent throughout this grouping of identical outcomes.])

  #pagebreak()
  #top([04],[分离三次项与四次项],[Cubic and quartic terms])
  #b([设 $alpha=(2-tau)/4$，$beta=tau/2$，$K=(alpha+beta)V=2A(1-A)$。固定 $a$，记],[Put $alpha=(2-tau)/4$, $beta=tau/2$, $K=(alpha+beta)V=2A(1-A)$. For fixed $a$ write])
  $ L(z)=alpha(z-a)^2+beta(z+a)^2, $
  $ D(z)=-(z-a)^3/12+(z-a)(z+a)^2/2. $
  #b([取 $i=min(x,y)$，$j=max(x,y)$，$d=j-i$。直接展开上一页的多项式得到],[With $i=min(x,y)$, $j=max(x,y)$ and $d=j-i$, direct expansion gives])
  $ P=L(i)+d^2/2+tau(j^2-i^2), $
  $ C=D(i)-d^3/4+2(j^3-i^3)/3, $
  $ J_z-J_0=p^2(L(z)+p D(z)), quad H-J_0=-p K d+p^2(P+p C). $
  #boxy([
    $ E_(p)(u)-E_0^*(p)=p^3(Q+p R), $
    $ Q=2L(x)+L(y)-2K d, $
    $ R=(-3+p)L(x)+(-2+p)L(y)+q(2-p)D(x) $
    $ + q^2 D(y)+K d+(2-p)(P+p C). $
  ])
  #b([以上为精确恒等式。$R=R(p,a,x,y)$ 在两分支交界处仍连续。由 $W=2(alpha+beta)V^2$ 和 $2(-t V/2)+t V=0$，配方得],[These are exact identities. The function $R=R(p,a,x,y)$ is continuous across the branch boundary. Since $W=2(alpha+beta)V^2$ and $2(-t V/2)+t V=0$, completing squares gives])
  $ Q=-3W/4+E_t, quad E_t=2L(x+t V/2)+L(y-t V). $
  #b([这里 $L$ 中的 $a$ 不变。因为 $alpha,beta>=1/4$，有],[The parameter $a$ inside $L$ is unchanged. As $alpha,beta>=1/4$,])
  $ a^2+(x+t V/2)^2+(y-t V)^2<=2 E_t. $

  #pagebreak()
  #top([05],[统一下界与选择定理],[Uniformity and selection])
  #b([由第 XI 篇的统一估计，定位范围内 $|E_p-E_0^*-p^3 Q|<=4 dot 10^6 p^4$。若 $N_p<=10$，则 $0<=E_t<=8 dot 10^6 p$。因此对任意趋于零的概率和任意随之变化的此类布局，缩放坐标都一致趋近于相应分支的试验点。],[The uniform estimate of Paper XI gives $|E_p-E_0^*-p^3 Q|<=4 dot 10^6 p^4$ in the localized region. For $N_p<=10$ it follows that $0<=E_t<=8 dot 10^6 p$. The scaled coordinates therefore approach their respective trial points uniformly, even for layouts that vary with $p$.])
  #b([把两组坐标代入 $R$ 得到],[Substitution into $R$ yields])
  $ R(0,0,-V/2,V)=C_S, quad R(0,0,V/2,-V)=C_L. $
  #b([任给 $epsilon>0$。由连续性，对充分小的正 $p$，短边重复分支满足 $N_p=E_t/p+R>C_S-epsilon$，长边重复分支满足 $N_p>C_L-epsilon$。$N_p>10$ 的布局自动满足两个下界。试验点处 $E_t=0$，故两下界均可渐近达到。取最小值得定理 1。],[Fix $epsilon>0$. Continuity gives $N_p=E_t/p+R>C_S-epsilon$ on the short-repeat branch and $N_p>C_L-epsilon$ on the long-repeat branch for all sufficiently small positive $p$. Layouts with $N_p>10$ clear both bounds automatically. Since $E_t=0$ at the trials, both bounds are asymptotically sharp. Minimizing proves Theorem 1.])
  #sub([容差与反例],[Tolerance and counterexample])
  #b([取 $epsilon=|b-Delta|/3$。若 $b<Delta$，可接受布局满足 $N_p<=C_L+epsilon+b<C_S-epsilon$，只能重复严格较长的边。若 $b>Delta$，重复短边的试验布局满足 $N_p<C_S+epsilon<C_L-epsilon+b$，落入容差之内。镜像与置换保持边长及其重数，故该试验布局不属于 $cal(L)$。定理 2 得证。],[Set $epsilon=|b-Delta|/3$. If $b<Delta$, an accepted layout has $N_p<=C_L+epsilon+b<C_S-epsilon$, forcing a strictly longer repeated edge. If $b>Delta$, the short-repeat trial satisfies $N_p<C_S+epsilon<C_L-epsilon+b$, within tolerance. Reflection and permutation preserve lengths and their multiplicities, so this trial lies outside $cal(L)$. This proves Theorem 2.])

  #pagebreak()
  #top([06],[复算与形式化核验],[Reproduction and verification])
  #b([下表列出两条试验族的代价差除以 $p^4$。脚本独立枚举八个状态，以符号运算提取系数。表中数值仅检验试验族。],[The table reports the cost of the short-repeat trial minus that of the long-repeat trial, divided by $p^4$. The script enumerates eight states and extracts coefficients symbolically. The numerical check concerns only these trials.])
  #tab((1fr,1fr,1fr,1fr),[$p$],[$10^(-2)$],[$10^(-4)$],[$10^(-6)$],
    b([归一化差],[Scaled gap]),[0.28344228],[0.28525530],[0.28527348])
  #b([Lean 4.19.0 与 Mathlib v4.19.0 验证了精确展开、所有布局的下界、最优值的右极限及临界系数两侧的选择定理。共 133 个模块，新增 7 个，268 份公理报告。],[Lean 4.19.0 and Mathlib v4.19.0 verify the expansion, the lower bounds for all layouts, the right limit of the minimum and selection on both sides of the threshold. The build has 133 modules, seven new, and 268 axiom reports.])
  #block(fill:rgb("#f2f6f7"),width:100%,inset:11pt,{
    set text(size:10.9pt)
    raw("Class25        normal25        same25\nSector25       lead25          two25\nExpansion25    full25          exact25\nCoefficient25  uniform25       bound25\nBranches25     lower_branch25  trials25\nSelection25    rigidity25      quartic25\nTieBreakMain   optimal25       select25  reverse25\n\nlake exe cache get\nlake env python3 verify.py --jobs 4\npython3 checks/audit.py",block:true)
  })
  #sub([前序工作],[Earlier work])
  #block({set text(size:12.2pt)
    [Z. Zhang (2026). _Stochastic Shortcuts on a Path_.

    #ref("11",[XI])  #b([统一三次近似。],[Uniform cubic approximation.])

    #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/4a129dbe9ada3ba33a9f76450e2b7b9bef5d61bd/frontier",text(fill:teal)[XXIV])  #b([端点间距的精确首项代价与定位。],[Endpoint separation costs and localization.])]
  })
  #note(b([Zijia Zhang 发起并指导本研究。ChatGPT 参与构思、推导、Lean 形式化、计算及双语写作。研究工作稿，未经同行评审，不主张文献优先权。],[Zijia Zhang initiated and directed this work. ChatGPT assisted with formulation, derivations, Lean formalization, computation and bilingual writing. Working manuscript without peer review or a priority claim.]))
  ]
}
