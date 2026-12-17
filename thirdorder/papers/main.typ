#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三条随机捷径的最优间距三阶展开],[Third-order optimal spacing for three stochastic shortcuts])
  set document(title:if zh {"三条随机捷径的最优间距三阶展开"} else {"Third-order optimal spacing for three stochastic shortcuts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  随机图优化  ·  第 27 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION     ·     PAPER 27]),sz:10pt)
  #v(11pt)
  #block(width:100%,{set par(justify:false,leading:.36em); sans(title,sz:b(24pt,21.8pt),color:deep)})
  #v(4pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))

  #sub([摘要],[Abstract])
  #b([三条随机捷径的全局最优布局中，选四个端点所能达到的最大最小间距记为 $rho$。当各边独立开通的概率 $p$ 从右趋于零时，我们证明下式对每个最优布局成立。],[For a globally optimal layout of three stochastic shortcuts, let $rho$ be the largest minimum spacing obtainable by picking four endpoints. As the independent opening probability $p$ tends to zero from above, we prove the following expansion for every optimizer.])
  #boxy([
    $ rho=V p+lambda p^2+mu p^3+o(p^3), $
    $ V=(11 sqrt(2)-12)/7, quad lambda=(9852-9276 sqrt(2))/2058, $
    $ mu=1417292/50421-518849 sqrt(2)/33614 approx 6.28006309. $
  ])
  #b([三次项的正号判定了二阶等号。在阈值 $V p+lambda p^2$ 处，所有最优布局都能找到四个彼此相邻间距严格超过该阈值的端点。证明用末两个驻点方程的差消去公共端点的高阶未知量。],[The positive cubic term settles equality at second order. At the threshold $V p+lambda p^2$, all optimizers admit four endpoints whose successive gaps strictly exceed the threshold. Subtracting the last two stationarity equations cancels the unknown higher-order hub term.])
  #tab((1.15fr,1fr,1fr),b([阈值],[Threshold]),b([系数条件],[Condition]),b([严格超过],[Strictly above]),
    [$V p+c p^2$],[$c<=lambda$],b([是],[Yes]),
    [$V p+c p^2$],[$c>lambda$],b([否],[No]),
    [$V p+lambda p^2+c p^3$],[$c<mu$],b([是],[Yes]),
    [$V p+lambda p^2+c p^3$],[$c>mu$],b([否],[No]))
  #note(b([表 1　固定 $c$ 后对充分小的正 $p$ 作判断。最后两行不包含 $c=mu$。],[Table 1. The comparison holds for every fixed $c$ and sufficiently small positive $p$. The last two rows leave $c=mu$ open.]))

  #pagebreak()
  #top([01],[从最优布局到最小间距],[From layouts to spacing])
  #b([在单位区间上预置三条有标号的无向捷径。每条边独立地以概率 $p$ 开通，通过开通边代价为零，步行代价为长度。目标为最小化两独立均匀点之间的期望最短距离，期望包括随机开通状态。允许端点重合及重边。],[Place three labelled undirected shortcuts on the unit interval. Each opens independently with probability $p$, traversal of an open edge is free and walking costs length. Minimize the expected shortest distance between two independent uniform points, averaging over the open states. Parallel edges and coincident endpoints are allowed.])
  #b([对六个端点中所选的四个点排序，取三个相邻间距的最小值，再对选择取最大值，得到 $rho$。镜像和置换保持 $rho$。由第 XII 篇，对充分小的 $p>0$，任一全局最优布局经这些变换后均由公共端点 $a$ 及右侧三个端点 $x<y<z$ 给出。],[From the six endpoints choose four, sort them and take the least of the three adjacent gaps. Maximizing over choices gives $rho$, invariant under reflection and relabelling. By Paper XII every global optimizer at sufficiently small positive $p$ can be oriented and labelled with one hub $a$ and three leaves $a<x<y<z$.])
  #b([写 $tau=2-sqrt(2)$，$A=(1-tau)/2$，$B=(1+tau)/2$。定义依赖于布局和概率的四个归一化偏移量],[Write $tau=2-sqrt(2)$, $A=(1-tau)/2$ and $B=(1+tau)/2$. Define normalized deviations depending on both the layout and the probability by])
  $ (a,x,y,z)=(A,B-V p,B,B+V p)+p^2 (a',x',y',z'). $
  #b([第 XII 篇的二阶极限为 $(a',x',y',z') arrow.r (c_a,c_x,c_y,c_z)$，其中],[The second-order limit of Paper XII gives $(a',x',y',z') arrow.r (c_a,c_x,c_y,c_z)$, where])
  $ c_a=(1732-1261 sqrt(2))/294, quad c_x=(8787 sqrt(2)-11920)/2058, $
  $ c_y=(13233 sqrt(2)-18748)/2058, quad c_z=(3957 sqrt(2)-8896)/2058. $
  #b([因为 $c_z-c_y<c_y-c_x$ 且 $x-a$ 趋于正数，充分小的正 $p$ 下有 $rho=z-y$。由此只需研究一个间距，$lambda=c_z-c_y$。],[Since $c_z-c_y<c_y-c_x$ while $x-a$ tends to a positive number, eventually $rho=z-y$. Thus only one gap is needed and $lambda=c_z-c_y$.])

  #pagebreak()
  #top([02],[相减后的驻点方程],[Subtracting stationary equations])
  #b([记 $d=1+tau/2$，$m=1-3tau/2$，$k=(1-tau^2)/2$。为写出两个驻点方程，先定义],[Set $d=1+tau/2$, $m=1-3tau/2$ and $k=(1-tau^2)/2$. To express the two stationary equations define])
  $ Q_L(u,v)=-2u^2+3/4(v-u)^2, quad Q_R(u,v)=2v^2-3/4(v-u)^2, $
  $ M(u,v)=d v-m u, $
  $ S_L(u,v)=(1-2tau)u-v+p Q_L(u,v), $
  $ S_R(u,v)=(1+2tau)v-u+p Q_R(u,v). $
  #b([令 $q=1-p$。对四个自变量 $(u,v,w,t)$，取],[Put $q=1-p$. For arguments $(u,v,w,t)$ set])
  $ Y=q Q_R(u,w)-M(u,w)+S_R(v,w)+S_L(w,t), $
  $ Z=q^2 Q_R(u,t)-(2-p)M(u,t)+q S_R(v,t)+S_R(w,t)+k. $
  #b([下文取 $(u,v,w,t)=(p a',-V+p x',p y',V+p z')$。由第 XII 篇的精确驻点恒等式，],[Evaluate at $(u,v,w,t)=(p a',-V+p x',p y',V+p z')$. The exact stationarity identities from Paper XII give])
  $ d y'=m a'-Y, quad d z'=m a'-Z. $
  #boxy([
    #b([因此可以消去左右两式共有的未知量。],[Subtraction eliminates the common unknown.])
    $ d(z'-y')=Y-Z. $
  ])
  #b([这里 $Y,Z$ 仍依赖于 $a'$。重要的是相减后只需知道 $a'$ 的极限，无须先求 $a$ 自身的三次系数。],[Both $Y$ and $Z$ still depend on $a'$. Crucially, after subtraction we need only its limit. No third-order coefficient for the hub is required.])
  #pagebreak()
  #top([03],[多项式商与三阶极限],[Polynomial quotient and limit])
  #b([将上一页的代入式视为关于 $p$ 和四个独立变量的多项式。$p=0$ 时 $Y-Z=d lambda$，与四个变量均无关。故存在多项式 $N$ 使得],[Regard the substitution above as a polynomial in $p$ and four independent variables. At $p=0$, $Y-Z=d lambda$ independently of those variables. Thus a polynomial $N$ satisfies])
  $ Y-Z=d lambda+p N(p,a',x',y',z'). $
  #b([在 $p=0$ 处，直接收集一次项得到],[Collecting first-degree terms at zero gives])
  $ N(0,a',x',y',z')=9/4 V^2-V d+2 V tau+2 V $
  $ -(3 V/2+m)a'+(3-d)y'+(2d-5 V/2-4tau-3)z'. $
  #b([首项中 $x'$ 的系数相消。完整多项式及恒等式的环运算证明见 #raw("Coefficient27.lean")。利用 $p>0$ 以及 $d>0$，得到精确商式],[The coefficient of $x'$ cancels at this order. The full polynomial and its ring identity are in #raw("Coefficient27.lean"). Since $p>0$ and $d>0$, the exact quotient is])
  #boxy([
    $ (z-y-V p-lambda p^2)/p^3=N(p,a',x',y',z')/d. $
  ])
  #b([对任意趋于零的正概率序列，任取相应最优解。使用第 1 节的二阶极限和多项式连续性，右侧趋于],[Along any sequence of positive probabilities tending to zero, choose any corresponding optimizers. The second-order limit in Section 1 and polynomial continuity give the limit])
  $ N(0,c_a,c_x,c_y,c_z)/d=1417292/50421-518849 sqrt(2)/33614. $
  #b([等式只使用 $(sqrt(2))^2=2$。由 $7/5<sqrt(2)<10/7$ 可知 $6<mu<7$。这同时证明了三次项的存在及符号。],[The identity uses only $(sqrt(2))^2=2$. The bounds $7/5<sqrt(2)<10/7$ imply $6<mu<7$. This proves existence and positivity of the cubic coefficient.])

  #pagebreak()
  #top([04],[越过临界等号],[Strict comparison at equality])
  #b([用 $P(p,r)$ 表示每个全局最优布局均有 $rho>r$。考虑下列两个阈值。],[Write $P(p,r)$ for the assertion that every global optimizer has $rho>r$. Consider the following two thresholds.])
  #boxy([
    #b([*定理*　固定实数 $c$。对充分小的 $p>0$，],[*Theorem*   For each fixed real $c$ and all sufficiently small $p>0$,])
    $ P(p,V p+c p^2) quad <==> quad c<=lambda. $
    #b([若 $c!=mu$，则还有],[If $c!=mu$, we also have])
    $ P(p,V p+lambda p^2+c p^3) quad <==> quad c<mu. $
  ])
  #b([先证明第二式。若结论对任意小的概率失效，可选一列这样的概率和违反相应间距判别的有序最优布局。第 3 节的商沿该列趋于 $mu$，故当 $c!=mu$ 时，最终必位于 $c$ 的正确一侧，矛盾。],[For the second equivalence, if the comparison failed arbitrarily close to zero, choose such a sequence of probabilities and ordered optimizers violating the gap comparison. The quotient in Section 3 tends to $mu$ along that sequence. Since $c!=mu$, it eventually lies on the required side of $c$, a contradiction.])
  #b([正向时，对于任意最优布局，将有序表示中的四个端点按实际镜像和标号还原，即得见证。反向时，选一个有序最优解。若 $z-y<=r$，则 $a,x$ 与区间 $[y,y+r]$ 足以覆盖全部端点，不可能有四点的相邻间距都严格大于 $r$。],[For the forward direction, undo the reflection and relabelling of an ordered optimizer to obtain four witnesses. For the reverse direction choose an ordered optimizer. When $z-y<=r$, the sites $a,x$ and the interval $[y,y+r]$ cover all endpoints. Four successive points with all gaps strictly above $r$ are impossible.])
  #b([第二式取 $c=0$，由 $mu>0$ 得第一式在 $c=lambda$ 时成立。其余二阶情形已由第 XXVI 篇证明。三阶等号 $c=mu$ 需要更高阶的信息。],[Taking $c=0$ in the second formula and using $mu>0$ settles the first at $c=lambda$. Paper XXVI handles its other cases. The cubic equality $c=mu$ requires further information.])

  #pagebreak()
  #top([05],[独立核算与证明索引],[Independent audit and proof index])
  #b([另一条核算路径从有序布局的距离积分出发。令 $T(s)=s^2-2s^3/3$，$G(s)=s^2/2-s^3/4$ 及],[A separate calculation starts from the distance integral of an ordered layout. Put $T(s)=s^2-2s^3/3$, $G(s)=s^2/2-s^3/4$ and])
  $ F(a,x)=T(a)+G(x-a)+T(1-x)-1/3. $
  #b([去掉常数并除以 $p$ 后的目标函数为],[After removing the constant and dividing by $p$, the objective becomes])
  $ F(a,x)+q F(a,y)+q^2 F(a,z)+p(F(x,y)+q F(x,z)+F(y,z)). $
  #b([脚本将四个未知的三次系数代入 $z$ 与 $y$ 偏导之差。前三项均为零，三次项等于 $d(b_z-b_y-mu)$。这项核算检查系数。第 3 节的证明独立地建立极限。],[The audit inserts four formal cubic coefficients into the difference of the $z$ and $y$ derivatives. Orders zero through two vanish, and the cubic coefficient is $d(b_z-b_y-mu)$. This checks the coefficient. Section 3 independently proves existence of the limit.])
  #block(fill:rgb("#f2f6f7"),width:100%,inset:11pt,{
    set text(size:11pt)
    raw("Coefficient27    polynomial27   at_zero27   quotient27\nThirdMain        third27        phase27     complete27\n\nlake exe cache get\nlake env python3 verify.py --jobs 4\npython3 checks/audit.py",block:true)
  })
  #b([Lean 4.19.0 与 Mathlib v4.19.0 共核验 140 个模块，其中新增 2 个，共 279 份公理报告。],[Lean 4.19.0 and Mathlib v4.19.0 verify 140 modules, two new, with 279 axiom reports.])
  #sub([前序工作],[Earlier work])
  #block({set text(size:12pt)
    [Z. Zhang (2026). _Stochastic Shortcuts on a Path_.

    #ref("12",[XII])  #b([有序表示、驻点与二阶极限。],[Orientation, stationarity and second-order limits.])

    #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/c6c07583c113d37b7aaeee55291c58fd9dfe565c/spacing",text(fill:teal)[XXVI])  #b([间距约束及二阶边界。],[Spacing caps and the second-order boundary.])]
  })
  #note(b([Zijia Zhang 发起并指导本研究。ChatGPT 参与构思、推导、Lean 形式化、计算及双语写作。研究工作稿，未经同行评审，不主张文献优先权。],[Zijia Zhang initiated and directed the work. ChatGPT assisted with formulation, derivations, formalization, computation and writing. Working manuscript without peer review or a priority claim.]))
  ]
}
