#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([三条随机捷径的对称性破缺与共端点上界],[Symmetry breaking and a hub bound for three stochastic shortcuts])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第十五篇],[STOCHASTIC SHORTCUTS ON A PATH  /  XV])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.14]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(15.0pt,15.2pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(20.0pt,17.5pt),justify:true,spacing:0.81em)
  show math.equation.where(block:true): set block(above:1.05em,below:1.05em)
  let sec(t)=block(above:18pt,below:12pt,text(font:sans,weight:"bold",size:14pt,fill:teal,t))
  let top(t)=block(above:0pt,below:13pt,text(font:sans,weight:"bold",size:19.2pt,fill:navy,hyphenate:false,t))
  let tag(t)=text(font:sans,weight:"bold",fill:teal,t)
  let boxnote(t)=block(width:100%,inset:(x:11pt,y:8pt),fill:rgb("#eef7f6"),stroke:(left:2.3pt+teal),t)
  let small(t)=block(text(size:b(11.1pt,11.3pt),fill:muted,t))
  let tab(cols,..args)=block(width:100%,
    text(size:b(12.2pt,12.2pt),table(columns:cols,align:center+horizon,inset:6.5pt,stroke:none,
    fill:(x,y)=>if y==0 {rgb("#d9eae9")} else if calc.odd(y) {rgb("#f2f6f8")} else {white},..args)))
  [
    #top(title)
    #text(font:sans,size:12pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,size:10pt,fill:muted)[#b([连续网络 · 组合优化 · Lean 4],[Continuous networks · Optimization · Lean 4])]
    #sec(b([摘要],[Abstract]))
    #b([在单位区间上独立开通三条免费双向捷径，开通概率相同。我们研究两独立均匀点之间的期望最短距离。第十四篇找到两类布局最小成本的唯一交点。本文证明，在该点附近有一个固定的非对称布局严格优于这两类中的每个布局。],[Three free bidirectional shortcuts open independently with the same probability on a unit interval. We minimize expected distance between independent uniform points. Paper XIV found a unique crossing of two family minima. Here one fixed asymmetric layout beats every member of both families throughout a neighborhood of that crossing.])
    #image("motion.svg",width:100%)
    #small[#b([图 1　固定外侧点，将两个内点同时左移。中间间距保持不变。弧线相交处没有连接。],[Figure 1. Shift both inner sites left, keeping the outer sites and the middle gap fixed. Arc crossings do not create vertices.])]
    #v(10pt)
    #boxnote[
      #b([对每个 $0<p<1$，若对称交叉弦的中间间距不小于任一侧间距，则该布局不可能全局最优。在此开区间内，共端点布局只能在 $p<0.163550351077$ 时全局最优。],[For every $0<p<1$ the symmetric crossing family with middle gap at least as large as either outer gap contains no global minimizer. A globally optimal hub requires $p<0.163550351077$ in this open interval.])
    ]
    #v(8pt)
    #b([在有限路径上，$p=1/4$ 时排除共端点最优解的充分顶点数从 176250 降至 22876。],[On finite paths at $p=1/4$, the sufficient size for excluding optimal hubs falls from 176250 to 22876 vertices.])
    #small[#b([本文给出严格排除结果。全局最优布局的分类仍然开放。],[The results are exclusions. The global classification remains open.])]

    #pagebreak()
    #top(b([1　两个不同的临界问题],[1　Two threshold questions]))
    #b([以 $H(p)$ 记所有三条弦共用一个端点的布局中的最小成本。公共点可在内侧或外侧。另取 $0≤a≤b≤c≤d≤1$，令],[Let $H(p)$ denote minimum cost over all triples with a common endpoint, whether inner or outer. For $0≤a≤b≤c≤d≤1$ define])
    $ W(a,b,c,d)=((a,c),(a,d),(b,d)). $
    #b([令 $B(p)$ 为以下受限族中的最小成本。取 $c=1-b$，$d=1-a$，并要求 $3b≤1+a$。记 $M(p)$ 为不加这些限制、遍及全部三条捷径的最小成本。],[Let $B(p)$ minimize over the restricted family with $c=1-b$, $d=1-a$ and $3b≤1+a$. Write $M(p)$ for the minimum over all triples, without these restrictions.])
    #b([第十四篇证明 $H=B$ 在开区间内有唯一解 $theta$。记 $rho$ 为 $H=M$ 在开区间内的最后一个解。前者衡量两类布局之间的竞争，后者取决于所有布局。],[Paper XIV gives a unique solution $theta$ of $H=B$ in the open unit interval. Let $rho$ be the last solution of $H=M$ there. The former compares two families. The latter depends on all layouts.])
    #sec(b([定理 1　严格分离],[Theorem 1　Strict separation]))
    $ M(p)<B(p) quad (0<p<1). $
    $ 5 times 10^(-8) ≤ rho < 0.163550351077 < theta. $
    #b([在 $theta$ 处，两类最小值均比一个明确的非对称布局高出超过 $0.000011$。全部有限小数均表示有理数。],[At $theta$ both minima exceed the cost of an explicit asymmetric layout by more than $0.000011$. All terminating decimals denote exact rationals.])
    #b([上式没有断言 $H=M$ 的解构成区间，也没有断言其余概率必由某一特定布局族获胜。],[We do not assume that the solutions of $H=M$ form an interval or that one specified family wins at all remaining probabilities.])
    #small[Lean · NoWide, Global15, SkewMain]

    #pagebreak()
    #top(b([2　从八个状态到一个积分],[2　From eight states to one integral]))
    #b([布局 $u$ 的三个点对带标号，允许重合与退化。开通的弦费用为零，沿原路径的费用为长度。记 $q=1-p$，$d_A$ 为仅有标号集 $A$ 中的弦开通时的距离。],[A layout $u$ is a labelled triple of pairs, with repetitions and loops allowed. Open chords cost zero. Path travel costs length. Put $q=1-p$, and let $d_A$ be distance when exactly the labels in $A$ open.])
    $ E_p (u)=sum_(A subset.eq {1,2,3}) p^(|A|) q^(3-|A|) integral_0^1 integral_0^1 d_A (x,y) dif y dif x. $
    #b([无弦基准是 $1/3$。单弦 $(i,j)$ 的变化量记为 $F_(i j)$。由第十四篇第 2 节，令 $h=j-i$，得],[The baseline is $1/3$. For one chord $(i,j)$ put $h=j-i$. Its change, by Section 2 of Paper XIV, is])
    $ F_(i j)=-h(1-h)/2-h^3/12+h(i+j-1)^2/2. $
    #b([对 $W$，将各开通状态相对于基准的变化量按开通条数分组。记仅开通 $(a,c),(b,d)$ 的绝对成本为 $D$。],[For $W$, group the changes from baseline by the number of open chords. Let $D$ be the absolute cost when only $(a,c),(b,d)$ open.])
    $ S=F_(a c)+F_(a d)+F_(b d), $
    $ T=D-1/3+F_(a c)+F_(c d)+F_(a b)+F_(b d), $
    $ V=F_(a b)+F_(b c)+F_(c d). $
    #b([两种有共端点的双弦状态和全开状态都将一组点粘合。每个相邻间隙成为仅在公共节点接入的环。跨段出行的节省量逐段相加，同段出行只需比较环上的两个方向。因此相邻点对的变化量可相加，得],[The other two double states and the triple state each identify a connected group of sites. Each consecutive gap becomes a loop at the common node. Savings add along different segments, while points on one loop compare its two directions. Hence the changes add over consecutive pairs, giving])
    $ E_p (W) = 1/3+p(q^2 S+p q T+p^2 V). $
    #small[#b([形式化证明中，全开状态只需用已知的上界。下文同样只需要 $D$ 的上界。],[The formal comparison needs only the known upper bound for the triple state and the following bound for $D$.])]

    #pagebreak()
    #top(b([3　三条平行路径],[3　Three parallel paths]))
    #b([只开通交叉的两条弦，点 $a,c$ 合并为同一节点，$b,d$ 合并为另一节点。令],[When just the crossing pair opens, $a,c$ form one node and $b,d$ another. Set])
    $ X=a, quad Y=1-d, quad L=b-a, quad M=c-b, quad R=d-c. $
    #image("parallel.svg",width:95%)
    #small[#b([图 2　两条尾段与三条平行路径。图中的等号表示零距离识别。局部使用 $M$ 表示中间长度。],[Figure 2. Two tails and three parallel paths. Equalities mark zero-distance identifications. Locally $M$ denotes middle length.])]
    #v(8pt)
    #b([设两节点间存在费用至多 $s$ 的路线，且 $0≤s≤min(L,M,R)$。本文取 $s=L$，所以只在左间隙最短时使用上界。],[Suppose there is a route between the nodes of cost at most $s$, with $0≤s≤min(L,M,R)$. We take $s=L$ and apply the bound only when the left gap is shortest.])
    #sec(b([一个行积分],[A row integral]))
    #b([固定出发点，到一段长度为 $u$ 的路径两端的费用分别至多为 $A,B$，且 $|A-B|≤u$。从较优一端进入该段，积分可得],[Fix a source. Suppose the costs to the ends of a segment of length $u$ are bounded by $A,B$, with $|A-B|≤u$. Entering from the better end gives the integrated bound])
    $ J(u,A,B)=integral_0^u min(A+y,B+u-y) dif y $
    $ =u^2/4+u(A+B)/2-(A-B)^2/4. $
    #b([两条直线交于 $(u+B-A)/2$，故等式也适用于端点处相交的情形。],[The lines meet at $(u+B-A)/2$, including the endpoint cases.])
    #small[Lean · TentCost.Net.tent_bound]

    #pagebreak()
    #top(b([4　五段之间的积分上界],[4　Bounds for the five segments]))
    #b([按起终点所在段将单位正方形分为 25 个有向矩形。下表给出每个矩形的积分上界。$x,y$ 表示尾段长度，$u,v$ 表示平行路径长度。],[Partition the unit square into 25 ordered rectangles by the segments containing the two points. The table bounds one rectangle at a time. Here $x,y$ denote tail lengths and $u,v$ parallel path lengths.])
    #tab((1fr,1.84fr),[#b([所在段],[Locations])],[#b([一个方向的积分],[One ordered rectangle])],
      [#b([同一尾段],[Same tail])],[$x^3/3$],
      [#b([不同尾段],[Opposite tails])],[$x y ((x+y)/2+s)$],
      [#b([尾段与平行路径],[Tail and path])],[$x^2 u/2 + x J(u,0,s)$],
      [#b([同一平行路径],[Same path])],[$u^3/3-(u-s)^3/12$],
      [#b([不同平行路径],[Distinct paths])],[$u v (u+v)/4+u v s/2$ \ $-(u+v)s^2/4+s^3/6$])
    #b([前两项沿线直接积分或经两节点连接。第三项对尾段上的位置积分，到两节点的费用界为 $z,z+s$，其中 $z$ 是到连接点的距离。],[For tails use direct travel or connect the two nodes. For the third row the endpoint bounds are $z,z+s$ at distance $z$ from the attachment. Integrate over the tail.])
    #b([对长度为 $u$ 的平行路径上的出发点 $z$，取 $A=min(z,u-z+s)$，$B=min(u-z,z+s)$。若终点也在此路径，先在 $z$ 切开，所得上界为 $J(z,A,0)+J(u-z,0,B)$。若在另一条路径，直接用 $J(v,A,B)$。],[For a source at $z$ along a path of length $u$, set $A=min(z,u-z+s)$ and $B=min(u-z,z+s)$. For a target on the same path, split at $z$ and use $J(z,A,0)+J(u-z,0,B)$. For a different path use $J(v,A,B)$.])
    #b([两种情形均在 $(u-s)/2,(u+s)/2$ 处分段积分，即得最后两行。将表中各项按矩形求和，记为 $D^+$，则 $D≤D^+$。],[Both integrations split at $(u-s)/2,(u+s)/2$, giving the last two rows. Sum over all rectangles to obtain $D≤D^+$.])
    #small[Lean · Arms, BridgeCost, SideCost, Tiling, ThetaBound]

    #pagebreak()
    #top(b([5　移动内点的精确比较式],[5　A comparison for moving the inner sites]))
    #b([令 $C_p (W)$ 表示第 2 节括号内的归一化成本。以 $D^+$ 替换 $D$ 得上界 $C_p^+$。当 $c=1-b,d=1-a,3b≤1+a$ 时，该上界与第十四篇给出的精确公式相等。],[Write $C_p (W)$ for the normalized cost in parentheses in Section 2. Replacing $D$ by $D^+$ gives an upper bound $C_p^+$. For $c=1-b,d=1-a,3b≤1+a$, this bound coincides with the exact formula of Paper XIV.])
    #b([设 $a<b$。将 $b,c$ 同时左移 $t$，其中 $0<t<b-a$。此时左间隙缩至 $b-a-t$，是最短的间隙。记所得布局为 $W_t$，原布局为 $W_0$。定义],[Assume $a<b$. Move $b,c$ left by $0<t<b-a$. The new left gap $b-a-t$ is shortest. Write $W_t$ for the new layout and $W_0$ for the original. Define])
    $ z=1+a-3b, quad K=z^2+8a z+8a^2, $
    $ J_2=9a p^2-9a p+6a-23b p^2+27b p $
    $ -10b+9p^2-11p+6. $
    #b([将第 4 节表格的多项式代入并按 $t$ 收集同类项，得],[Substitute the table in Section 4 and collect powers of $t$.])
    #boxnote[$ C_p (W_0)-C_p^+ (W_t)=t/4 (p q K-t J_2+3p q t^2). $]
    #v(7pt)
    #b([这个等式的左端比较原布局的真实成本和新布局的上界。它给真实改进量提供下界。因 $0≤a≤b≤1/2$ 且 $0≤p≤1$，舍去负项可得 $J_2≤50$。],[The identity compares the old exact cost with an upper bound for the new cost. It bounds the actual improvement from below. Discarding negative terms gives $J_2≤50$ since $0≤a≤b≤1/2$ and $0≤p≤1$.])
    #b([线性项来自缩短最短间隙。仅比较对称子族中的间距变化，会漏掉这一改进方向。],[The linear term arises when the shortest gap shrinks. Restricting all variations to the symmetric family misses this direction.])
    #small[Lean · SkewCost.skew_bound, SkewDelta.skew_delta]

    #pagebreak()
    #top(b([6　排除整个对称交叉弦族],[6　Excluding the whole restricted family]))
    #b([固定 $0<p<1$。若 $a<b$ 且 $K>0$，取],[Fix $0<p<1$. If $a<b$ and $K>0$, choose])
    $ t=min((b-a)/2,p q K/100). $
    #b([故 $0<t<b-a$，$t J_2≤p q K/2$。第 5 节给出严格改进],[Then $0<t<b-a$ and $t J_2≤p q K/2$. Section 5 gives the strict improvement])
    $ E_p (W_0)-E_p (W_t) ≥ p^2 q K t/8 > 0. $
    #sec(b([两种例外情形],[Two exceptional cases]))
    #b([#tag[一、重合边。] 当 $a=b$ 时，三条弦重合。第十四篇的重合边引理对 $0<p≤1$ 有效。具体地，取 $u=p/20$，$v=a+2a^2$，用以下参数替换原参数。],[#tag[Coincident chords.] If $a=b$ all three chords coincide. The diagonal lemma of Paper XIV applies for $0<p≤1$. Put $u=p/20$, $v=a+2a^2$ and use])
    $ a'=a-6v u/7, quad b'=a+(1-2a)u-2v u/7. $
    #b([这是同族中成本严格更低的布局。相应三次式证书包含在本项目中。],[This strictly improves within the restricted family. Its polynomial certificate is included in the project.])
    #b([#tag[二、线性项为零。] 因 $a,z≥0$，$K=0$ 只可能在 $(a,b)=(0,1/3)$。将其改为 $(1/50,1/3)$。旧成本减新成本的归一化差在第 8 节所用二次基下的三个系数均大于 $0.009$，所以严格改进。],[#tag[Zero linear term.] Since $a,z≥0$, $K=0$ forces $(a,b)=(0,1/3)$. Replace it by $(1/50,1/3)$. On $[0,1]$ the three coefficients of the normalized improvement in the quadratic basis of Section 8 all exceed $0.009$.])
    #b([受限族紧，最小值可取。改进其最小点即得 $M(p)<B(p)$，重标号不改变结论。],[The restricted minimum is attained by compactness. Improving its minimizer proves $M(p)<B(p)$, independently of labelling.])
    #small[Lean · SkewDelta.escape, NoWide.no_wide, Global15.no_label_escape]

    #pagebreak()
    #top(b([7　同时击败两类布局],[7　Beating both families]))
    #b([记 $P=0.163550351077$，$N=0.18$，$U=0.222276269518$。记 $W_i=W(a_i,b_i,c_i,d_i)$，按下表取精确有理数。],[Put $P=0.163550351077$, $N=0.18$, $U=0.222276269518$. Take $W_i=W(a_i,b_i,c_i,d_i)$ with the exact coordinates below.])
    #tab((0.55fr,1fr,1fr,1fr,1fr),[$i$],[$a_i$],[$b_i$],[$c_i$],[$d_i$],
      [1],[.18637731904],[.25151382108],[.71519154090],[.82293328009],
      [2],[.182757],[.260376],[.704134],[.826207],
      [3],[.174771],[.281289],[.681191],[.832689])
    #b([#tag[定理 2]　这三个布局满足以下比较。严格不等号针对整个布局族的最小值。],[#tag[Theorem 2]　These three trials satisfy the following strict comparisons against family minima.])
    $ E_p (W_1)< min(H(p),B(p)) quad (P≤p≤N), $
    $ E_p (W_2)+p/20000 < min(H(p),B(p)) quad (N≤p≤U), $
    $ E_(1/4) (W_3)+153/10^6 < H(1/4), $
    $ E_(1/4) (W_3)+85/10^6 < B(1/4). $
    #sec(b([证明的分工],[Proof strategy]))
    #b([在第一段，先证明 $W_1$ 严格优于全部共端点布局。因 $N<1/5$，第十四篇的小概率定理给出 $H<B$。在第二段以及 $p=1/4$ 处，分别对两族给出下界证书。],[On the first interval we first beat all hubs. Since $N<1/5$, the small-probability theorem of Paper XIV gives $H<B$. For the second interval and at $p=1/4$, we certify lower bounds separately for both families.])
    #b([这些点是用于严格比较的候选点。证明不需要它们满足驻点方程。],[The coordinates are comparison witnesses. No stationarity or optimality assumption on them enters the proof.])
    #small[Lean · Trials, Comparisons15, Global15.early_beats_both]

    #pagebreak()
    #top(b([8　怎样覆盖整个参数区间],[8　Covering full probability intervals]))
    #b([对固定布局，归一化成本及第 5 节的上界都是 $p$ 的二次或更低次多项式。若 $F(p)=i+j p+k p^2$，令],[Fixed normalized costs and the bound of Section 5 have degree at most two in $p$. For $F(p)=i+j p+k p^2$ let])
    $ F[u,v]=i+j(u+v)/2+k u v. $
    #b([若 $p=(1-t)u+t v$ 且 $0≤t≤1$，则],[For $p=(1-t)u+t v$, $0≤t≤1$,])
    $ F(p)=(1-t)^2 F[u,u]+2t(1-t) F[u,v]+t^2 F[v,v]. $
    #b([因此对成本差减去指定裕度，只需逐一验证这三项为正。下表列出归一化裕度，需乘 $p$ 才是期望距离中的裕度。],[Subtract the desired margin from the cost difference and verify positivity at these three pairs. Multiply the normalized margins below by $p$ to get margins in expected distance.])
    #tab((1fr,1.35fr,1fr,1.5fr),[#b([布局],[Trial])],[#b([概率范围],[Range])],[#b([对手],[Rival])],[#b([归一化裕度],[Margin])],
    [$W_1$],[$[P,N]$],[$H$],[$0$],
    [$W_2$],[$[N,U]$],[$H,B$],[$1/20000$],
    [$W_3$],[$1/4$],[$H$],[$153/250000$],
    [$W_3$],[$1/4$],[$B$],[$17/50000$])
    #b([内侧共端点用第十三篇的结论处理。在 $0<p<0.38$ 上，等间距布局 $a=3/20$，$b=23/60$ 严格优于任一内侧共端点。每个试验上界加上对应的共端点裕度，仍小于该等间距成本，逐对直接代入即得。],[For inner hubs use Paper XIII. The equal-spacing layout $a=3/20$, $b=23/60$ beats all inner hubs for $0<p<0.38$. At each required pair, direct substitution puts the trial bound plus its hub margin below this equal-spacing cost.])
    #small[Lean · Trials.outer_interp, Trials.inner_interp, Trials.wide_interp]

    #pagebreak()
    #top(b([9　覆盖连续坐标的有理数证书],[9　Rational certificates over positions]))
    #b([在固定概率对上，记 $F$ 为对手的归一化成本减去候选上界及裕度。以下给出对每个可能位置同时证明 $F>0$ 的方法。],[At each probability pair let $F$ be the rival's normalized cost minus the trial upper bound and the margin. We certify $F>0$ for every possible position at once.])
    #sec(b([共端点在外侧],[Outer hubs]))
    #b([经反射和重标号后，令 $a≤x≤y≤z$，公共点为 $a$。各项系数是点对在开通点列中相邻的概率除以 $p$。归一化成本为],[After reflection and relabelling take $a≤x≤y≤z$ with hub $a$. Coefficients are probabilities of consecutive sites in the open list divided by $p$. The normalized cost is])
    $ F_(a x)+q F_(a y)+q^2 F_(a z)+p F_(x y)+p q F_(x z)+p F_(y z). $
    #b([用恒等式 $F_(i j)=T(i)-T(j)+V(j-i)$，其中 $T(t)=t^2-2t^3/3$，$V(t)=t^2/2-t^3/4$。利用 $T(t)+T(1-t)=1/3$，把三次项写为若干 $-w t^3$，$w≥0$。],[Use $F_(i j)=T(i)-T(j)+V(j-i)$ with $T(t)=t^2-2t^3/3$ and $V(t)=t^2/2-t^3/4$. The identity $T(t)+T(1-t)=1/3$ writes all cubic terms as $-w t^3$, $w≥0$.])
    #b([在 $x=1/2$ 处分域。变量 $t$ 是 $a,1-x,1-y,1-z$ 或间距。在每个域取上界 $D≥t$，减去 $w(D-t)(t-t_0)^2$，消去三次项。剩余二次式逐变量配方。],[Split at $x=1/2$. The variables are $a,1-x,1-y,1-z$ or gaps. For each bound $D≥t$, subtract $w(D-t)(t-t_0)^2$ to cancel the cubic term. Complete squares in the remaining quadratic.])
    #sec(b([对称交叉弦],[Symmetric crossing family]))
    #b([在顶点 $V_i=(0,0),(0,1/3),(1/2,1/2)$ 上取权重  $1+a-3b,3(b-a),2a$。将三次式在 $C$ 展开，二次型矩阵可写成 $(2D^2 F(C)+D^2 F(V_i))/6$ 的加权和。每项加上相同的一阶展开式，再配方。],[Use weights $1+a-3b,3(b-a),2a$ at $V_i=(0,0),(0,1/3),(1/2,1/2)$. Expand about $C$. The quadratic matrix is a weighted sum of $(2D^2 F(C)+D^2 F(V_i))/6$. Add the same first-order expansion to each term before completing squares.])
    #small[#raw("checks/basis.py") · #raw("checks/certify.py") · #raw("checks/audit.txt")]

    #pagebreak()
    #top(b([10　从证书到全局排除],[10　From certificates to global exclusions]))
    #b([第 9 节中的中心 $C$ 逐证书选定。对外侧共端点，$t_0$ 是 $t$ 在 $C$ 的值。例如 $(P,P)$ 处取],[Section 9 uses a rational center $C$ for each certificate. For outer hubs, $t_0$ is the value of $t$ at $C$. At $(P,P)$ we use])
    $ C=10^(-11) (20361268074,71295885059,78991621273,84749069443). $
    #b([所有中心由附录程序 #raw("certify.py") 中的 #raw("specs") 给出。验证的恒等式均为],[All centers appear in #raw("specs") in the accompanying #raw("certify.py"). Each verified identity has the form])
    $ F=r+sum_i w_i ell_i L_i^2, quad r>0, quad w_i≥0, quad ell_i≥0. $
    #b([其中 $L_i,ell_i$ 为仿射函数，$ell_i$ 在相应域中非负。$(P,P)$ 处分域所得的两个余项 $r$ 均约为 $2.612 times 10^(-15)$。如此小的余项要求严格控制误差。这里直接核验有理数恒等式与正性。第 8 节的插值由此证明定理 2。],[The affine factors $ell_i$ are nonnegative on the respective domains and $L_i$ are affine. At $(P,P)$ both remainders are about $2.612 times 10^(-15)$. With such little slack, we verify the identities and their signs over the rationals. Section 8 now gives Theorem 2.])
    #sec(b([定理 1 的证明续],[Completing Theorem 1]))
    #b([第十四篇给出 $0.222276269517<theta<U$。故 $theta/20000>11/10^6$，定理 2 给出交点处的差距。对于 $P≤p≤U$，有 $M(p)<H(p)$。对于 $U<p<1$，由第十四篇有 $M(p)≤B(p)<H(p)$。],[Paper XIV gives $0.222276269517<theta<U$. Hence $theta/20000>11/10^6$ and Theorem 2 gives the claimed gap there. For $P≤p≤U$ we have $M(p)<H(p)$. For $U<p<1$, Paper XIV gives $M(p)≤B(p)<H(p)$.])
    #b([结合前文已证的最后一个共端点最优概率存在且至少为 $5 times 10^(-8)$，得 $rho<P$。第 6 节处理了 $B$，证毕。],[The last optimal-hub probability exists and is at least $5 times 10^(-8)$ by earlier work. Thus $rho<P$. Section 6 handles $B$, completing the proof.])
    #small[Lean · Comparisons15, Global15, SkewMain.interval_outside15]

    #pagebreak()
    #top(b([11　从区间到有限路径],[11　From an interval to a finite path]))
    #b([路径顶点为 $0,…,n-1$，增添三个互异的非邻接点对。路径边与开通的捷径均计一步。取两个独立均匀顶点，计入相同顶点。以 $G_p (v)$ 表示期望步数除以 $n$，$D(v)$ 表示将每个端点 $i$ 画在 $i/n$ 的连续布局。],[On vertices $0,…,n-1$ choose three distinct nonedges. Each path edge and each open shortcut costs one hop. Sample two vertices independently and uniformly, allowing equality. Write $G_p (v)$ for expected hops divided by $n$ and $D(v)$ for the continuous drawing at coordinates $i/n$.])
    #b([由格点积分和端点扰动界，对最大端点位移 $delta$ 有],[The grid and perturbation estimates, with maximum endpoint displacement $delta$, give])
    $ E_p (D(v))-1/n ≤ G_p (v) ≤ E_p (D(v))+(1+3p)/n, $
    $ abs(E_p (u)-E_p (u'))≤6p delta. $
    #b([第一式中，每个起终点取左格点的平均误差为 $1/(2n)$。沿简单最短路每条开通弦至多使用一次，期望有 $3p$ 条开通，故新增步长至多 $3p/n$。移动每条弦的两个端点最多增加 $2delta$，给出第二式。],[Each sampled point moves by $1/(2n)$ on average under left rounding. A simple shortest route uses each open chord at most once. The mean number open is $3p$, so extra tolls cost at most $3p/n$. Moving the ends costs at most $2delta$ per chord, giving the second estimate.])
    #sec(b([保留三个不同的非邻接点对],[Preserving three distinct nonedges]))
    #b([对 $W_2,W_3$ 有 $d≤0.9$，三个间距均至少为 $1/20$。当 $n≥100$，取顶点 $floor(n x+1/2)$ 后仍在范围内，相邻坐标的下标差至少为 4。故取整合法，且 $delta≤1/(2n)$。],[For $W_2,W_3$, $d≤0.9$ and each gap is at least $1/20$. If $n≥100$, the indices $floor(n x+1/2)$ are in range and successive indices differ by at least four. This gives a legal plan with $delta≤1/(2n)$.])
    #b([若 $v$ 的 $G_p$ 不超过最优值加 $epsilon$，与取整后的 $W$ 比较即得],[Compare any plan $v$ within $epsilon$ of optimal in $G_p$ to the rounded trial $W$. Then])
    $ E_p (D(v))≤E_p (W)+(2+6p)/n+epsilon. $
    #small[Lean · Energy, Rounding15, GridTransfer.improved_rounding]


    #pagebreak()
    #top(b([12　有限路径上的充分条件],[12　Sufficient finite sizes]))
    #b([共端点布局画到区间上仍有共端点。有限路径上的对称交叉弦族由 $W(i,j,k,l)$ 给出，允许重标号，其中],[Drawing a hub preserves its common vertex. The finite symmetric family consists of relabellings of $W(i,j,k,l)$ with])
    $ 0≤i≤j≤k≤l<n, quad i+l=j+k=n-1, quad j-i≤k-j. $
    #b([画在左格点上时，对称中心向左偏了 $1/(2n)$。将全部端点右移这个量，便得到第 1 节的对称族成员，费用最多增加 $3p/n$。],[The left-grid drawing has its center displaced by $1/(2n)$ to the left. Shift all sites right by this amount. The result lies in the family of Section 1 at additional cost at most $3p/n$.])
    #sec(b([定理 3　有限路径排除界],[Theorem 3　Finite exclusions]))
    #b([当 $n≥100$，若表中误差加上 $epsilon$ 不超过对应裕度，则该行中的布局族没有 $epsilon$ 近优解。最后一列给出 $epsilon=0$ 时充分的 $n$ 下界。],[For $n≥100$, if the error plus $epsilon$ is at most the margin, no $epsilon$-optimal plan belongs to the indicated family. The last column suffices for $epsilon=0$.])
    #tab((1fr,0.74fr,1.3fr,1.2fr,1fr),[$p$],[#b([族],[Family])],[#b([误差],[Error])],[#b([裕度],[Margin])],[$n≥$],
      [$1/4$],[$H$],[$(2+6p)/n$],[$153/10^6$],[22876],
      [$1/4$],[$B$],[$(2+9p)/n$],[$85/10^6$],[50000],
      [$[N,U]$],[$H,B$],[$(2+9p)/n$],[$p/20000$],[402223])
    #b([证明。结合第 11 节、上述平移和定理 2，若仍在相应族内，连续成本就同时严格大于且不超过试验成本加裕度，矛盾。前两行分别用 $3.5$ 和 $4.25$ 除以裕度再向上取整。最后一行取 $20000(2/p+9)$ 在 $p=N$ 处的最大值再向上取整。],[Proof. Section 11 and the shift bound would give a continuous family member costing at most the trial plus the margin, contradicting Theorem 2. Divide $3.5$ and $4.25$ by the first two margins and round up. For the last row round up the maximum of $20000(2/p+9)$, attained at $N$.])
    #small[#b([这些数值只保证排除成立，最小充分规模仍未知。],[The smallest sufficient sizes remain unknown.]) \
      Lean · GridShape.centered15, GridTransfer, Finite15]

    #pagebreak()
    #top(b([13　形式化证明与复算],[13　Proofs and independent checks]))
    #b([从项目目录运行下列命令。前两行使用 Lean 与 Mathlib 4.19.0 和 Python 3.11，第三行另需 SymPy。],[Run these commands in the project directory with Lean and Mathlib 4.19.0 and Python 3.11. The last command also needs SymPy.])
    #small[
      #raw("lake exe cache get") \
      #raw("lake env python3 verify.py --jobs 2") \
      #raw("python3 -B checks/audit.py")
    ]
    #sec(b([证明索引],[Proof index]))
    #tab((1fr,1.4fr),[#b([模块],[Module])],[#b([选列定理],[Selected theorems])],
      [ThetaBound, SkewCost],[Net.theta, skew_bound],
      [SkewDelta, NoWide],[skew_delta, escape, no_wide],
      [Global15],[after15, at_old_switch, new_last_hub],
      [GridTransfer],[improved_rounding],
      [Finite15],[finite_window_exact, quarter_vertex_hub15, quarter_vertex_wide15],
      [SkewMain],[interval_outside15])
    #b([本项目含第十四篇的 107 个模块和新增的 28 个模块。核验程序检查所有模块，报告 274 次公理依赖，含重复检查。仅出现 #raw("propext")、#raw("Classical.choice") 和 #raw("Quot.sound")。],[The project contains 107 modules from Paper XIV and 28 additions. The checker builds all modules and records 274 axiom reports, including repeated checks. Only #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound") occur.])
    #sec(b([两项复算],[Two cross-checks]))
    #b([程序重建并比对 11 个证书模块。另用有理数多边形裁剪，对各开通状态独立积分。在坐标为 $i/6$ 且左间隙最短的全部 105 种有序四点组合上，取 $p=1/3$，计算值与上界完全一致。另检查六组候选参数及两次扰动。样例用于发现实现错误，区间结论由 Lean 证明。],[The audit reconstructs and compares 11 certificate modules. A separate algorithm integrates the open states by rational polygon clipping. At $p=1/3$ the bound matches exactly on all 105 ordered quadruples on the $i/6$ grid with left gap shortest. Six trial settings and two perturbations are also checked. These samples test the implementation. Lean proves the interval results.])

    #pagebreak()
    #top(b([14　尚未解决的部分],[14　What remains open]))
    #b([本文排除了整个受限对称族，并给出共端点布局最后一次可能最优的严格上界。受限族内部仍然可以有最优点。允许非对称扰动后，仍可进一步降低成本。],[We excluded the restricted symmetric family and obtained a strict upper bound for the last optimal hub. The restricted problem still has minimizers. They admit improvements when asymmetric variations are allowed.])
    #sec(b([下一步的问题],[Next questions]))
    #b([#tag[一、全局下界。] 将所有六个端点排序，按弦的连接方式和端点重合情况分类。要证明 $rho$ 的新下界，需找出某个更大的 $p$，证明一个共端点布局至少与全部这些情形一样好。],[#tag[1. Global lower bound.] Order all six endpoints and separate the possible pairings and coincidences. To raise the lower bound for $rho$, one must exhibit a larger $p$ and a hub at least as good as every such case.])
    #b([#tag[二、四点是否足够。] 第 7 节的三个例子均使用四点。允许将共用的点分裂后，还能否下降？本文没有排除其余对称族，也没有判定全局最优布局需要几个不同的点。],[#tag[2. Are four sites enough?] The three trials of Section 7 use four sites. Can one improve by splitting shared sites? We have not ruled out other symmetric families or classified the number of sites required by global minimizers.])
    #sec(b([本系列中使用的结果],[Earlier results in this series]))
    #small[
      1. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/c7f12f6a18ba94947a8ceef8d4e687f68c43258f/continuum")[Z. Zhang. Continuum limits and re-entry of optimal shortcut layouts on paths. IX (2026). ↗]
      2. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/93bf66cd31b1ed6ab9ccc42098a07bca4c80ca73/hubgap")[Z. Zhang. When do three stochastic shortcuts lose their common endpoint? XIII (2026). ↗]
      3. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/cff16e2eb56dcfbb73b81ff0ec54bad51ebde6fe/braids")[Z. Zhang. A single switch between hub and crossing layouts for three stochastic shortcuts. XIV (2026). ↗]
    ]
    #v(6pt)
    #boxnote[#small[#b([Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、复算、制图和双语写作。本文是未经同行评审的研究工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, computation, diagrams and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.])]]
  ]

}
