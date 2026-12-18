#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([固定开通概率总和时三条随机捷径的最优距离极值],[Extremes of the optimal distance \ for three stochastic shortcuts \ with a fixed probability budget])
  set document(title:if zh {"固定开通概率总和时三条随机捷径的最优距离极值"} else {"Extremes of the optimal distance for three stochastic shortcuts with a fixed probability budget"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXXV  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 18 日],[WORKING MANUSCRIPT   /   18 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(15.5pt,15.4pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(1.17em,1.0em),justify:true,spacing:1.08em)
  show math.equation.where(block:true): set block(above:1.12em,below:1.12em)
  let sub(c,e)=block(above:18pt,below:12pt,inset:(top:6pt,bottom:4pt),sans(b(c,e),sz:12.7pt))
  let top(i,c,e) = block(above:0pt,below:19pt, [#sans(i,sz:17pt)#h(12pt)#sans(b(c,e),sz:17.4pt,color:deep)])
  let boxy(it)=block(width:100%,fill:rgb("#edf6f5"),stroke:(left:2.4pt+teal),inset:(x:12pt,y:10pt),above:12pt,below:12pt,it)
  let tab(n,..items) = block(width:100%,above:12pt,below:12pt,{
    set text(size:b(13pt,13pt))
    table(columns:n,inset:9pt,align:center+horizon,stroke:(x,y)=>(bottom:.45pt+linecol),fill:(x,y)=>if y==0 {rgb("#e1f0ee")},..items)
  })
  let note(body)=block(above:7pt,below:10pt,inset:(top:7pt),text(size:b(12.6pt,12.8pt),fill:teal,body))
  let code(body)=text(font:"DejaVu Sans Mono",size:11.1pt,fill:teal,body)
  let repo="https://github.com/zzj1108/stochastic-shortcuts-on-a-path/"
  let prior(n)=link(repo+"blob/main/papers/"+n+".md",text(fill:teal,b([第 #n 篇],[Paper #n])))
  [
  #sans(b([组合数学  /  网络优化   ·   第 35 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 35]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
  #b([在单位路径上，三条免费捷径独立开通。先给定开通概率，再优化所有端点，使两独立均匀点之间的平均最短距离最小。固定概率总和 $0<s<=1$ 后，哪种分配最有利？我们证明，集中于一条边时该最优距离最小，均分时最大。两个极值都有严格的等号判据和显式差距界。],[Three free shortcuts on the unit interval open independently. For given opening probabilities, optimize all endpoints to minimize mean shortest distance between two uniform independent points. For a fixed sum $0<s<=1$, which allocation works best? Concentration on one edge minimizes the optimized distance, while equal allocation maximizes it. We prove both equality criteria and quantitative gaps.])
  #align(center,image("budget.svg",width:97%))
  #note(b([图 1　固定概率总和的三角形。三个绿色顶点给出最小值，橙色重心给出唯一最大值。内部网格只表示概率刻度。],[Figure 1. The fixed-sum triangle. The three green vertices attain the minimum and the orange centroid is the unique maximum. Grid lines only mark probability increments.]))
  #boxy[#b([两个极值之间至少相差 $s^2/60$。即使对每一种概率分配都允许重新布置捷径，这个差距仍然成立。],[The two extremes differ by at least $s^2/60$, even when the layout is optimized separately for every allocation.])]
  #pagebreak()
  #top([1],[先优化布局，再比较概率分配],[Optimizing before comparing allocations])
  #b([每个布局 $u$ 由三对带编号的端点构成。允许边退化、重合和重复。沿单位区间移动按长度计费，开通的捷径可双向免费使用。令 $D_S (u)$ 表示恰有 $S$ 开通时两个独立均匀点之间的平均最短距离。设 $I={0,1,2}$，定义],[A layout $u$ consists of three labelled endpoint pairs. Repetitions, coincident endpoints and loops are allowed. Walking on the unit interval costs length and each open shortcut is free in both directions. Let $D_S (u)$ be mean shortest distance between two independent uniform points with exactly $S$ open. For $I={0,1,2}$ define])
  $ F_u (p)=sum_(S subset.eq I) D_S (u) ∏_(i in S) p_i ∏_(i in I∖S) (1-p_i), quad V(p)=min_u F_u (p). $
  #b([给定 $p=(x,y,z)>=0$，设 $s=x+y+z<=1$。令 $r=s/3$，$c=(s,0,0)$，$b=(r,r,r)$，并引入两个非负量],[For $p=(x,y,z)>=0$ let $s=x+y+z<=1$. Put $r=s/3$, $c=(s,0,0)$ and $b=(r,r,r)$. We use two nonnegative quantities])
  $ E=x y+x z+y z, quad P=3r^2-E, $
  $ 6P=(x-y)^2+(y-z)^2+(x-z)^2. $
  #sub([定理　两个全局极值],[Theorem. Both global extremes])
  #boxy[
  $ V(c)+E/20 <= V(p) <= V(b)-P/300, $
  $ V(c)=(1-(sqrt(2)-1)s)/3. $]
  #b([当 $s>0$ 时，$V(p)=V(c)$ 当且仅当恰有一个概率非零。$V(p)=V(b)$ 当且仅当三条概率相等。当 $s=0$ 时，唯一分配同时取得两个极值。],[For $s>0$, equality $V(p)=V(c)$ holds exactly when one rate is positive. Equality $V(p)=V(b)$ holds exactly when all rates coincide. For $s=0$ the only allocation attains both extremes.])
  #pagebreak()
  #top([2],[集中分配的精确成本],[The exact cost of concentration])
  #b([没有捷径时平均距离为 $1/3$。设 $m$ 为只开通一条捷径时的最小平均距离。对端点 $a<=b$，令 $l=b-a$。沿路径积分给出],[With no shortcut the mean distance is $1/3$. Write $m$ for its minimum with one shortcut open. For endpoints $a<=b$ set $l=b-a$. Integration along the path gives])
  $ D_(a b)=1/3-l(1-l)/2-l^3/12+l(a+b-1)^2/2. $
  #b([固定长度时令 $a+b=1$。剩余单变量函数的导数为 $-1/2+l-l^2/4$，故最优长度为 $2-sqrt(2)$。代入得到],[At fixed length take $a+b=1$. The remaining derivative is $-1/2+l-l^2/4$, giving the optimal length $2-sqrt(2)$. Substitution yields])
  $ m=(2-sqrt(2))/3<=.196, quad V(c)=(1-s)/3+s m. $
  #sub([按开通条数估计],[A bound for each number of open edges])
  #b([令 $N$ 表示实际开通条数。由 #prior("17") 的确定性距离下界，两条边开通时平均距离至少为 $.14155$，三条边开通时至少为 $.07674$。这些下界允许端点重合。下表逐项比较。],[Let $N$ count the open shortcuts. The deterministic estimates of #prior("17") give at least $.14155$ for two open shortcuts and $.07674$ for three, including coincident endpoints. Compare the bounds row by row.])
  #tab((.5fr,1.3fr,2.1fr),[$N$],b([已知下界],[Known bound]),b([取期望所用下界],[Bound used in expectation]),
  [0],[$1/3$],[$1/3$],[1],[$m$],[$m$],[2],[$.14155$],[$2m-1/3+1/20$],[3],[$.07674$],[$3m-2/3+3/20$])
  #b([右列为 $1/3+N(m-1/3)+binom(N,2)/20$。独立性给出 $bb(E) N=s$ 和 $bb(E) binom(N,2)=E$。对任意布局取期望再最小化，即得定理左侧。],[The right column equals $1/3+N(m-1/3)+binom(N,2)/20$. Independence gives $bb(E) N=s$ and $bb(E) binom(N,2)=E$. Take expectations for each layout and then minimize to get the lower bound.])
  #pagebreak()
  #top([3],[固定均分时的最优布局],[Freezing an optimizer at equal rates])
  #b([现设 $s>0$。布局空间紧致，成本连续，故可取一个在均分概率 $b$ 时最优的布局 $u$。记 $S,T,U$ 分别为该布局单开、双开、全开各状态的成本之和。定义],[Suppose $s>0$. Compactness and continuity give a minimizing layout $u$ at equal rates $b$. Let $S,T,U$ denote its sums of one-, two- and three-open state costs. Set])
  $ A=1/3-2S/3+T/3, quad B=U-T+S-1/3. $
  #sub([六种安排的平均值],[Average over six assignments])
  #b([把同一个概率向量的三项按全部六种排列分配给 $u$，即使有相等项也保留重数。每一项成本均不低于 $V(p)$，因为交换布局标签可以抵消概率的置换。设平均成本为 $bar(F)$。],[Assign the three rates to $u$ in all six orders, retaining multiplicities even when rates coincide. Each cost is at least $V(p)$ because relabelling the layout cancels a permutation of the rates. Write $bar(F)$ for the average cost.])
  $ bar(F)=1/3+(S/3-1/3)s+A E+B x y z. $
  #b([例如，每个单开成本的平均权重为 $(s-2E+3x y z)/3$，每个双开成本的平均权重为 $(E-3x y z)/3$。均分概率时所有排列相同，平均值等于 $V(b)$。令 $H=r^3-x y z$，相减得到],[For instance, each single-open cost has average weight $(s-2E+3x y z)/3$ and each pair has weight $(E-3x y z)/3$. At equal rates all orders coincide and the average is $V(b)$. With $H=r^3-x y z$, subtraction gives])
  #boxy[$ V(b)-V(p)>=V(b)-bar(F)=A P+B H. $]
  #b([这一步只需要知道 $u$ 在均分时最优。实际计算偏离均分后的最优坐标并非证明的先决条件。],[The argument requires optimality of $u$ only at the equal allocation. The sites after the rates separate can remain unknown.])
  #pagebreak()
  #top([4],[控制三次项],[Controlling the cubic term])
  #b([第 3 节的三次项系数 $B$ 未预设符号。以下不等式将 $H$ 与衡量偏离均分程度的 $P$ 联系起来。],[We have imposed no sign condition on the cubic coefficient $B$. The following inequality relates $H$ to the deviation $P$ from equal allocation.])
  #boxy[$ 0<=H<=4s P/9<=4P/9. $]
  #sub([左侧不等式],[Lower bound])
  #b([可直接使用算术平均与几何平均不等式。为便于复算，也给出形式化证明采用的多项式恒等式，令 $w=(y+z)/2$。],[The arithmetic–geometric mean inequality suffices. For reproducibility we also give the polynomial identity used in the formal proof, with $w=(y+z)/2$.])
  $ 27H=(x-w)^2(x+8w)+27x(y-z)^2/4. $
  #sub([右侧不等式],[Upper bound])
  #b([将三项从小到大排列为 $x<=y<=z$。由三次舒尔不等式的下列分解可得],[Sort the entries so $x<=y<=z$. Use the following factorization of Schur's degree-three inequality.])
  $ 4s P-9H &=s^3-4s E+9x y z \
    &=(z-y)^2(z+y-x)+x(y-x)(z-x)>=0. $
  #b([由于 $s<=1$ 且 $P>=0$，上界得证。现在可把目标写成两个非负权重的线性组合，即使 $P=0$ 也无需除法。],[As $s<=1$ and $P>=0$, this proves the bound. We can now use two nonnegative weights, avoiding division even if $P=0$.])
  $ A P+B H=A (P-9H/4)+(A+4B/9) 9H/4. $
  #b([两权重之和是 $P$。只需给出 $A$ 与 $A+4B/9$ 的共同正下界。],[The weights sum to $P$. It remains to find a common positive lower bound for $A$ and $A+4B/9$.])
  #pagebreak()
  #top([5],[约束均分布局的状态成本],[Bounding the state costs at equal rates])
  #b([开通更多捷径不会增加距离。依次用双开状态 $01,02,12$ 与单开状态 $0,2,1$ 比较，得 $T<=S$。另由 #prior("17") 的确定性下界，],[Opening an additional edge cannot increase distance. Compare pairs $01,02,12$ with singletons $0,2,1$, respectively, to get $T<=S$. By the deterministic bounds in #prior("17"),])
  $ T>=3(.14155), quad U>=.07674. $
  #sub([一个固定的比较布局],[One fixed competitor])
  #b([取四点如下，边为 $a c,a d,b d$。这是第 17 篇的比较布局。代入各状态成本公式给出三个有理上界。],[Take the following four sites with edges $a c,a d,b d$. For this competitor from Paper 17, exact evaluation of the state formulas gives three rational upper bounds.])
  $ (a,b,c,d)=10^(-6)(174771,281289,681191,832689), $
  $ S_*<=.59914, quad T_*<=.49181, quad U_*<=.13181. $
  #b([令 $t=r/(1-r)$。均分时，减去共同的空状态成本并除以正数 $r(1-r)^2$，由 $u$ 最优得],[Put $t=r/(1-r)$. Subtract the common empty-state term and divide by $r(1-r)^2>0$. Optimality of $u$ implies])
  $ S+t T+t^2 U<=S_*+t T_*+t^2 U_*. $
  #b([因 $0<t<=1/2$，由上式得到],[Since $0<t<=1/2$, it follows that])
  $ S<=.59914+.06716t+.05507t^2<=.64649. $
  #b([结合本节开头的不等式并消去 $S,T,U$ 可得],[Combining these bounds with the opening inequalities gives])
  $ A &>= 1/3-2(.64649)/3+.14155>1/300, \
  A+4B/9 &=5/27-2S/9-T/9+4U/9 \
  &>=5/27-.64649/3+4(.07674)/9>1/300. $
  #pagebreak()
  #top([6],[等号条件和极差],[Equality and separation])
  #b([第 4 节的两个权重均非负，且第 5 节的两个系数都有同一个下界。由第 3 节，],[The two weights in Section 4 are nonnegative, and the coefficients in Section 5 share a lower bound. Section 3 yields])
  $ V(b)-V(p)>=A P+B H>=P/300. $
  #b([若 $V(p)=V(b)$，则 $P=0$，从平方和表示可知 $x=y=z$。反之，均分时显然取到该值。另一方面，第 2 节说明若 $V(p)=V(c)$ 则 $E=0$。由于概率非负，这等价于至多一条概率为正。这样的分配通过置换得到 $c$，故充分性也成立。零预算时直接成立。定理得证。],[If $V(p)=V(b)$, then $P=0$, hence $x=y=z$ by the sum of squares. Conversely, equality holds at the balanced point. Section 2 shows that $V(p)=V(c)$ forces $E=0$. With nonnegative rates this is equivalent to at most one positive entry. Such an allocation is a permutation of $c$, proving sufficiency. Zero budget is immediate. This completes the proof.])
  #sub([推论　两种分配相差多远],[Corollary. How far apart are the extremes?])
  #b([在均分时 $E=s^2/3$。把它代入定理中的下界，得到],[At the equal allocation $E=s^2/3$. Inserting this into the lower bound gives])
  #boxy[$ V(b)-V(c)>=s^2/60. $]
  #b([例如，$s=3/4$ 时均分点是 #prior("18") 的 $(1/4,1/4,1/4)$。即使在均分下重新优化所有站点，它的平均距离也至少比集中方案多 $3/320$。此值是差距下界。],[For $s=3/4$, the balanced point is $(1/4,1/4,1/4)$ from #prior("18"). Even after reoptimizing every endpoint at that allocation, its expected distance exceeds the concentrated optimum by at least $3/320$. This number bounds the gap from below.])
  #note(b([结论比较给定总和下的两个极端。不能据此断定从任一分配向另一分配转移部分概率时，最优值一定单调。],[The comparison concerns the extremes at fixed sum. It does not settle monotonicity under every intermediate transfer of probability.]))
  #pagebreak()
  #top([7],[核验、适用范围与复现],[Verification and scope])
  #b([本定理在 $0<=s<=1$ 的全部概率分配上成立，包括三角形边界。独立开通允许多条捷径同时可用。若改成每次只许一条边开通，概率权重就会变化。本篇没有处理相依开通或 $s>1$ 的情形。],[The theorem covers every allocation with $0<=s<=1$, including the boundary. Independence permits several edges to open together. Allowing only one edge to open at a time would change the state weights. Dependence and budgets above one are outside the result.])
  #sub([Lean 4.19.0 与 Mathlib],[Lean 4.19.0 and Mathlib])
  #b([入口为 #code([AllocationMain.lean])。主声明 #code([fixed_budget]) 位于 #code([LimitPath.Budget35]) 中。],[Start at #code([AllocationMain.lean]). The theorem #code([fixed_budget]) is in #code([LimitPath.Budget35]).])
  #tab((1fr,1.5fr),b([文件],[Module]),b([主要内容],[Key results]),
  code([Budget35]),b([两种偏差与舒尔不等式],[Two deviations and Schur's inequality]),
  code([Lower35]),b([逐状态下界和集中等号条件],[State bounds and equality at concentration]),
  code([Upper35]),b([六排列平均及系数正下界],[Symmetrization and positive coefficients]),
  code([AllocationMain]),b([极值、精确最小值与极差下界],[Extrema, exact minimum and range bound]))
  #b([核验记录覆盖 229 个模块，其中 225 个沿用第 33 篇相同依赖的记录。425 条公理报告涉及 388 个不同声明，均仅使用标准公理。独立复算在三种布局与 455 组三概率上用精确有理数核对 1365 个排列平均恒等式。全称证明不依赖抽样。],[The log covers 229 modules, including 225 unchanged dependencies from Paper 33. Its 425 axiom reports cover 388 distinct declarations using only standard axioms. Independent rational calculations test 1365 averaging identities on three layouts and 455 probability triples. The proof is independent of these samples.])
  #note(b([Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化、复算与双语写作。工作稿未经同行评审，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization, checks and bilingual drafting. Unrefereed working manuscript with no priority claim.]))

  ]
}
