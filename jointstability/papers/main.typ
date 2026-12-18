#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([独立随机捷径的概率与位置联合稳定性],[Joint stability of rates and positions for independent shortcuts])
  set document(title:if zh {"独立随机捷径的概率与位置联合稳定性"} else {"Joint stability of rates and positions for independent shortcuts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XLII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 42 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 42]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([#prior("38") 证明了开通概率应当集中。若一个布局接近最优，它的概率和端点分别能偏离多少？对任意有限条捷径，我们给出一个同时必要且充分的估计。],[#prior("38") proves that rates should concentrate. How far can the rates and endpoints of a near-minimizer drift? We give a two-sided estimate uniform over every finite number of chords.])
#sub([定理　联合稳定性],[Theorem　Joint stability])
#b([在单位区间上预放可重合的免费双向边 $e_i=(a_i,b_i)$，$0<=a_i<=b_i<=1$，独立开通概率为 $p_i$，$s=sum_i p_i<=1$。$J$ 对开通状态及两独立均匀点的最短距离取平均。令 $e_*$ 为居中、长度 $tau=2-sqrt(2)$ 的边。],[Choose possibly coincident free bidirectional chords $e_i=(a_i,b_i)$ on the unit interval with $0<=a_i<=b_i<=1$. They open independently at rates $p_i$ with $s=sum_i p_i<=1$. Let $J$ average shortest distance over states and two independent uniform points. The centered chord $e_*$ has length $tau=2-sqrt(2)$.])
$ r_i=norm(e_i-e_*)_1, quad W=sum_i p_i r_i^2, quad Q=sum_(i<j)p_i p_j. $
#boxy[$ W/120+Q/90 <= J-((1-s)/3+s tau/3) <= W+Q/3. $]
#b([于是最优损失趋零等价于 $W,Q$ 同时趋零，边数可以变化。],[Thus excess tends to zero exactly when both $W$ and $Q$ vanish in the limit, even with varying counts.])
#pagebreak()
#top([1],[逐状态的双向控制],[Two bounds for each open set])
#b([记 $N$ 为开通数，$X=max(N-1,0)$，$R$ 为开通边的 $r_i^2$ 之和，$m=tau/3$。从状态距离 $D$ 减去直线 $L(N)=1/3+N(m-1/3)$。我们证明],[Write $N$ for the open count, $X=max(N-1,0)$, $R$ for the sum of $r_i^2$ over open labels and $m=tau/3$. Subtract the line $L(N)=1/3+N(m-1/3)$ from the state distance $D$. We claim])
$ R/120+X/60<=D-L(N)<=R+X/3. $
#b([空集取等。恰开一条 $(a,b)$ 时，记 $l=b-a$。其偏差 $r=max(|l-tau|,|a+b-1|)<=1$。单边定理 #code[coercive] 给出下界 $r^2/8$，上界来自],[For the empty set both sides vanish. With just $(a,b)$ open put $l=b-a$. Its error $r=max(|l-tau|,|a+b-1|)$ is at most one. The one-edge theorem #code[coercive] gives a lower bound $r^2/8$. For the upper bound use])
$ D-m=(l-tau)^2(6-l-2tau)/12+l(a+b-1)^2/2<=r^2. $
#b([若 $N>=2$，则 $R<=N<=2X$。由 #prior("38")，$D-L(N)>=X/30$，足以覆盖两项。另一方面 $D<=1/3$，且 $N m>=1/3$，所以 $D-L(N)<=X/3$。],[For $N>=2$, we have $R<=N<=2X$. The bound $D-L(N)>=X/30$ from #prior("38") covers both terms. Conversely $D<=1/3$ and $N m>=1/3$, whence $D-L(N)<=X/3$.])
#pagebreak()
#top([2],[取期望及几何含义],[Expectation and interpretation])
#b([有 $E R=W$ 和 $E N=s$。独立性给出 $E X=s-1+product_i(1-p_i)$。由 #prior("38") 的碰撞界及 $X<=N(N-1)/2$，],[We have $E R=W$ and $E N=s$. Independence yields $E X=s-1+product_i(1-p_i)$. The overlap bound in #prior("38") and $X<=N(N-1)/2$ imply])
$ 2Q/3<=(1-s/3)Q<=E X<=Q. $
#b([代入第 1 节即得主定理。若损失至多 $epsilon$，取任意 $delta>0$，则偏差至少为 $delta$ 的边所占预算满足],[Substitution proves the theorem. If excess is at most $epsilon$, the budget on chords at error at least $delta>0$ satisfies])
#boxy[$ sum_(i:r_i>=delta)p_i<=120epsilon/delta^2. $]
#b([例如把一个固定的正预算分成 $s-h,h$，都置于最优位置，此时 $W=0$，精确损失为 $(1/3-m)(s-h)h$。若预算只给一条边，则 $Q=0$，损失的量级为 $W$。两个量都不能省略。],[For example, split a fixed positive budget into $s-h,h$ and place both at the optimal chord. Here $W=0$ and the exact loss is $(1/3-m)(s-h)h$. With one funded chord $Q=0$ and the loss is of order $W$. Both terms are needed.])
#note(b([Lean 4.19.0 中 #code[Joint42.states] 证明逐状态估计，#code[Joint42.stability] 证明主定理。],[Lean 4.19.0 checks the state inequality in #code[Joint42.states] and the main result in #code[Joint42.stability].]))
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
