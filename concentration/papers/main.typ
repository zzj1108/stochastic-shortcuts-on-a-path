#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([任意条独立随机捷径的预算集中定理],[Budget concentration for any finite number of independent shortcuts])
  set document(title:if zh {"任意条独立随机捷径的预算集中定理"} else {"Budget concentration for any finite number of independent shortcuts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXXVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 38 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 38]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
  #b([在单位区间上预先放置 $k$ 条免费双向捷径，独立地以概率 $p_i$ 开通。端点可重合。两独立均匀点间的平均最短距离记作 $J$，包括对开通状态的期望。我们证明，单位预算内最有利的分配对任意正整数 $k$ 都相同。],[Place $k$ free bidirectional shortcuts on the unit interval before they open independently at rates $p_i$. Endpoints may coincide. Let $J$ denote mean shortest distance between two independent uniform points, averaged also over activations. The best allocation within unit budget is the same for every positive integer $k$.])
  #sub([定理 1　与条数无关的差距],[Theorem 1　A dimension-free gap])
  $ s=sum_i p_i <=1, quad Q=sum_(i<j) p_i p_j, quad m=(2-sqrt(2))/3. $
  #boxy[$ J >= (1-s)/3+s m+Q/45. $]
  #b([固定 $s>0$，最小值为 $(1-s)/3+s m$。取等当且仅当某条边的概率为 $s$，该边居中且长 $2-sqrt(2)$，其余边的概率全为零。$s=0$ 时布局任意。这把 #prior("35") 的三条边最小值结论推广到任意有限条。],[At fixed $s>0$, the minimum is $(1-s)/3+s m$. Equality requires and suffices that one centered shortcut of length $2-sqrt(2)$ has rate $s$ and every other rate is zero. For $s=0$ any layout works. This extends the three-edge minimum of #prior("35") to every finite count.])
  #pagebreak()
  #top([1],[按开通数估计距离],[Conditioning on the open count])
  #b([令 $N$ 为开通条数，$D$ 为给定状态下已对两点平均的距离，$X=max(N-1,0)$。对每个实现，包括所有端点布局，证明],[Let $N$ count open edges, $D$ be the state distance already averaged over the two points, and $X=max(N-1,0)$. For every realization and layout we claim])
  $ D >= 1/3+N(m-1/3)+X/30. $
  #tab((1fr,1.65fr,2fr),b([开通数],[Count]),b([右端],[Right side]),b([可用下界],[Known lower bound]),[0],[$1/3$],[$1/3$],[1],[$m$],[$m$],[2],[$2m-1/3+1/30$],[$0.14155$],[$>=3$],[$<0$],[$0$])
  #b([前两行分别是裸路径和单条边的精确最优值。单条边的等号由 #code[unique_anchor] 刻画。第三行使用 #prior("17") 的双边下界和 $m<=0.196$。第四行只用非负性，因为右端在 $N=3$ 时至多为 $-0.012$，此后递减。],[The first two rows are exact minima for the bare path and a single edge. The single-edge equality case is certified by #code[unique_anchor]. The third uses the two-edge bound of #prior("17") and $m<=0.196$. In the last row nonnegativity suffices, since the right side is at most $-0.012$ at $N=3$ and decreases thereafter.])
  #boxy[#b([这个状态不等式不需要独立性。独立性只在下一步把 $X$ 与边际概率联系时使用。],[The state inequality needs no independence. Independence enters when we relate $X$ to the marginal rates.])]
  #pagebreak()
  #top([2],[同时开通的代价],[The cost of simultaneous openings])
  #b([设 $B=product_i(1-p_i)$，$C=s-1+B$。因 $X=N-1+bold(1)_(N=0)$，有 $E X=C$。下面证明一个只涉及概率向量的不等式。],[Set $B=product_i(1-p_i)$ and $C=s-1+B$. Since $X=N-1+bold(1)_(N=0)$, we have $E X=C$. We prove a rate-vector inequality.])
  $ C>=(1-s/3)Q. $
  #b([空向量两边均为零。加入一条开通概率为 $x$ 的边后，三个量的递推式为],[Both sides vanish on the empty vector. Upon adding an edge of rate $x$, the three statistics obey])
  $ s'=s+x, quad Q'=Q+x s, quad C'=(1-x)C+x s. $
  #b([记 $R=C-(1-s/3)Q$，直接展开得],[Writing $R=C-(1-s/3)Q$, direct expansion gives])
  $ R'=(1-x)R+x/3 (s^2-2Q+x s+s Q). $
  #b([由于 $s^2-2Q=sum_i p_i^2>=0$，归纳即得 $R>=0$。当 $s<=1$ 时，这说明 $E X>=2Q/3$。将第 1 节的不等式取期望，使用 $E N=s$，得到定理中的 $Q/45$。],[Since $s^2-2Q=sum_i p_i^2>=0$, induction gives $R>=0$. Thus $E X>=2Q/3$ when $s<=1$. Taking expectations in Section 1 and using $E N=s$ gives the term $Q/45$ in the theorem.])
  #note(b([推导不需要枚举指数多个开通状态。列表递归的每一步仅使用上一层的不等式。],[The proof avoids enumerating exponentially many activation states. Each induction step uses only the preceding bound.]))
  #pagebreak()
  #top([3],[等号与分散程度],[Equality and dispersion])
  #b([若两项概率同时为正，则 $Q>0$，故任何布局都有严格损失。若只有一项为正，只须比较裸路径和该单边的两种状态，取单边唯一最优位置就达到下界。其余边的位置无关。],[Two positive rates imply $Q>0$, forcing a strict loss in every layout. With just one positive rate, only the bare path and that one-edge state matter. Its unique optimizer attains the bound. All inactive positions are immaterial.])
  #sub([例　总和为 1 时的均分],[Example　Equal rates of total one])
  #b([若 $p_i=1/k$，则 $Q=(k-1)/(2k)$。下表给出相对于集中分配的保证损失，并非距离的数值拟合。],[For $p_i=1/k$ we have $Q=(k-1)/(2k)$. The table gives certified losses relative to concentration.])
  #tab((1fr,1fr,1fr,1fr,1fr),[$k$],[2],[3],[10],[$k arrow.r infinity$],[$Q/45$],[$1/180$],[$1/135$],[$1/100$],[$1/90$])
  #sub([核验与范围],[Verification and scope])
  #b([Lean 4.19.0 中的 #code[ConcentrationMain.lean] 对任意有限标号列表证明递推式和下界。每个标号恰取一次即得本文模型。#code[attainment] 刻画何时存在取等布局。三条边时，#prior("35") 的 $Q/20$ 更强。],[In #code[ConcentrationMain.lean], Lean 4.19.0 checks the recursion and lower bound for arbitrary finite lists. Using each label once gives our model. The theorem #code[attainment] characterizes attainable equality. For three edges, the bound $Q/20$ in #prior("35") is stronger.])
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
