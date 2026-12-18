#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([有限路径的预算集中与百点充分界],[A hundred-vertex bound for budget concentration on paths])
  set document(title:if zh {"有限路径的预算集中与百点充分界"} else {"A hundred-vertex bound for budget concentration on paths"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XLI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 41 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 41]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([在 $n$ 点路径上预放 $k>=1$ 条互不重复、连接非相邻顶点的无向捷径，每次通行消耗一步。假设存在合法布局。边以概率 $p_i$ 独立开通。我们把 #prior("40") 的充分规模从 1000 降到 100，同时保留定量差距。],[Place $k>=1$ distinct undirected chords between nonadjacent vertices on an $n$-vertex path, assuming feasibility. Each traversal costs one hop. Chords open independently at rates $p_i$. We reduce the sufficient order from 1000 in #prior("40") to 100, preserving its gap.])
#sub([定理　百点充分界],[Theorem　A sufficient order of 100])
#b([从全部顶点中独立均匀抽取两点，令 $J$ 为期望距离除以 $n$。记裸路径和最优单条常开捷径的相应值为 $A,M$。设 $n>=100$，$s=sum_i p_i<=1$，则],[Draw two vertices independently and uniformly. Let $J$ be expected distance divided by $n$. Write $A,M$ for the corresponding bare and optimal one-chord values. For $n>=100$ and $s=sum_i p_i<=1$,])
#boxy[$ J >= (1-s)A+s M+1/75 sum_(i<j)p_i p_j. $]
#b([最小值是前两项之和。若 $s>0$，所有最优解都把预算集中在一条达到 $M$ 的边上；零预算下布局任意。],[The first two terms give the minimum. Every positive optimal budget lies on one chord attaining $M$. At zero budget every legal layout works.])
#pagebreak()
#top([1],[利用单边最优点的二次误差],[Quadratic error at the best chord])
#b([令 $tau=2-sqrt(2)$。把连续最优端点 $(1 plus.minus tau)/2$ 乘以 $n$ 后向下取整，再除以 $n$ 得 $a,b$。因 $0.58<=tau<=0.6$，两点合法且不相邻。令 $l=b-a$。免费单边的连续距离相对最优值 $m=tau/3$ 的差为],[Let $tau=2-sqrt(2)$. Round each optimal endpoint $(1 plus.minus tau)/2$ down to the grid of mesh $1/n$, giving $a,b$. Since $0.58<=tau<=0.6$, they form a legal nonadjacent pair. Put $l=b-a$. The continuum free-chord excess over $m=tau/3$ equals])
$ (l-tau)^2 (6-l-2tau)/12 + l(a+b-1)^2/2. $
#b([这是 #code[gap_formula] 的精确恒等式。两端同向取整使 $|l-tau|<=0.01$ 且 $|a+b-1|<=0.02$。因此连续距离至多 $0.196+(0.01^2+0.02^2)/2<0.197$。],[This is the identity #code[gap_formula]. Rounding both ends down gives $|l-tau|<=0.01$ and $|a+b-1|<=0.02$. Thus the continuum cost is at most $0.196+(0.01^2+0.02^2)/2<0.197$.])
#b([按 #prior("40") 第 1 节，左端点求积的误差至多 $1/n$，单条边恢复通行费至多再加 $1/n$。故],[By Section 1 of #prior("40"), left-endpoint quadrature costs at most $1/n$ and restoring one toll costs at most another $1/n$. Hence])
#boxy[$ M<=0.197+2/n<=0.217, quad A>=1/3-1/n>=0.323. $]
#pagebreak()
#top([2],[三条开通时必须单独估计],[Isolating the three-open state])
#b([开通数为 $r$ 时，设 $L(r)=A+r(M-A)+max(r-1,0)/50$。前两种状态由定义给出下界 $L(0),L(1)$。其余情况如下。],[For $r$ openings put $L(r)=A+r(M-A)+max(r-1,0)/50$. The first two bounds $L(0),L(1)$ hold by definition. The remaining cases are as follows.])
#tab((1fr,2fr,2fr),[$r$],b([$L$ 的上界],[Upper bound on $L$]),b([实际距离下界],[Cost lower bound]),[2],[0.131],[0.13155],[3],[0.045],[0.06674],[$>=4$],[$-0.041$],[0])
#b([两条和三条的下界由 #prior("17") 的连续下界各减 $1/n$ 得出。第四条起 $L$ 递减。由 #prior("38")，多余开通次数的期望至少为 $2 sum_(i<j)p_i p_j/3$。取期望即得结论。两项概率为正则严格损失；单条最优边可替换或交换进任何合法布局。],[Subtract $1/n$ from the continuum bounds of #prior("17") for two and three openings. From four onward $L$ decreases. The expected count beyond the first is at least $2 sum_(i<j)p_i p_j/3$ by #prior("38"). Averaging proves the claim. Two positive rates incur a loss. One best chord can always be inserted by replacement or relabeling.])
#note(b([Lean 4.19.0 核验 #code[Mesh41.finite_budget]。另用整数程序遍历 100 点的 4851 条合法边，唯一最优为 $(20,79)$，$M=0.19932$。未断言 100 是最小界。],[Lean 4.19.0 checks #code[Mesh41.finite_budget]. A separate integer scan of all 4851 chords at order 100 gives the unique optimum $(20,79)$ with $M=0.19932$. No sharp cutoff is asserted.]))
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
