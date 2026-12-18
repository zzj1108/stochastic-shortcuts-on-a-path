#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([摩尔图随机边故障的最优预算分配],[Optimal failure budgets for two-step access in Moore graphs])
  set document(title:if zh {"摩尔图随机边故障的最优预算分配"} else {"Optimal failure budgets for two-step access in Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XLVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 48 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 48]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([给定平均故障边数，失效集中在同一时刻与分散在不同位置，哪一种造成更多的两步可达性损失？这里允许任意相关故障，包括使全图断开的事件。],[For a fixed mean number of failed edges, how does concentrating failures in time compare with spreading them in space? We allow arbitrary dependence, including events that disconnect the entire network.])
#b([采用 #prior("44") 的局部条件。有限简单无向图中，每点有 $k$ 个邻点，相邻点无公共邻点，非相邻异点恰有一个公共邻点。记邻集为 $N(x)$。],[We use the local conditions of #prior("44"). The graph is finite, simple and undirected. Each vertex has $k$ neighbors. Adjacent pairs have no common neighbor and distinct nonneighbors have exactly one. Write $N(x)$ for the neighborhood.])
#sub([定理　固定期望故障数],[Theorem　A fixed mean failure count])
#b([设 $k>=2$，随机删边集为 $F$，$m=E|F|$，$L$ 为失去两步可达性的有序异点对数。则],[For $k>=2$ let $F$ be the random deletion set, $m=E|F|$ and $L$ the number of ordered distinct pairs losing two-step access. Then])
#boxy[$ 2k m<=E L<=2(2k-1)m. $]
#b([左端对每个可行预算可达。右端恰在 $m$ 不大于图的最大匹配数时可达。],[The lower endpoint is attainable for every feasible budget. The upper is attainable exactly up to the size of a maximum matching.])
#pagebreak()
#top([1],[逐个状态确定等号],[Equality in every state])
#b([令 $b_x$ 为顶点 $x$ 失去的度数，$B=sum_x b_x=2|F|$，$C=sum_x b_x^2$。#prior("47") 给出 $L=2k B-C$。由于 $b_x$ 为零到 $k$ 之间的整数，],[Let $b_x$ denote the lost degree at $x$, $B=sum_x b_x=2|F|$ and $C=sum_x b_x^2$. By #prior("47"), $L=2k B-C$. Integrality and the bound $0<=b_x<=k$ give])
$ B<=C<=k B, quad k B<=L<=(2k-1)B. $
#b([若 $L=k B$，则每个 $b_x$ 为零或 $k$。若一条边失效，其两端就必须失去全部边。沿相邻点传播，由连通性可知全图都失效。反之没有失效边或全部失效时都取等。],[If $L=k B$, every $b_x$ is zero or $k$. A failed edge forces both endpoints to lose all incident edges. Propagation along edges and connectivity force complete failure. Conversely, both the empty and full failure sets give equality.])
#b([若 $L=(2k-1)B$，则每个 $b_x$ 至多为一，恰好表示故障边组成匹配。两侧差距非负，故期望取等要求每个正概率状态分别取等。],[At $L=(2k-1)B$, every $b_x$ is at most one, exactly the matching condition. Both gaps are nonnegative, so equality in expectation requires equality in each state of positive probability.])
#pagebreak()
#top([2],[实现两个端点],[Realizing both endpoints])
#b([记边数为 $q$，最大匹配数为 $u$。当 $q>0$，以概率 $m/q$ 删去全部边，其余时候不删，达到下界。若 $0<=m<=u$ 且 $u>0$，以概率 $m/u$ 删去一个固定最大匹配，否则不删，达到上界。零边情形结论直接成立。],[Let $q$ count edges and $u$ be the matching number. For $q>0$, delete all edges with probability $m/q$ and none otherwise to attain the lower bound. For $0<=m<=u$ and $u>0$, delete a fixed maximum matching with probability $m/u$ and none otherwise to attain the upper bound. The edgeless case is immediate.])
#b([反过来，匹配支撑的分布不可能让平均故障数超过 $u$。以五边形为例，令 $m=1$，两种策略如下。],[Conversely, a law supported on matchings cannot have mean size above $u$. On a pentagon with $m=1$, consider the following laws.])
#tab((3fr,1fr),b([策略],[Policy]),[$E L$],b([以 $1/5$ 的概率全断，否则不删],[Delete all with probability $1/5$, else none]),[4],b([总是删一条固定边],[Always delete a fixed edge]),[6])
#note(b([Lean 4.19.0 的 #code[Moore.laws] 核验期望界与逐状态的度数等号条件。匹配和连通性解读及上述混合构造在正文证明。],[Lean 4.19.0 verifies the expectation bounds and statewise degree criteria in #code[Moore.laws]. The matching interpretation, connectivity argument and mixture constructions are proved here.]))
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
