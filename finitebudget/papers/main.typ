#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([有限路径上任意条随机捷径的精确预算最优性],[Exact budget optimization for stochastic shortcuts on finite paths])
  set document(title:if zh {"有限路径上任意条随机捷径的精确预算最优性"} else {"Exact budget optimization for stochastic shortcuts on finite paths"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XL  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 40 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 40]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
  #b([在 $n$ 个顶点的路径上预先放置 $k$ 条不同的非相邻顶点连边。每条开通的捷径都需要走一步。若 $n>=1000$ 且开通概率总和不超过 1，我们证明最优分配把全部正预算交给一条最优捷径。这个结论对每个可行的 $k$ 同时成立。],[Place $k$ distinct chords between nonadjacent vertices of an $n$-vertex path. Traversing an open shortcut costs one step. If $n>=1000$ and the sum of opening probabilities is at most one, the optimum assigns the entire positive budget to one best chord. This holds for every feasible $k$.])
  #sub([定理 1　有限路径的精确最优值],[Theorem 1　Exact finite optimum])
  #b([设 $k>=1$ 且存在合法布局。各边独立开通，$s=sum_i p_i<=1$，$Q=sum_(i<j)p_i p_j$。令 $A_n$ 为裸路径的平均步数除以 $n$，$M_n$ 为恰有一条常开捷径时该量的最小值。任意布局的归一化期望距离满足],[Assume $k>=1$ and a legal layout exists. Open edges independently with $s=sum_i p_i<=1$ and $Q=sum_(i<j)p_i p_j$. Let $A_n$ denote mean hops divided by $n$ on the bare path. Let $M_n$ be its minimum with one always-open chord. Every layout satisfies])
  #boxy[$ J_n >= (1-s) A_n+s M_n+Q/75. $]
  #b([前两项之和可达到。若 $s>0$，所有最优解恰好只有一条正概率边，且它必须达到 $M_n$。],[The first two terms alone are attainable. For $s>0$, all minimizers have exactly one positive-rate edge and it must attain $M_n$.])
  #pagebreak()
  #top([1],[离散与连续的逐状态比较],[Comparing individual states])
  #b([顶点编号 $0,...,n-1$，两端点独立均匀抽取，允许相同。捷径为无向边 $(a,b)$，$a+1<b$。给定开通集合 $I$，用 $d_I$ 表示图距离。记 $r=|I|$，状态成本为],[Vertices are numbered $0,...,n-1$. Draw two uniform vertices independently, allowing equality. Chords are undirected pairs $(a,b)$ with $a+1<b$. For open set $I$ write $d_I$ for graph distance, $r=|I|$ and])
  $ D_n(I)=n^(-3) sum_(x,y) d_I(x,y). $
  #b([把顶点 $i$ 放在 $i/n$，把开通边改成免费捷径。记所得单位区间模型对两个均匀点的平均距离为 $D(I)$。则],[Place vertex $i$ at $i/n$, make active shortcuts free and let $D(I)$ denote the resulting mean distance between uniform points of the unit interval. Then])
  $ D(I)-1/n <= D_n(I) <= D(I)+(1+r)/n. $
  #b([先保留 $1/n$ 的通行费。在网格点上，连续最短距离等于离散步数除以 $n$。距离对每个坐标都是 1-Lipschitz，两个坐标的左端点求积误差合计至多 $1/n$。最后去掉通行费，最短路可取每条捷径至多经过一次，距离减少至多 $r/n$。],[First retain toll $1/n$. On the grid, distances then equal hop counts divided by $n$. Distance is 1-Lipschitz in each coordinate, so the two left-endpoint quadrature errors sum to at most $1/n$. Removing tolls saves at most $r/n$ since an optimal route can use each active chord at most once.])
  #note(b([图距离与网格的精确对应见 #code[Model.lean] 中的 #code[graph] 和 #code[ordered_sum]。],[The graph-to-grid identities are #code[graph] and #code[ordered_sum] in #code[Model.lean].]))
  #pagebreak()
  #top([2],[只需控制三种小状态],[Three small states suffice])
  #b([裸路径给出 $A_n>=1/3-1/n>=0.332$。连续单边最优捷径居中、长度 $2-sqrt(2)$，平均距离 $m<=0.196$。将两个端点各移动至多 $4/n$ 到合法网格点，代价增加至多 $8/n$。由第 1 节],[The bare path gives $A_n>=1/3-1/n>=0.332$. The optimal continuum chord is centered with length $2-sqrt(2)$ and mean $m<=0.196$. Move each endpoint at most $4/n$ to a legal grid position, increasing the free cost by at most $8/n$. Section 1 gives])
  $ M_n <= m+10/n <= 0.206. $
  #b([取整存在性由 #code[distinct_grid] 的单边情形保证，移动代价由走到新端点再离开的三角不等式给出。记 $L(r)=A_n+r(M_n-A_n)+max(r-1,0)/50$。],[The one-edge case of #code[distinct_grid] supplies the rounding. The triangle inequality bounds the detours to and from the new endpoints. Put $L(r)=A_n+r(M_n-A_n)+max(r-1,0)/50$.])
  #tab((0.75fr,1.55fr,2.2fr),[$r$],b([比较项],[Comparison]),b([状态成本下界],[State lower bound]),[0],[$L(0)=A_n$],[$A_n$],[1],[$L(1)=M_n$],[$M_n$],[2],[$L(2)<=0.100$],[$0.14155-1/n$],[$>=3$],[$L(r)<=-0.006$],[$0$])
  #b([两条开通时用 #prior("17") 的下界。第三条起，$L$ 每步变化至多为 $-0.106$。由表中各行即得 $D_n(I)>=L(r)$。],[The two-edge case uses #prior("17"). From three openings onward $L$ changes by at most $-0.106$ per step. Each row thus gives $D_n(I)>=L(r)$.])
  #pagebreak()
  #top([3],[取期望与全部等号情形],[Expectation and all equality cases])
  #b([令 $N$ 为开通数。独立性及 #prior("38") 的递推式给出],[For the open count $N$, independence and the recursion of #prior("38") imply])
  $ E[max(N-1,0)] = s-1+product_i (1-p_i) $
  $ >= (1-s/3)Q >= 2 Q/3. $
  #b([对第 2 节的下界取期望，用 $E N=s$，即得 $Q/75$ 的额外代价。若至少两个开通概率为正，则 $Q>0$，任何布局都无法达到 $(1-s)A_n+s M_n$。],[Average the bound from Section 2 with $E N=s$ to obtain the surcharge $Q/75$. If two or more rates are positive then $Q>0$, precluding equality with $(1-s)A_n+s M_n$ for every layout.])
  #sub([合法布局中的可达到性],[Attainment under legality constraints])
  #b([合法单边集合有限且非空，取达到 $M_n$ 的边 $e$。给定一组合法的 $k$ 条边和指定标号 $i$，若已有 $e$，交换其标号和 $i$。若无 $e$，直接用它替换第 $i$ 条边，仍无重复。],[The legal chord set is finite and nonempty. Choose $e$ attaining $M_n$. Given any legal $k$-tuple and a chosen label $i$, swap the label of $e$ with $i$ if present. Otherwise replace chord $i$ by $e$. Distinctness is preserved.])
  #boxy[#b([给 $i$ 分配概率 $s$，其余为零，恰得所述最小值。反之，$s>0$ 时只剩一条正概率边，单边最优性成为必要条件。$s=0$ 时所有合法布局都取等。],[Give $i$ rate $s$ and all others zero. This attains the minimum. Conversely, for $s>0$ the sole positive-rate edge must minimize the one-edge cost. At $s=0$ every legal layout is optimal.])]
  #pagebreak()
  #top([4],[复算实例与证明范围],[Integer check and scope])
  #b([取 $n=1000$。单边 $(a,b)$ 产生一个长度 $c=b-a+1$ 的环和两条尾路径，长度分别为 $l=a$ 与 $r=n-1-b$。令 $F=floor(c^2/4)$，$T(x)=x(x+1)/2$。按点对属于环内、同尾、环尾、异尾求和，得到有序距离总和],[For $n=1000$, a chord $(a,b)$ creates a cycle of size $c=b-a+1$ with tails of lengths $l=a$ and $r=n-1-b$. Put $F=floor(c^2/4)$ and $T(x)=x(x+1)/2$. Summing over cycle pairs, same-tail pairs, cycle–tail pairs and opposite tails gives the ordered distance sum])
  $ c F+(l^3-l+r^3-r)/3+2(c(T(l)+T(r))+(l+r)F) $
  $ +2(r T(l)+l T(r)+l r). $
  #b([对 498501 条合法边逐一计算，在下列两处同时达到最小值。广度优先搜索复核了这两个位置。],[An integer scan of all 498,501 legal chords finds exactly the two minimizers below. Breadth-first search also checks their distances.])
  #boxy[$ (206,792), quad (207,793), quad M_1000=0.195675468. $]
  #b([此算例由 #code[checks/check.py] 独立完成。一般定理由 Lean 4.19.0 的 #code[Grid40.lean] 及 #code[FiniteBudgetMain.lean] 中的 #code[finite_budget] 和 #code[unique_rate] 证明。1000 是充分界，更小路径的统一范围未定。],[The example is a separate computation in #code[checks/check.py]. Lean 4.19.0 verifies the general theorem in #code[Grid40.lean] and #code[FiniteBudgetMain.lean], including #code[finite_budget] and #code[unique_rate]. The bound 1000 is sufficient. A sharp cutoff remains open here.])
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
