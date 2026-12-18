#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([直径二摩尔图的单边故障距离律],[Single-edge failure distances in diameter-two Moore graphs])
  set document(title:if zh {"直径二摩尔图的单边故障距离律"} else {"Single-edge failure distances in diameter-two Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XLV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 45 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 45]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([在直径二摩尔图中，原边一旦失效，它的两端可以怎样绕行？我们精确计算距离，并用两个局部选择给出所有最短绕路的编号。],[When an edge of a diameter-two Moore graph fails, how can its ends reconnect? We determine the distance and index all shortest detours by two local choices.])
#b([采用 #prior("44") 的局部条件。有限简单无向图中，每点有 $k$ 个邻点，相邻点无公共邻点，非相邻异点恰有一个公共邻点。记邻集为 $N(x)$。],[We use the local conditions of #prior("44"). The graph is finite, simple and undirected. Each vertex has $k$ neighbors. Adjacent pairs have no common neighbor and distinct nonneighbors have exactly one. Write $N(x)$ for the neighborhood.])
#sub([定理　单边失效],[Theorem　One edge down])
#b([设 $k>=2$，删除边 $x y$。两端新距离恰为四。所有最短路与下列集合一一对应。],[Let $k>=2$ and delete $x y$. The new distance between its ends is exactly four. All shortest paths correspond bijectively to])
#boxy[$ (N(x) without \{y\}) times (N(y) without \{x\}). $]
#b([因此每条边位于 $(k-1)^2$ 个五边形中。若 57 度图存在，该数为 3136。],[Consequently each edge belongs to $(k-1)^2$ pentagons. At degree 57 this would give 3136.])
#pagebreak()
#top([1],[从两次选择恢复整条路],[Recovering the path from two choices])
#b([删除后，不可能一步到达。两步路线会在原图中形成三角形。若有三步最短路 $x,a,b,y$，则 $x,b$ 有两个公共邻点 $a,y$，也不可能。这个下界在继续删边后仍成立。],[A single step is no longer possible. A two-step path would form a triangle in the original graph. A shortest three-step path $x,a,b,y$ would give $x,b$ two common neighbors $a,y$. The lower bound persists under further deletions.])
#b([任选 $a in N(x)$ 且 $a!=y$，再选 $b in N(y)$ 且 $b!=x$。二者不同，否则有三角形。它们也不相邻，否则原图有四边形。故存在唯一的公共邻点 $c$。],[Choose $a in N(x)$ distinct from $y$ and $b in N(y)$ distinct from $x$. They are distinct by triangle exclusion and nonadjacent by quadrangle exclusion. Hence they have a unique common neighbor $c$.])
$ x arrow.r a arrow.r c arrow.r b arrow.r y $
#b([若 $c=x$ 或 $c=y$，将出现三角形。因此四条边都保留，且路径由 $(a,b)$ 唯一确定。反之每条四步最短路都读出这样一对，双射成立。],[If $c=x$ or $c=y$, there would be a triangle. All four edges survive and the path is determined by $(a,b)$. Conversely every shortest four-step path recovers one such pair, proving the bijection.])
#pagebreak()
#top([2],[计数的含义],[Interpreting the count])
#b([把删去的边接回每一条绕路，得到一个含此边的五边形。固定从 $x$ 到 $y$ 的方向后，一个无向五边形只计一次。若图有 $n$ 个顶点，则全图五边形总数为],[Closing each detour by the deleted edge gives a pentagon through it. Fixing the orientation from $x$ to $y$ counts each undirected pentagon once. With $n$ vertices, the total pentagon count is therefore])
$ n k(k-1)^2/10. $
#tab((1fr,1fr,2fr),b([度数],[Degree]),b([顶点],[Order]),b([每条边的绕路数],[Detours per edge]),[2],[5],[1],[3],[10],[4],[7],[50],[36],[57],[3250],[3136])
#b([末行是条件计算。绕路数不等于边不相交的绕路数，共用首步的路线会同时受到第二次故障影响。],[The last row is conditional. This count does not measure edge-disjointness. Detours sharing their first step can all be disrupted by one further failure.])
#note(b([Lean 4.19.0 核验 #code[single_edge] 的距离以及 #code[multiplicity] 的选择数与中间点唯一性。五边形总数为双计数推论。],[Lean 4.19.0 checks the distance in #code[single_edge] and the parameter count and unique middle point in #code[multiplicity]. The global pentagon count follows by double counting.]))
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
