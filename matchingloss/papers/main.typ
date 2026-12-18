#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([摩尔图匹配故障下的全距离分布],[Distance distributions after matching failures in Moore graphs])
  set document(title:if zh {"摩尔图匹配故障下的全距离分布"} else {"Distance distributions after matching failures in Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XLIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 49 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 49]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([删去一个匹配后，距离的整个分布是否会随匹配位置改变？在下述范围内，我们只需知道所删边的数量。],[Can the placement of a deleted matching affect the full distance distribution? In the range below, only its size matters.])
#b([采用 #prior("44") 的局部条件。有限简单无向图中，每点有 $k$ 个邻点，相邻点无公共邻点，非相邻异点恰有一个公共邻点。记邻集为 $N(x)$。],[We use the local conditions of #prior("44"). The graph is finite, simple and undirected. Each vertex has $k$ neighbors. Adjacent pairs have no common neighbor and distinct nonneighbors have exactly one. Write $N(x)$ for the neighborhood.])
#sub([定理　匹配故障的四个距离层],[Theorem　Four layers after matching failure])
#b([设 $n=k^2+1$，$k>=2$。删去 $m<k$ 条两两不共端点的边，记 $T_i$ 为距离恰为 $i$ 的有序异点对数。则],[Let $n=k^2+1$ and $k>=2$. Delete $m<k$ pairwise vertex-disjoint edges and write $T_i$ for the number of ordered distinct pairs at distance $i$. Then])
#tab((1fr,3fr),b([距离],[Distance]),b([有序点对数],[Ordered count]),[1],[$n k-2m$],[2],[$n k(k-1)-4(k-1)m$],[3],[$4(k-1)m$],[4],[$2m$])
#b([四项相加是 $n(n-1)$。这里不要求图的自同构群能把任意两个匹配相互变换。],[These sum to $n(n-1)$. The argument requires no automorphism carrying one matching to another.])
#pagebreak()
#top([1],[任意少量故障的逐对规则],[A pointwise rule for general failures])
#b([先不要求删掉的边构成匹配，只要求数目小于 $k$。设剩余图为 $H$。对两个不同顶点检查它们在原图和剩余图中的关系。],[First allow an arbitrary set of fewer than $k$ failures. Let $H$ denote the surviving graph. Classify each distinct pair by its original and current adjacency.])
#tab((3fr,1fr),b([条件],[Condition]),b([距离],[Distance]),b([仍相邻],[Still adjacent]),[1],b([原边已失效],[Deleted edge]),[4],b([原不相邻，在 $H$ 中有公共邻点],[Original nonedge, surviving common neighbor]),[2],b([原不相邻，在 $H$ 中无公共邻点],[Original nonedge, no surviving common neighbor]),[3])
#b([第二行由 #prior("46") 给出。第三行直接使用两步路线。末行排除一切更短路线，再用同篇的三步上界。因此每一行同时给出一条实际路线和更短路线不存在的证明。],[The second row follows from #prior("46"). The third has a two-step witness. The last excludes shorter routes and uses the same paper’s three-step bound. Thus every row has a walk witness and a matching lower bound.])
#boxy[#b([令 $L$ 为失去两步可达性的有序点对数。上表给出 $T_3+T_4=L$，且 $T_1+T_4=n k$。],[For the two-step loss $L$, the table gives $T_3+T_4=L$ and $T_1+T_4=n k$.])]
#pagebreak()
#top([2],[匹配消去位置依赖],[Why placement drops out])
#b([故障边构成匹配时，损失度数 $b_x$ 只能为零或一。因此 $sum_x b_x^2=sum_x b_x=2m$。由 #prior("47")，],[For a failed matching, every lost degree $b_x$ is zero or one. Hence $sum_x b_x^2=sum_x b_x=2m$. By #prior("47"),])
$ L=2k(2m)-2m. $
#b([每条故障边给出两对距离四的有序点对，所以 $T_4=2m$。相减给出 $T_3=4(k-1)m$。距离一的点对数减去 $2m$，剩余点对均为距离二。],[Each failed edge contributes two ordered pairs at distance four, so $T_4=2m$. Subtracting gives $T_3=4(k-1)m$. The distance-one count drops by $2m$. All remaining pairs have distance two.])
#sub([例　彼得森图],[Example　The Petersen graph])
#b([取 $k=3$，删去两条不共端点的边。90 个有序异点对的四层计数依次为],[For $k=3$ delete two disjoint edges. The four layers among 90 ordered distinct pairs have sizes])
#boxy[$ (T_1,T_2,T_3,T_4)=(26,44,16,4). $]
#note(b([Lean 4.19.0 中 #code[distances] 核验逐点最短距离，#code[histogram] 给出计数恒等式，#code[matching_counts] 给出匹配的特例。],[Lean 4.19.0 checks the shortest distances in #code[distances], counting identities in #code[histogram] and the matching specialization in #code[matching_counts].]))
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
