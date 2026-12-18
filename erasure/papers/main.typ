#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([摩尔图中两步可达性的精确损失],[Exact loss of two-step reachability in Moore graphs])
  set document(title:if zh {"摩尔图中两步可达性的精确损失"} else {"Exact loss of two-step reachability in Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XLVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 47 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 47]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([#prior("46") 控制少量删边后的最坏距离。本篇改问多少有序点对失去两步可达性。即使图断开，答案仍有一个精确公式。],[#prior("46") bounds worst distances after a few deletions. Here we count ordered pairs that lose two-step access. An exact formula survives even when the graph disconnects.])
#b([采用 #prior("44") 的局部条件。有限简单无向图中，每点有 $k$ 个邻点，相邻点无公共邻点，非相邻异点恰有一个公共邻点。记邻集为 $N(x)$。],[We use the local conditions of #prior("44"). The graph is finite, simple and undirected. Each vertex has $k$ neighbors. Adjacent pairs have no common neighbor and distinct nonneighbors have exactly one. Write $N(x)$ for the neighborhood.])
#sub([定理　度数统计量],[Theorem　A degree formula])
#b([任意删边后得生成子图 $H$。令 $d_x$ 是剩余度数，$b_x=k-d_x$。令 $L$ 计数在 $H$ 中两步以内不能互达的有序异点对，含断开的点对。则],[Let $H$ be any spanning subgraph, $d_x$ its remaining degrees and $b_x=k-d_x$. Let $L$ count ordered distinct pairs with no route of length at most two in $H$, including disconnected pairs. Then])
#boxy[$ L=sum_x (k^2-d_x^2)=2k sum_x b_x-sum_x b_x^2. $]
#b([因此剩余度数序列相同的故障方案有相同的两步损失。],[Thus equal surviving degree sequences give equal two-step loss.])
#pagebreak()
#top([1],[从每个起点数路线],[Counting from each root])
#b([在原图中，从 $x$ 出发有 $k$ 个一步终点，$k(k-1)$ 个不返回的两步终点，且全部互异。删边只能移除这些路线。记 $L_x$ 为从 $x$ 出发的损失。],[Originally there are $k$ one-step destinations and $k(k-1)$ nonreturning two-step destinations from $x$, all distinct. Deletion can only remove routes. Write $L_x$ for losses from $x$.])
$ k^2-L_x=d_x+sum_(y in N_H(x))(d_y-1)=sum_(y in N_H(x))d_y. $
#b([第一项计存活的直接边。其余项按首步分类，扣掉立即折返的选择。不存在重复终点，因此无需容斥。交换两个求和次序，固定的 $y$ 恰好对其 $d_y$ 个邻点各贡献 $d_y$。],[The first term counts surviving direct edges. The rest group routes by their first edge and exclude immediate returns. No endpoint is duplicated. Upon reversing the summation order, each $y$ contributes $d_y$ to each of its $d_y$ neighbors.])
$ sum_x (k^2-L_x)=sum_y d_y^2. $
#b([代入 $d_x=k-b_x$ 即完成证明。这里用到的是生成子图条件，未假设各条边独立失效。],[Substitute $d_x=k-b_x$ to finish. Only the spanning subgraph condition enters. No independence assumption is needed.])
#pagebreak()
#top([2],[故障聚集与损失],[Clustering and loss])
#b([若删去 $m$ 条边，度数损失总和为 $2m$。记 $P$ 为共享一个端点的无序故障边对数。简单图的两条不同边至多共享一个端点，故],[For $m$ deleted edges the sum of degree losses is $2m$. Let $P$ count unordered pairs of failed edges sharing an endpoint. Distinct edges of a simple graph share at most one endpoint. Hence])
$ 2P=sum_x b_x(b_x-1), quad L=2(2k-1)m-2P. $
#tab((2fr,1fr,1fr),b([删两条边],[Two failures]),[$P$],[$L$],b([互不相交],[Disjoint]),[0],[$8k-4$],b([共端点],[Incident]),[1],[$8k-6$])
#b([两条相邻故障边同时破坏同一条两步路线及其反向，所以要减去两次重复计数。若删掉所有边，公式给出 $L=n k^2=n(n-1)$，恰为所有有序异点对。],[Incident failures destroy the same two-step route and its reverse, so two duplicates are removed. Deleting all edges gives $L=n k^2=n(n-1)$, exactly all ordered distinct pairs.])
#note(b([Lean 4.19.0 核验局部式与全局度数公式。共享边对形式是双计数推论。],[Lean 4.19.0 verifies the local and global degree identities. The incident-pair version follows by double counting.]))
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
