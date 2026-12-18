#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([两步路径的重叠、缺失与度数亏损],[Overlap, missing pairs and degree deficits in two-step neighborhoods])
  set document(title:if zh {"两步路径的重叠、缺失与度数亏损"} else {"Overlap, missing pairs and degree deficits in two-step neighborhoods"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XLIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 44 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 44]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([#prior("43") 把单位补边收益和直径联系起来。现在加入度数上界，把经典摩尔界的计数证明写成逐顶点恒等式，分离低度数和重复路线带来的损失。],[#prior("43") links unit insertion gains to diameter. We add a degree cap and write the counting proof of the classical Moore bound as a vertexwise identity, separating low degrees from duplicate routes.])
#sub([定理　逐点平衡式],[Theorem　A vertexwise identity])
#b([有限简单无向图有 $n$ 个顶点，邻集记作 $N(x)$，度数为 $d_x<=k$。对 $z!=x$，令 $r_z$ 为从 $x$ 到 $z$ 长度一或二的路线数。令 $M$ 计数 $r_z=0$ 的点，$R=sum_(z!=x) max(r_z-1,0)$。],[In a finite simple undirected graph of order $n$, write $N(x)$ for the neighborhood and $d_x<=k$ for the degree. For $z!=x$ let $r_z$ count routes of length one or two from $x$ to $z$. Let $M$ count zeros and put $R=sum_(z!=x) max(r_z-1,0)$.])
#boxy[$ k^2+1+M=n+k(k-d_x)+sum_(y in N(x))(k-d_y)+R. $]
#b([这条等式不要求图连通。若直径至多为二，则处处 $M=0$，右端三项损失都非负。],[Connectivity is unnecessary. At diameter at most two, every $M$ vanishes and all three loss terms are nonnegative.])
#pagebreak()
#top([1],[证明与饱和条件],[Proof and saturation])
#b([一条直接边贡献一次，每个公共邻点贡献一条两步路线。先按首步求和。对邻点 $y$ 而言，除去返回 $x$ 的路线后可选 $d_y-1$ 个终点。故],[Each direct edge contributes once and each common neighbor contributes one two-step route. Count by the first step. A neighbor $y$ has $d_y-1$ continuations after excluding the return to $x$. Thus])
$ sum_(z!=x) r_z=d_x+sum_(y in N(x))(d_y-1)=sum_(y in N(x))d_y. $
#b([再按终点计数，右端等于 $n-1-M+R$。将邻点度数之和从 $k^2$ 中扣除，补上 $k d_x$ 再减去它，即得平衡式。],[Counting instead by destination gives $n-1-M+R$. Subtract the neighbor-degree sum from $k^2$, inserting and removing $k d_x$, to obtain the identity.])
#sub([取等时的局部结构],[Local structure at equality])
#b([若 $k>0$，$n=k^2+1$ 且每点都在两步内覆盖全图，则 $k(k-d_x)=R=0$。所以全图 $k$ 正则，且所有异点之间恰有一条长度一或二的路线。相邻点没有公共邻点，非相邻异点有唯一公共邻点。],[If $k>0$, $n=k^2+1$ and every vertex covers the graph in two steps, then $k(k-d_x)=R=0$. Thus the graph is regular of degree $k$, and each distinct pair admits precisely one route of length one or two. Adjacent vertices have no common neighbor. Nonadjacent distinct vertices have exactly one.])
#pagebreak()
#top([2],[在 57 度问题中的应用],[Application at degree 57])
#b([考虑连通的 3250 点简单图，最大度至多 57。若每次加入一条缺边都使有序距离和恰减二，则 #prior("43") 给出两步覆盖。因为 $3250=57^2+1$，第 1 节的结论全部适用。],[Consider a connected simple graph on 3250 vertices of maximum degree at most 57. If every missing-edge insertion reduces the ordered distance sum by two, #prior("43") gives two-step coverage. As $3250=57^2+1$, all conclusions of Section 1 apply.])
#tab((2fr,1fr),b([固定顶点的层次],[Layers about one vertex]),b([顶点数],[Count]),b([起点],[Root]),[1],b([一步],[Distance one]),[57],b([两步],[Distance two]),[3192])
#b([反向也成立，因为两步覆盖已足以通过补边检验。两种表述都没有给出构造或矛盾。小例子中，五边形的各项损失全为零，四边形则每个起点恰有一次重复到达。],[The converse holds since two-step coverage suffices for the response test. Neither formulation constructs a graph or gives a contradiction. For comparison, all losses vanish on the pentagon, while the square has one duplicate arrival at each root.])
#note(b([Lean 4.19.0 核验 #code[balance] 和 #code[test57]。经典背景见 Hoffman 与 Singleton，On Moore Graphs with Diameters 2 and 3，1960。],[Lean 4.19.0 verifies #code[balance] and #code[test57]. Classical context is provided by Hoffman and Singleton, On Moore Graphs with Diameters 2 and 3 (1960).]))
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
