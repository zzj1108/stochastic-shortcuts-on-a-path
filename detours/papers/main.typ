#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([摩尔图的短绕路与多边故障距离上界],[Short detours and simultaneous edge failures in Moore graphs])
  set document(title:if zh {"摩尔图的短绕路与多边故障距离上界"} else {"Short detours and simultaneous edge failures in Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XLVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 46 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 46]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([#prior("45") 给出单边失效的最短绕路。多条边失效时，即使许多绕路同时被截断，最坏距离仍有一个精确上界。],[#prior("45") describes detours around one deleted edge. Even when several failures block many detours simultaneously, there is a sharp upper bound on the worst distance.])
#b([采用 #prior("44") 的局部条件。有限简单无向图中，每点有 $k$ 个邻点，相邻点无公共邻点，非相邻异点恰有一个公共邻点。记邻集为 $N(x)$。],[We use the local conditions of #prior("44"). The graph is finite, simple and undirected. Each vertex has $k$ neighbors. Adjacent pairs have no common neighbor and distinct nonneighbors have exactly one. Write $N(x)$ for the neighborhood.])
#sub([定理　少于度数的故障],[Theorem　Fewer failures than the degree])
#b([设 $k>=2$，任意删除 $m<k$ 条边。原非相邻异点仍可在三步内互达。被删除边的两端恰相距四步。因此只要 $m>0$，剩余图的直径恰为四。],[Let $k>=2$ and delete any $m<k$ edges. Distinct original nonneighbors remain within three hops. The ends of every deleted edge are exactly four hops apart. Thus for $m>0$ the surviving diameter is four.])
#boxy[#b([不能把连通保证延伸至 $m=k$。删去同一顶点的所有关联边即可将其孤立。],[The connectivity guarantee cannot extend to $m=k$. Deleting all edges at one vertex isolates it.])]
#pagebreak()
#top([1],[每条故障至多排除一个首步],[One blocked first step per failure])
#b([固定原非相邻异点 $x,y$。对每个 $a in N(x)$ 构造一条候选路线。如果 $a$ 邻接 $y$，取 $x,a,y$。否则令 $b$ 为 $a,y$ 的唯一公共邻点，取 $x,a,b,y$。],[Fix distinct original nonneighbors $x,y$. For each $a in N(x)$ choose a candidate route. If $a$ is adjacent to $y$, use $x,a,y$. Otherwise let $b$ be the unique common neighbor of $a,y$ and use $x,a,b,y$.])
#b([在后一情形，$b!=x$ 且 $b$ 不邻接 $x$，否则出现三角形 $x,a,b$。给每条故障边指定一个标签。],[In the latter case $b!=x$, and $b$ is not adjacent to $x$, since that would give the triangle $x,a,b$. Give each failed edge a label.])
#tab((1.65fr,2fr),b([边的位置],[Edge position]),b([标签],[Label]),b([有端点在 $N(x)$ 内],[Endpoint in $N(x)$]),b([取该端点],[Use that endpoint]),b([最后一步 $b y$，两端均在外],[Final $b y$, both outside]),b([$x,b$ 的唯一公共邻点],[Unique common neighbor of $x,b$]),b([其余情况],[Other cases]),b([任意固定值],[Any fixed value]))
#b([任意候选路线上的每条边都指向同一个标签 $a$。故 $m$ 条边至多排除 $m$ 个标签，至少一条候选路线存活。],[Each edge on a candidate carries its first-neighbor label $a$. Thus $m$ failures exclude at most $m$ labels, leaving a surviving route.])
#pagebreak()
#top([2],[由三步上界得到四步等式],[From three hops to exactly four])
#b([若原边 $x y$ 被删除，顶点 $x$ 至少还有一个存活邻点 $a$，且 $a!=y$。由于无三角形，$a$ 与 $y$ 原本不相邻。第 1 节保证它们之间至多三步，前接 $x a$ 即得到至多四步。],[If $x y$ fails, $x$ retains at least one neighbor $a$ distinct from $y$. Triangle exclusion makes $a,y$ original nonneighbors. Section 1 connects them in at most three steps. Prepending $x a$ gives a walk of at most four.])
#b([#prior("45") 已证明，即使只删除 $x y$，也不可能用三步或更少连接两端。两界相合。其他点对或者相同，或者仍相邻，或者属于第 1 节。],[By #prior("45"), even deleting only $x y$ rules out any route of at most three hops between its ends. This proves equality. The remaining pairs are identical, still adjacent or covered by Section 1.])
#boxy[#b([若 57 度摩尔图存在，则任意 1 至 56 条边失效后，直径都为四。该结论没有预设故障之间独立。],[If a degree-57 Moore graph exists, any 1 to 56 deleted edges leave diameter four. Independence of failures is unnecessary.])]
#note(b([Lean 4.19.0 核验 #code[three]、#code[four] 和 #code[diameter]。脚本对度数 2、3 的模型穷举，对度数 7 的模型抽查。],[Lean 4.19.0 verifies #code[three], #code[four] and #code[diameter]. Checks are exhaustive on the degree-2 and degree-3 models and sampled at degree 7.]))
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
