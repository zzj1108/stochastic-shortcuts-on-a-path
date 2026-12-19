#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([外部图的两步邻域与 448 个剩余点],[Two-step neighborhoods and 448 residual vertices])
  set document(title:if zh {"外部图的两步邻域与 448 个剩余点"} else {"Two-step neighborhoods and 448 residual vertices"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXXI  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 19 日],[WORKING MANUSCRIPT   /   19 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(12.6pt,13.1pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(0.80em,0.63em),justify:true,spacing:0.86em)
  show math.equation.where(block:true): set block(above:0.85em,below:0.85em)
  let sub(c,e)=block(above:14pt,below:10pt,inset:(top:6pt,bottom:4pt),sans(b(c,e),sz:12.7pt))
  let top(i,c,e) = block(above:0pt,below:19pt, [#sans(i,sz:17pt)#h(12pt)#sans(b(c,e),sz:17.4pt,color:deep)])
  let boxy(it)=block(width:100%,fill:rgb("#edf6f5"),stroke:(left:2.4pt+teal),inset:(x:12pt,y:10pt),above:12pt,below:12pt,it)
  let tab(n,..items) = block(width:100%,above:12pt,below:12pt,{
    set text(size:b(13pt,13pt))
    table(columns:n,inset:9pt,align:center+horizon,stroke:(x,y)=>(bottom:.45pt+linecol),fill:(x,y)=>if y==0 {rgb("#e1f0ee")},..items)
  })
  let note(body)=block(above:7pt,below:10pt,inset:(top:7pt),text(size:b(11.8pt,12pt),fill:teal,body))
  let code(body)=text(font:"DejaVu Sans Mono",size:11.1pt,fill:teal,body)
  let repo="https://github.com/zzj1108/stochastic-shortcuts-on-a-path/"
  let prior(n)=link(repo+"blob/main/papers/"+n+".md",text(fill:teal,b([第 #n 篇],[Paper #n])))
  [
  #sans(b([组合数学  /  网络优化   ·   第 181 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 181]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在假设的 57 度摩尔图中取 400 点独立集 C。删去 C 得到 2850 点外部图 X。从外部顶点 y 出发只沿 X 内的边行走。全图中的两步路径可能经过 C，因此要重新计数。],[Remove an independent 400-set C from a hypothetical degree-57 Moore graph to form the 2850-vertex exterior X. From an exterior vertex y use only edges in X. Two-step routes in the original graph may run through C and must be recounted.])
#sub([主要结论],[Result])
#b([每个顶点的外部度数为 49，到它外部距离恰为二的点有 2352 个。去掉起点及这两层后恰剩 448 点。这里尚未假定外部图连通或 C 饱和。],[Each vertex has exterior degree 49 and exactly 2352 vertices at exterior distance two. Removing the root and both layers leaves 448 vertices. No connectivity or saturation assumption is made.])
#boxy(align(center,[$ 49 = 57 - 8, quad 2352 = 49 times 48 $]))
#note(b([前置结果],[Background]) + [  ] + prior("171") + [ · ] + prior("172") + [ · ] + prior("180"))
#note([#link("https://upcommons.upc.edu/server/api/core/bitstreams/d914c5d2-c2e2-430b-aa8a-8cd8b484deff/content#page=12")[A survey on the missing Moore graph, Thm. 5.5 (Fiol and Garriga).] #b([外部图的交数与谱已有文献结果。],[The exterior intersection array and spectrum are known.])])
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([每个外部点在 C 内有八个邻点。走完第一步后排除原路返回，第二步有 48 种选择。若两条不同分支有同一终点，则起点与终点有两个公共邻点，违反唯一性。],[Every exterior vertex has eight neighbors in C. After the first step there are 48 choices excluding reversal. Two distinct branches ending at the same vertex would give the root and endpoint two common neighbors.])
#boxy(align(center,[$ 2850 - 1 - 49 - 2352 = 448 $]))
#b([三角形禁令使第二层与第一层无交。剩余点与起点在全图中的唯一路径必须经过 C。后续将从矩阵恒等式确定它们在 X 中的精确距离。],[Triangle exclusion separates the first and second layers. The unique short route to each residual vertex in the full graph must pass through C. Later matrix identities will determine their distance in X.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([ShellMain.lean]). #b([关键定理],[Key declarations]) #code([size181, second181, rest181]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
