#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([从七重局部点到完整的 400 点独立集],[Lifting a sevenfold point to an independent 400-set])
  set document(title:if zh {"从七重局部点到完整的 400 点独立集"} else {"Lifting a sevenfold point to an independent 400-set"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXLVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 146 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 146]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在假设的 57 度直径二摩尔图中，固定 400 点独立集 C 和共同删去 x 的紧邻集族 L。若 y 是 x 的邻域中恰好被七个成员包含的点，令 P 为 y 与所有未同它共线的点组成的集合。],[In a hypothetical degree-57 Moore graph of diameter two fix an independent 400-set C and a family L of tight neighbors deleting x. Suppose exactly seven members contain a neighbor y of x. Let P consist of y and the other neighbors of x not yet collinear with it.])
#sub([主要结论],[Result])
#b([存在一个不在 L 中的 400 点独立集 B，恰与 C 交换 57 个点，删去 x，且在 x 的邻域中恰好留下 P。整个构造不需要局部坐标。],[There is an independent 400-set B outside L exchanging exactly 57 points with C, omitting x and having trace precisely P on the neighborhood of x. No local coordinates enter the construction.])
#boxy(align(center,[$ B = (C - D) union P union Q $]))
#note(b([前置结果],[Background]) + [  ] + prior("141") + [ · ] + prior("143") + [ · ] + prior("145"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([由第 141 篇，P 有八个点。删去 x 以及由 P 标记的八个七点类，记删去的集合为 D。各类互不相交，故删去 57 点。第 143 篇给出恰好命中这些类的 49 个外部顶点 Q。P 和 Q 互不相交且都在 C 之外。],[Paper 141 gives eight points in P. Delete x and the eight classes of seven labeled by P. These disjoint classes and x form a deletion set D of size 57. Paper 143 supplies the 49 exterior vertices Q with exactly these labels. Both added sets lie outside C and are disjoint.])
#boxy(align(center,[$ 400 - (1 + 8 dot 7) + (8 + 49) = 400 $]))
#b([P 中两点共享 x，故不能相邻。Q 的独立性来自第 145 篇。P 中每一点与 Q 中每个顶点共享该类中的一个邻点，所以也不能相邻。所有新增点在 C 中的邻点都已删去。最后，P 与每条旧线恰交于一点，故它不可能就是某条旧线。],[Points of P share x, and Q is independent by Paper 145. Each point of P and each vertex of Q share a neighbor in the corresponding class, preventing adjacency. All contacts with C have been deleted. Finally P meets each old line once and cannot equal any old line.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([LiftMain.lean]). #b([关键定理],[Key declarations]) #code([build146, lift146]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
