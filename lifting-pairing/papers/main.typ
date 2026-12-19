#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([四十九行的唯一交点与独立性],[Unique intersections and independence of 49 rows])
  set document(title:if zh {"四十九行的唯一交点与独立性"} else {"Unique intersections and independence of 49 rows"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXLV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 145 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 145]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在假设的 57 度摩尔图中，固定中心独立集 C 与删点 x。设 Q 是命中同样八个类的全部外部顶点，且 Q 有 49 个元素。将一个顶点在 C 中的八个邻点排成一行。第 144 篇已经确定各列中所有元素的频数。],[In a hypothetical degree-57 Moore graph fix an independent 400-set C and a deletion x. Let Q comprise the exterior vertices meeting a prescribed set of eight classes and suppose Q has size 49. Record the eight neighbors in C as a row. Paper 144 determines all entry frequencies.])
#sub([主要结论],[Result])
#b([任意两行在 C 中恰有一个公共邻点。特别地，Q 自身是原图中的独立集。这给出了将局部缺线提升到原图时所需的内部无边性。],[Any two different rows have exactly one common neighbor in C. In particular Q is independent in the original graph. This supplies the internal independence needed for lifting a missing trace.])
#boxy(align(center,[$ 8 times (7-1) = 48 $]))
#note(b([前置结果],[Background]) + [  ] + prior("143") + [ · ] + prior("144"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([固定一行 z。对它在 C 中的每个邻点 u，收集也邻接 u 的其他行。由第 144 篇，每组恰有六行。若一行出现在两组，它和 z 将有两个公共邻点，违反直径二摩尔图的唯一性。],[Fix a row z. For each neighbor u of z in C collect the other rows adjacent to u. Each group contains six rows by Paper 144. A row in two groups would share two neighbors with z, violating common-neighbor uniqueness in a diameter-two Moore graph.])
#boxy(align(center,[$ |Q - {z}| = 49 - 1 = 48 $]))
#b([八组互不相交并且全部位于其余 48 行中，所以覆盖所有其他行。故每一对不同顶点都在 C 中有公共邻点，且它是唯一的。若这两个顶点相邻，就会与公共邻点组成三角形，而摩尔图不含三角形。],[The eight groups are disjoint and exhaust the 48 remaining rows. Thus every distinct pair has a unique common neighbor in C. If the pair were adjacent it would form a triangle with that neighbor, contrary to triangle freeness.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([PairingMain.lean]). #b([关键定理],[Key declarations]) #code([common145, independent145]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
