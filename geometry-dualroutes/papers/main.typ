#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([外部点对的中心公共邻点数不变],[Preservation of central common neighbors for exterior pairs])
  set document(title:if zh {"外部点对的中心公共邻点数不变"} else {"Preservation of central common neighbors for exterior pairs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 172 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 172]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在饱和中心 C 上实施第 170 篇的点面替换。对两个不同的外部标签 y 与 z，只比较它们的公共邻点中属于中心位置的部分。替换前这些位置代表点，替换后代表平面。],[Perform the replacement of Paper 170 at a saturated center C. For distinct exterior labels y and z compare only their common neighbors in the center positions. These positions represent points before replacement and planes afterwards.])
#sub([主要结论],[Result])
#b([两次计数完全相同，且只可能为零或一。等价地，两条不同线相交当且仅当存在同时包含它们的删点平面，此平面存在时唯一。],[The two counts agree and are either zero or one. Equivalently, two distinct lines meet exactly when a deletion plane contains both, and that plane is then unique.])
#boxy(align(center,[$ abs(N(y) inter N(z) inter C) = abs(N'(y) inter N'(z) inter C) $]))
#note(b([前置结果],[Background]) + [  ] + prior("81") + [ · ] + prior("154") + [ · ] + prior("169") + [ · ] + prior("170"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([若原线交于 x，第 154 篇给出同时加入 y 与 z 的唯一邻集。由于平面编号为单射且穷尽所有邻集，这正好对应新图中的一个公共中心邻点。],[If the original lines meet at x, Paper 154 gives a unique neighbor adding y and z together. The plane indexing is injective and exhaustive, so this gives exactly one common center position in the new graph.])
#boxy(align(center,[$ binom(57,2) times 400 = 638400 $]))
#b([若原线不交而有一个平面同时加入两标签，它们在同一独立集中，因而不相邻。唯一公共邻点由第 81 篇强制落在删点平面内，矛盾。上式独立核对相交线对总数。],[If disjoint lines were added together their labels would be nonadjacent by independence. Paper 81 forces their unique common neighbor into the deletion plane, a contradiction. The displayed count checks the total of intersecting pairs independently.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([DualRoutesMain.lean]). #b([关键定理],[Key declarations]) #code([common172]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
