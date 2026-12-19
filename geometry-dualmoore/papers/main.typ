#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([点面替换保持 57 度摩尔图条件],[Plane replacement preserves the degree-57 Moore property])
  set document(title:if zh {"点面替换保持 57 度摩尔图条件"} else {"Plane replacement preserves the degree-57 Moore property"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 173 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 173]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([设一个假想的 57 度摩尔图存在饱和中心。用全部 400 个删点平面重新定义中心与外部之间的边，保留其余边。检验任意两点之间的直接边数与两步路径数之和。],[Suppose a hypothetical degree-57 Moore graph has a saturated center. Redefine the edges between the center and the exterior using all 400 deletion planes and retain all other edges. Count edges and paths of length two between each pair.])
#sub([主要结论],[Result])
#b([任意平面编号均产生同阶同度的摩尔图。这个条件构造没有断言所得图与原图非同构，也没有提供原图的存在性证明。],[Every plane indexing yields a Moore graph of the same order and degree. This conditional construction neither asserts nonisomorphism to the original nor proves existence of an initial graph.])
#boxy(align(center,[$ bold(1)_(y in N'(x)) + abs(N'(x) inter N'(y)) = 1 $]))
#note(b([前置结果],[Background]) + [  ] + prior("84") + [ · ] + prior("170") + [ · ] + prior("171") + [ · ] + prior("172"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([中心位置之间没有边。两个不同平面的加入集由第 84 篇恰交于一个标签。对于一个中心编号和一个外部点，若该点已在加入集中，独立性给出零个公共邻点，否则完美覆盖给出唯一一个。],[There are no edges between center positions. Two distinct addition sets intersect in one label by Paper 84. For a center index and an exterior vertex, membership in the addition set gives zero common neighbors by independence. Otherwise perfect covering gives one.])
#boxy(align(center,[$ abs(V) = 400 + 2850 = 3250 $]))
#b([两个外部点之间的边以及外部公共邻点逐个保留，中心公共邻点数由第 172 篇保持。三种情形涵盖所有不同点对。结合第 171 篇的正则性即得结论。复算只核对点对分类与度数预算。],[For exterior pairs the edge and each exterior common neighbor persist. Paper 172 preserves the number of central common neighbors. These cases cover all distinct pairs. Combine with regularity from Paper 171. The check verifies only the pair census and degree budget.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([DualMooreMain.lean]). #b([关键定理],[Key declarations]) #code([mixed173, dualMoore173]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
