#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([反向点面替换精确恢复原图],[Exact recovery by reverse plane replacement])
  set document(title:if zh {"反向点面替换精确恢复原图"} else {"Exact recovery by reverse plane replacement"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 179 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 179]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在固定的顶点集上考虑原图 G 及保留外部图的摩尔补全 H。设两图在独立中心上的无序邻域族不同。我们希望连同中心的原编号一起恢复 G。],[Consider G and a Moore completion H on the same vertices with unchanged exterior graph. Assume that the unordered center neighborhood families differ. We seek to recover G including the original center labels.])
#sub([主要结论],[Result])
#b([在 H 中存在一个紧邻集编号，使得按此编号作点面替换精确得到 G。因此任一次饱和替换都可以用合适的反向编号撤销。反向编号的选择是结论的一部分。],[There exists an indexing of tight neighbors in H for which plane replacement returns exactly G. Every saturated replacement therefore admits a reverse indexing that undoes it. The existential choice of reverse indexing matters.])
#boxy(align(center,[$ G arrow.r H arrow.r G $]))
#note(b([前置结果],[Background]) + [  ] + prior("170") + [ · ] + prior("173") + [ · ] + prior("177") + [ · ] + prior("178"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([先在 G 中应用第 177 篇。由 H 每个中心位置的实际邻域选取对应紧邻集，其加入集与该位置的邻域逐项相等。中心行相同确定所有混合边，外部边已固定，故所得图与 H 相等。],[First apply Paper 177 in G. For each actual center position in H choose the corresponding tight neighbor whose additions equal that row. The center rows determine every mixed edge and the exterior is fixed. The resulting graph equals H.])
#boxy(align(center,[$ N_G(i) = A_i^(H) quad (i in C) $]))
#b([交换两图角色，不同邻域族的条件是对称的。由同一论证可以让 H 的加入集逐项匹配 G。程序另在 Hafner（见复算源码）讨论的 50 点、度数七的独立模型中枚举两种补全并核对往返。它不提供度数 57 的实例。],[Interchange the graphs. Inequality of the families is symmetric, so the same reasoning matches additions in H to the rows of G. The program separately enumerates two completions in a 50-vertex degree-seven model discussed by Hafner (see code) and checks the round trip. It gives no degree-57 instance.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([NewDegreeMain.lean]). #b([关键定理],[Key declarations]) #code([restore179, reverse179, involution179]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
