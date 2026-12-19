#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([原点邻域与加入集的分离],[Separating point neighborhoods from addition sets])
  set document(title:if zh {"原点邻域与加入集的分离"} else {"Separating point neighborhoods from addition sets"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 174 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 174]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在 57 度摩尔图中取 400 点独立集 C。比较原点 x 的邻域与另一独立集 B 相对 C 的加入集。先不要求 B 为紧邻集，再讨论紧交换的标签唯一性。],[Let C be an independent 400-set in a degree-57 Moore graph. Compare the neighborhood of x in C with the additions of another independent 400-set B relative to C. First allow arbitrary B, then specialize to tight exchanges.])
#sub([主要结论],[Result])
#b([两类集合的交数只能为零或八，因此不会相等，也不会恰交一点。另有一个单射性结论，两个紧邻集的加入集若相同，紧邻集本身就相同。],[The two types intersect in zero or eight positions. They cannot coincide or have intersection size one. Moreover equal addition sets of tight neighbors imply equal neighbors.])
#boxy(align(center,[$ abs(N(x) inter (B without C)) = 8 bold(1)_(x in C without B) $]))
#note(b([前置结果],[Background]) + [  ] + prior("84") + [ · ] + prior("169") + [ · ] + prior("173"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([若 x 留在 B 中，独立性排除全部邻点。若 x 被删，B 对外部点的八邻点规律给出八个邻点。它们不在 C 中，故全部属于加入集。无论哪一种，都达不到邻域大小 57。],[If x stays in B, independence excludes its neighbors. If it is deleted, the eight-neighbor rule for B gives eight neighbors. None belongs to C, so all are additions. Neither count can equal the neighborhood size 57.])
#boxy(align(center,[$ B != D ==> abs((B without C) inter (D without C)) = 1 $]))
#b([末式限于两个紧邻集，由第 84 篇得到。相同加入集会使交数为 57，矛盾。这个分离性质将用来检验原点邻域与平面标签能否在一个补全中混用。],[The last identity is for two tight neighbors and follows from Paper 84. Identical addition sets would have intersection size 57. Separation will test whether old point neighborhoods and plane labels can coexist in a completion.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([DualTradesMain.lean]). #b([关键定理],[Key declarations]) #code([overlap174, separate174, unique174]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
