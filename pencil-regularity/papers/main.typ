#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([满基线上的例外点与对合],[Exceptional points and involutions on full lines])
  set document(title:if zh {"满基线上的例外点与对合"} else {"Exceptional points and involutions on full lines"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXXII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 132 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 132]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([沿用第 101、115 篇。在假设的 57 度摩尔图中，独立集 C 有 400 点，57 个紧邻集共同删去 x。它们在 x 的邻域中给出七阶平面的基线。经基线 B 的分支指从 B 紧交换并重新加入 x 得到的非 C 集合。七个分支使 B 成为满线。],[Use Papers 101 and 115. In a hypothetical degree-57 Moore graph, let C be an independent 400-set with 57 tight neighbors omitting x in C. Their traces on the neighborhood of x form the lines of a plane of order seven. An arm at B is a tight neighbor of B other than C containing x. Seven arms make B full.])
#sub([主要结论],[Result])
#b([若满线至少有 33 条，则至多两条满线含有两个或更多只属于一条满线的点。其余满线上的每个分支都在八点上诱导无不动点对合。],[With at least 33 full lines, at most two full lines contain two or more points belonging to just one full line. On every remaining full line each arm induces a fixed-point-free involution on its eight points.])
#boxy(align(center,[$ F >= 33 quad ==> quad |W| >= F-2 $]))
#note(b([前置结果],[Background]) + [  ] + prior("110") + [ · ] + prior("127") + [ · ] + prior("131"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([令 F 为满线数，W 为剔除例外线后留下的满线族。至多 24 条非满线。每个只在一条满线上的点恰在七条非满线上。第 131 篇说明这样的点最多四个。每条被剔除的线至少占两个这样的点，且不同线不能共用这些点。],[Write F for the number of full lines and W for the retained family. At most 24 lines are not full. A point on just one full line is incident with seven nonfull lines, so Paper 131 gives at most four such points. Each discarded line uses at least two and these points cannot be shared.])
#boxy(align(center,[$ sigma(sigma(p)) = p $]))
#b([按第 110 篇，分支给出无不动点置换。若一个循环长度至少为三，因至多有一个例外点，循环上必有相邻两点各自另有满线经过。第 127 篇的局部翻转定理强制这一步反向成立，矛盾。因此所有循环长度都为二。],[By Paper 110 each arm acts by a derangement. A cycle of length at least three has consecutive vertices each lying on a second full line, since at most one vertex is exceptional. The local reversal lemma of Paper 127 reverses this step in the same permutation, a contradiction. All cycles therefore have length two.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([RegularityMain.lean]). #b([关键定理],[Key declarations]) #code([regular132, involution132, rev132]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
