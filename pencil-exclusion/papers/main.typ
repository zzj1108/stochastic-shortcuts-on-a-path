#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([无坐标的 407 上界],[A coordinate-free bound of 407])
  set document(title:if zh {"无坐标的 407 上界"} else {"A coordinate-free bound of 407"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXXVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 138 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 138]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([设 G 为假设的 57 度直径二摩尔图。以 400 点独立集为顶点，若两个集合各有 57 个点不属于对方则相邻。考虑一个集合族 M，其中每个成员都能在族内用至多两步从中心 C 到达。要求 M 中恰有 57 个成员与 C 相邻。],[In a hypothetical degree-57 Moore graph of diameter two, take independent 400-sets as vertices. Join two when each has 57 points outside the other. Let every member of a family M be reachable from a center C within two steps inside M. Assume exactly 57 members of M are adjacent to C.])
#sub([主要结论],[Result])
#b([无需给局部平面附加任何坐标条件，M 至多有 407 个成员。这改进了第 120 篇在坐标条件下的 408 上界。一般分量的 441 上界仍需另行讨论。],[The family M has at most 407 members without any coordinate hypothesis on the local plane. This improves the conditional 408 of Paper 120. The general bound of 441 for components is a separate question.])
#boxy(align(center,[$ |M| <= 1 + 57 + 349 = 407 $]))
#note(b([前置结果],[Background]) + [  ] + prior("120") + [ · ] + prior("130") + [ · ] + prior("133") + [ · ] + prior("137"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([若有第二步，按第 95、120 篇，所有邻集共同删去一点 x，且所有不返回 C 的第二步都重新加入 x。若带基线计数的分支至少 350，非满线至多有五个分支，故满线至少 33 条。重复第 133 篇的计数，满线至多 38 条时总亏损至多 11，更多时相对 399 的亏损至多 49。两种情形的稀线数都不超过九。],[If a second step occurs, Papers 95 and 120 yield a common deletion x and its return on every nonreturning second step. With 350 or more labeled arms, at least 33 lines are full since 32 allow just 349. Repeat Paper 133. Up to 38 full lines the deficit is at most eleven. Above 38 the deficit from 399 is at most 49. Both regimes give at most nine sparse lines.])
#boxy(align(center,[$ floor(11/2) = 5 quad "and" quad floor(49/5) = 9 $]))
#b([第 133、136、137 篇给出同一满线上两个支点及所有翻转，违反第 130 篇的四翻转障碍。具体地，固定一个配对，另一配对连接两对之间的边。翻转剩余两对中的任一对所对应的补集，比较这条边的像，迫使另一配对同时连接两个搭档。于是固定一对的翻转保持另一配对，固定的两点必须也配成一对，矛盾。],[Papers 133, 136 and 137 supply two pivots and hence all reversals on one line. This violates the four-reversal obstruction of Paper 130. Indeed, for a crossing edge of another matching, the reversals fixing either unused pair send it to the same partner edge. Comparing images forces that partner edge into the original matching. A reversal then preserves this matching and forces its two fixed points to be paired twice.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([ExclusionMain.lean]). #b([关键定理],[Key declarations]) #code([loss138, ceiling138, radius138]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
