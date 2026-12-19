#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([借助第三条基线传递分支],[Relaying an arm through a third line])
  set document(title:if zh {"借助第三条基线传递分支"} else {"Relaying an arm through a third line"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXXV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 135 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 135]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([保留第 134 篇的投影 f、中心 v、交点 q 和配对分支。假设至少 k 条保留满线过 q。设 p 是 B 上的点，E 是经过 v 和 p 的线。直接使用局部投影定理需要 E 上一个特定的分支，但这个方向有可能缺失。],[Keep the projection f, center v, pivot q and matched arms of Paper 134. At least k regular full lines pass through q. Let E join v to a point p of B. The local projection theorem requires one specific arm on E, which might be absent.])
#sub([主要结论],[Result])
#b([若 E 上的分支数与 k 之和大于八，则投影仍在 p 处传递分支。这个条件只使用数量，不要求预先知道可用的方向。],[If the arm count on E plus k exceeds eight, projection still transports the matched arms at p. Only the count is needed, without specifying an available direction.])
#boxy(align(center,[$ a_E + k > 8 $]))
#note(b([前置结果],[Background]) + [  ] + prior("132") + [ · ] + prior("133") + [ · ] + prior("134"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([可设 p 不等于 q。E 上不同分支把 v 送到不同的点。把每个像与 q 相连，得到线束中的不同直线，因为 q 不在 E 上。八条线中至少有一条保留满线 J 被命中。交点 u 不等于 v。若 J 是 B，则直接应用第 134 篇。],[Assume p differs from q. The arms on E send v to distinct points. Joining each image to q produces distinct lines since q is outside E. In the pencil of eight, at least one hit is a regular full line J. Its intersection u with E differs from v. If J equals B, apply Paper 134 directly.])
#boxy(align(center,[$ |{J " hit"}| + |{J " regular"}| > 8 $]))
#b([否则把 B 上的分支在 q 处配给 J 上的分支。由 u 的见证，第 134 篇适用于从 J 返回 B 的投影，也适用于从 J 到 H 的投影。若 J 就是 H，只需前者。同中心投影复合后即得结论。],[Otherwise match the arm on B at q with an arm on J. The witness at u permits the local theorem from J back to B and from J to H. If J equals H only the first is needed. Composition about the same center gives the claim.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([RelayMain.lean]). #b([关键定理],[Key declarations]) #code([find135, relay135]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
