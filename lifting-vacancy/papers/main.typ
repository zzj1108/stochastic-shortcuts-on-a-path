#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([七条过点线确定的缺线],[A missing line determined by seven incidences])
  set document(title:if zh {"七条过点线确定的缺线"} else {"A missing line determined by seven incidences"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXLI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 141 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 141]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在假设的 57 度直径二摩尔图中，取一个 400 点独立集 C。紧邻集与 C 各有 57 个点不在对方中。选取共同删去 x 的紧邻集族 L。每个成员与 x 的邻域相交给出一条八点线，任意两线交于一点。],[In a hypothetical degree-57 Moore graph of diameter two take an independent 400-set C. A tight neighbor differs by 57 points on each side. Select a family L of tight neighbors omitting a common point x of C. Their traces on the neighborhood of x are eight-point lines meeting pairwise once.])
#sub([主要结论],[Result])
#b([若局部点 y 恰好在七条线上，则 y 与所有未同它共线的其他点构成一个八点集，恰与每条旧线相交一次。这个结论不要求 L 恰有 55 个成员。],[If y is on precisely seven lines, then y and all other points not yet collinear with it form an eight-point set meeting every old line exactly once. The family need not have size 55.])
#boxy(align(center,[$ |P_y| + 7 r_y = 57 $]))
#note(b([前置结果],[Background]) + [  ] + prior("101") + [ · ] + prior("140"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([记经过 y 的线数为 r。每条这样的线覆盖另外七点，覆盖部分互不相交。移除所有这些部分，得到上式中的候选集。代入七便得八。每条过 y 的旧线只留下 y。],[Write r for the number of lines through y. Each covers seven other points, and these parts are disjoint. Removing their union gives the displayed identity for the candidate set. Putting r equal to seven leaves eight points. On each old line through y only y survives.])
#boxy(align(center,[$ 8 - 7 = 1 $]))
#b([若一条旧线不过 y，则它与过 y 的七条线分别相交，且交点互异，否则两条过 y 的线将重复相交。因此旧线上恰有一个点未被移去。这个计数只给出局部缺线，尚需构造原图中的新紧邻集。],[An old line avoiding y meets the seven lines through y at distinct points. A repeated intersection would give two common points on a pair of lines. Exactly one point remains on the old line. This constructs a local trace only. A new tight neighbor in the original graph still needs to be built.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([VacancyMain.lean]). #b([关键定理],[Key declarations]) #code([vacancy141, trace141]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
